# Static Cost Analysis

`GraphQL.Theories.TreeSummary.StaticCost` implements Static Query Analysis and
Query Response Analysis for the
[IBM GraphQL Cost Directives specification](https://ibm.github.io/graphql-specs/cost-spec.html)
over this project's fragment-free query syntax. Custom schema directives remain outside
`GraphQL.Schema`; their already-validated meaning is supplied separately. Mutation,
subscription, custom executable directives, enforcement thresholds, and decimal cost
weights are outside the scoped analysis.

## Conformance profile

Within that scope, the reference `ExactCases` backend implements the IBM rules, with one
deliberate tightening for abstract types described under
[Per-runtime-type bounds](#per-runtime-type-bounds):

- object, scalar, and enum type weights contribute to type cost, and an abstract output
  type is charged per possible concrete object type;
- field cost is the field weight plus its supplied argument and recursive input-field
  costs, with only the complete field-call cost clamped at zero;
- omitted weights use IBM's scalar/enum zero and composite one defaults;
- multiple slicing arguments use their maximum, schema argument defaults are honored,
  slicing values take precedence over `assumedSize`, and `sizedFields` transfers the
  selected size to named direct-child lists;
- response-name collection charges one field call for one executed resolver, while
  aliases and repeated parent values contribute independently;
- static results are related to query-response results by the public upper-bound
  theorem, subject to the selected list sizes actually bounding the response.

This is a semantic specialization, not a complete implementation of the IBM SDL and
introspection extensions. In addition to the syntax exclusions above, weights are
integral rather than serialized decimal `Float` values or formulas, directive metadata
is supplied already validated, and `CostModel.defaultListSize` replaces IBM's otherwise
unbounded result for an unsized list. `requireOneSlicingArgument` remains validation
metadata because IBM permits, but does not require, rejecting a request that violates
it. For nested list wrappers, the soundness precondition conservatively requires the
selected size to bound the total non-null cost-bearing values; the IBM directive does
not provide independent bounds for nested list dimensions.

### Per-runtime-type bounds

IBM's static analysis charges an abstract return the maximum weight of its possible
object types plus a separately maximized child cost, and fields selected on an abstract
parent each contribute their own maximum over its possible types. The estimate here
keeps bounds per possible runtime object type instead. Sibling fields add their costs
for the same runtime type, and a field returning an abstract type takes the maximum over
its possible types of that type's weight plus that type's own child costs.

A maximum of sums never exceeds the sum of the maxima, so the estimate is never above
the separately maximized rule, and it can be strictly lower. For example, if `Movie`
prices `preview` at 10 and `stream` at 1 while `Song` prices them the other way round,
`media { preview stream }` on interface `Media` gets field cost
`1 + max(10 + 1, 1 + 10) = 12` rather than `1 + 10 + 10 = 21`. Likewise, if
`Publication` has implementations `Book` (weight 1) and `Magazine` (weight 7),
`publication { ... on Book { author { name } } }` gets type cost
`1 + max(1 + 1, 7 + 0) = 8` rather than `1 + 7 + 1 = 9`.

`IBMStatic` restates the separately maximized rule as a second tree-summary algebra,
whose summaries are not indexed by runtime type, with entry point
`IBMStatic.ExactCases.estimateOperationWithVariables`.
`ExactCases.EstimateWithinIBMStatic` states the comparison for every operation and
request, with no schema or validity premise. Its theorem witness is
`ExactCases.estimateWithinIBMStatic` in
`Proofs.GraphQL.Theories.TreeSummary.StaticCost.IBMStatic`. Both estimates summarize the
same exact-case forest; the proof relates the two summaries at every runtime type and
lifts that relation through the forest, so only each field's transfer is compared.

Correspondingly, the response fold charges a returned object its runtime type's weight,
`objectTypeCost`: that type's modeled `@cost` weight, or the composite default of one.
`AnnotatedResponse` retains the runtime type, so this is IBM's Query Response Analysis
with the concrete object type available, not its conservative mode that charges the
maximum possible weight. The static bound charges each possible object type the same
weight, and computes the possible types and the declared type's weight from one schema
lookup per field use.

## External model

`StaticCost.CostModel` supplies the metadata normally extracted from schema `@cost`
and `@listSize` directives:

- `cost` maps a `CostCoordinate` to an optional signed integral weight;
- `listSize` maps a `FieldCoordinate` to optional `ListSize` metadata;
- `defaultListSize` supplies a finite bound when IBM's model would otherwise regard a
  list as unbounded.

Cost coordinates cover type definitions, field definitions, argument definitions, and
input-field definitions. The model is expected to come from an IBM-valid directive
schema: object, scalar, and enum definitions may supply type weights; concrete fields,
arguments, and input fields may supply their corresponding weights; interface and union
type costs are derived from their possible object types.

`ListSize` stores direct argument and field names after parsing its SDL strings:

```lean
{
  assumedSize := some 10
  slicingArguments := ["first"]
  sizedFields := ["edges"]
  requireOneSlicingArgument := true
}
```

IBM directive validation is not repeated by the cost fold. In particular,
`requireOneSlicingArgument` remains validation metadata. The total estimator takes the
maximum of all supplied `Int` slicing arguments, then tries `assumedSize`, and finally
uses `defaultListSize`. Schema argument defaults, operation variable defaults, and
supplied variable values participate in slicing. An undefined variable denotes an
omitted argument and therefore does not suppress a schema argument default; explicit
`null` remains present and does suppress that default. Negative integral sizes are
clamped to zero.

## Costs

IBM reports type cost and field cost separately. The analysis therefore returns:

```lean
structure Cost where
  typeCost : Int
  fieldCost : Nat
```

The specification represents `@cost` weights as decimal strings. This formalization
uses signed `Int` metadata. Type weights remain signed in concrete response costs;
negative argument and input-field adjustments remain signed until every complete
field-call cost is clamped into `Nat`.

Static query analysis separately synthesizes a nonnegative `Bound`. A resolver may
return null or error, contributing no returned type, so zero is always an alternative
to a negative returned-type contribution. Negative type weights are nevertheless not
clamped individually: they offset positive child type costs before that alternative is
taken.

For a field whose estimated response cardinality is `n`, the static rule is:

```text
typeCost  = max(0, n * max_u (weight(u) + child typeCost at u))
fieldCost = field-call cost + n * max_u (child fieldCost at u)
```

Here `u` ranges over the possible object types of the return type: one type for an
object return, and every implementation or member for an abstract return. A scalar or
enum return has no children and pays its own type weight.

The field-call cost is the field-definition weight plus the costs of effective
arguments, clamped at zero. Effective arguments include supplied values and schema
argument defaults activated by omission or an undefined variable. A field returning an
object, interface, or union defaults to field cost 1; a field returning a scalar or enum
defaults to 0. An explicit field weight overrides that default.

Object type values default to type cost 1 and scalar or enum values default to 0. An
explicit type weight overrides that default. Interface and union returns are charged per
possible object type, as above, and the bound is never below the abstract type's own
weight: the maximum weight of its possible object types. That maximum is signed:
exclusively negative possible-object weights remain negative.
Null contributes no type instance, but its enclosing response field is still analyzed
and pays the field-call cost.

Input-object values recursively add input-field costs. Signed argument and input-field
weights allow a cheaper option to reduce its containing field-call cost, but the
complete field-call cost cannot be negative. An argument or input-field weight is paid
once; a list value may add nested input-field costs from its elements, but it does not
multiply the containing coordinate's own weight.

At the field-definition boundary, StaticCost applies the same schema-directed
`coerceArgumentValues` map that execution passes to resolvers. Request variables are
substituted, omitted or undefined values activate argument and nested input-field
defaults, and explicit `null` remains present and suppresses those defaults. Weighted
arguments and list sizing then fold the resulting finite values structurally, including
through lists and recursive input-object types. Supplied scalar values are still assumed
already coerced and type-conformant, as in the execution model.

For example, IBM's `users(max: 5) { age }` example assigns `age` field weight 2. Static
analysis reports `fieldCost = 1 + 5 * 2 = 11`; if execution returns three users, query
response analysis reports `fieldCost = 1 + 3 * 2 = 7`. With default object type weights,
the corresponding type costs are 6 and 4: one `Query` plus five or three `User` values.

## List sizes and the tree summary

For a list field, the cardinality bound is selected in this order:

1. a direct `sizedFields` value inherited from its parent field;
2. the maximum supplied or defaulted `Int` slicing argument;
3. `assumedSize`;
4. `CostModel.defaultListSize`.

When an annotation names `sizedFields`, its slicing or assumed size is transferred to
those child fields and does not size the annotated field itself, even if that field also
returns a list.

The final case is a formalization boundary. IBM treats a list without finite size
information as unbounded; a `Nat`-valued analysis needs a finite externally justified
bound. Soundness therefore requires the executed response to respect whichever bound
the model selects.

The algebra's synthesized `Summary` is a function from resolved direct-child sizing
metadata and a parent runtime object type to nonnegative `Bound`. The sizing context lets
the bottom-up fold transfer a parent field's `sizedFields` cardinality to the named child
list. Simultaneous condition-tree contributions add, while alternative branches take
componentwise maxima, separately at each runtime type. A field group contributes only at
the runtime types its type condition includes.

Both backends expose a variable-aware estimator:

- `StaticCost.ExactCases.estimateOperationWithVariables`;
- `StaticCost.Syntactic.estimateOperationWithVariables`.

`estimateOperationWithVariables` coerces the request's variables as execution does, so
supplied values plus operation defaults determine argument, input, list-size, and
Boolean-condition costs. Passing an explicit empty supplied-variable map still
materializes operation defaults. A request error, a missing or `null` non-null variable,
estimates to zero, the cost of its null response. The backends differ on a
`@skip` or `@include` condition that does not resolve to a Boolean, for example because
its variable has no supplied value or default, or is null:

- ExactCases resolves every condition from the request, as execution does, so such a
  condition is false: `@include` drops the selection and `@skip` keeps it. It performs
  no Boolean splitting; the only alternatives it joins are type regions.
- Syntactic leaves such a condition unknown and joins both of its branches. That is a
  sound over-approximation of execution's false, and it can exceed the ExactCases
  estimate.

The syntactic backend always runs its own factored traversal; it never silently selects
ExactCases. Duplicating a negative return-type contribution is not order-preserving, so
its execution-soundness statement assumes `TypeCostsNonnegative`: every named type's
weight and every weight charged to a returned object is nonnegative.
This restriction does not apply to ExactCases. It also does not reject negative
argument or input-field weights, whose complete field-call cost is clamped at zero.

The regression test demonstrates why the premise is necessary. Give `Query` weight
zero, `Book` weight `-7`, and `String` weight `5`, then select two independently
conditional pieces of the same response field: `book { title }` and
`book { author { name } }`. When both conditions hold, execution collects `book` once
and its merged type cost is `max(0, -7 + 5 + 6) = 4`. Syntactic factors the pieces and
gets `max(0, -7 + 5) + max(0, -7 + 6) = 0`. Thus the signed type component can be an
underestimate even though the same factoring is conservative for nonnegative type
costs. This is a limitation of the StaticCost algebra under syntactic field factoring,
not a general unsoundness of the Syntactic tree-summary framework.

There is intentionally no variable-free StaticCost estimator or soundness statement.
A finite `Nat` cannot bound every later assignment: a variable may supply an arbitrarily
large slicing integer or recursively nested input value. Supporting that mode would
require an abstract variable environment with explicit bounds, an unbounded cost value,
or a precondition restricting concrete assignments.

The ExactCases backend globally composes feasible condition cases before grouping
response names. Syntactic is faster and may be less precise because response-name pieces
from separate syntax nodes remain separate contributions. Both variable-aware backend
forms carry the execution-soundness witnesses described below.

## Soundness

`actualCost` performs IBM Query Response Analysis over an `AnnotatedResponse`. Each
response field records the concrete resolver call `(parentType, fieldName, arguments)`
that produced its value. Field and argument costs are paid once per resolver call;
completed values determine the concrete type counts and child field multiplicities.

The public `ExactCases.AnalysisWithVariablesSound` proposition bounds that concrete
result componentwise for all signed IBM weights. Its statement is:

```lean
schemaWellFormed schema
→ operationDefinitionValid schema operation
→ ∀ ObjectRef resolvers variableValues source,
    ResponseWithinEstimatedSizes schema model
        (executeQueryAnnotated schema resolvers variableValues operation source)
    → actualCost schema model
        (executeQueryAnnotated schema resolvers variableValues operation source)
      ≤ ExactCases.estimateOperationWithVariables
          schema model variableValues operation
```

Here `≤` means both actual type cost and actual field cost are at most their static
estimates. `executeQueryAnnotated_equal` separately proves that erasing annotations is
exactly `Execution.executeQuery`, so the theorem covers every resolver environment,
root source, and variable assignment for a well-formed schema and valid operation.
The explicit-fuel contract is a proof-local bridge to this public default-executor
statement. The Syntactic backend exposes the same public statement and witness in its
namespace, with the additional `TypeCostsNonnegative schema model` premise required by
its factored field proof.

Syntactic soundness relies on a field-merge invariant: argument-equivalent syntactic
field pieces resolve to the same canonical argument set for the supplied variables.
Consequently they produce identical slicing sizes and recursive input-value costs.
This justifies distributing the one concrete resolver field over the separately
summarized syntactic pieces without changing its argument-sensitive semantics.

`ResponseWithinEstimatedSizes` is the concrete admissibility hypothesis. At every
observed list field, the analysis-specific multiplicity of non-null cost-bearing values
must be no larger than the selected `sizedFields`, slicing-argument, `assumedSize`, or
fallback bound, recursively through the response. This is necessary: six returned
cost-bearing values cannot be bounded by a static estimate that assumes five.

The concrete algebra observes only annotated field values. It defines empty,
simultaneous combination, field folding, and object closing; it has no join and cannot
observe conditions. Componentwise maximum exists only in the abstract static analysis.
An observation records the parent runtime types of the fields folded directly into it,
and closing a returned object clears them, so the proof compares an executed object's
fields with the summary entry for that object's runtime type.

## Exact-case optimality

`ExactCases.AnalysisWithVariablesOptimal` states that the synthesized summary function
is the pointwise least bound, at every inherited sizing context and parent runtime type,
of every recursively feasible modeled outcome under coerced variable values. The
statement mentions only
the pointwise `SummaryBound`, the relational outcome semantics, and the
computed summary.
Its theorem witness is `ExactCases.analysisWithVariablesOptimal`; the localized
best-transfer laws used by that proof remain private to the proof module.

This is structural optimality for the analysis's modeled field outcomes, not a claim
that arbitrary resolver behavior realizes every cost or that the final root-cost
projection is execution-optimal. Execution soundness remains the separate result above.

The regression suite in
[`Tests/GraphQL/Theories/TreeSummary/StaticCost.lean`](../../Tests/GraphQL/Theories/TreeSummary/StaticCost.lean)
includes IBM's published static and query-response examples, assumed and
argument-derived list sizes, schema and operation defaults, nested weighted-input
defaults, undefined-versus-null input behavior, direct `sizedFields` transfer, signed
input costs, collected-field deduplication, per-runtime-type sibling and abstract-return
bounds and their comparison with IBM's static rule, the backends' treatment of an
unresolved condition variable, zero estimates for variable request errors,
execution-derived actual costs, and query pairs related
by inclusion, including the region-splitting pair described under
[Monotonicity under inclusion](#monotonicity-under-inclusion).

## Monotonicity under inclusion

`ExactCases.EstimateMonotoneUnderInclusion` states that selecting more response paths
never lowers the exact-case estimate:

```lean
schemaWellFormed schema
→ ∀ variableValues operation larger,
    operationDefinitionValid schema operation
    → operationDefinitionValid schema larger
    → QueryInclusion.includes schema larger operation
    → (Execution.coerceVariableValues larger variableValues).isSome
    → ExactCases.estimateOperationWithVariables schema model variableValues operation
      ≤ ExactCases.estimateOperationWithVariables schema model variableValues larger
```

[Query inclusion](query-inclusion.md) compares selected response paths under every
Boolean assignment, and requires variables defined by both queries to have the same
type and default. The request must coerce for `larger`: a request error estimates to
zero, below any estimate of `operation`. The theorem witness is `ExactCases.estimateMonotoneUnderInclusion`
in `Proofs.GraphQL.Theories.TreeSummary.StaticCost.Monotonicity`.

No normal-form premise is needed. Because summaries are indexed by runtime type, the
estimate depends only on the fields collected at each runtime object, and two queries
selecting the same paths get the same estimate however their fragments split the type
regions. Charging each field its maximum over a region before adding siblings did not
have this property: `media { preview stream }` was estimated at field cost 21 and the
equivalent `media { ... on Movie { preview stream } ... on Song { preview stream } }` at
12.

The proof relies on three properties of the exact-case estimator:

- a request settles every `@skip` and `@include` condition, as in execution, so both
  queries are estimated under one Boolean assignment of the variables they share;
- each field's cost depends only on its parent runtime type, field, arguments, inherited
  list size, and children, all of which a matching path step fixes;
- every field contributes a nonnegative bound, so extra fields cannot lower the sum,
  even with negative type weights.

It compares the two estimates at the query type in three steps:

- each operation's summary is bounded by its runtime case at the query type, the
  exact-case evaluation restricted to one runtime object;
- the smaller operation's runtime case is bounded by the larger one's, by induction on
  response depth. At each level, every collected field group of the smaller operation
  has a matching group of the larger one under the same response name, because a
  one-step path selected by the smaller operation is selected by the larger. The two
  groups have equivalent arguments, so the field costs differ only through their
  children, which are compared at each possible type of the field's return type;
- the larger operation's runtime case is bounded by its summary.

Inclusion is stated for Boolean assignments, while the estimate reads variable values.
The proof builds the assignment that gives each condition variable the value the
request settles it to, so the paths the smaller operation selects under the request
are paths it selects under that assignment, and likewise for the larger operation.

It is stated for ExactCases only. Syntactic joins both branches of an unresolved
condition and keeps response-name pieces from separate syntax nodes apart, so its
estimate is not a function of the selected paths alone; [deferred tree-summary
improvements](tree-summary-improvements.md) records what closing those gaps would take.
Monotonicity of the actual cost is out of scope: a null in a non-null field propagates
to its nullable parent and drops siblings.
