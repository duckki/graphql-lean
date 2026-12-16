# Normal Form Uniqueness

Complete normalization is the main normal-form construction of this development. It
turns an operation with Boolean `@skip` and `@include` conditions into exhaustive
Boolean branches, ground-types every surviving branch, and removes the remaining
semantic ambiguity from the syntax except for ordering that execution does not
observe.

The target uniqueness theorem says that this syntax is canonical for the modeled
resolver-parametric execution semantics. Ground-type normalization provides the
directive-free stepping stone. Its construction follows the normal-form work in
GraphCoQL; this development extends the setting with resolver-parametric execution,
variables, non-null completion, and counted execution errors, then uses the ground
result to state uniqueness of complete normalization.

The presentation starts with ground-type normalization because it exposes the core
canonicity argument without Boolean branch machinery. Complete normalization then
lifts that result to the repository's main theorem.

Structural equality up to reordering is not a complete semantic criterion for
operations containing `__typename`. For `f, g : Person!`, the two operations
`{ a: f { __typename }, b: g { __typename } }` and
`{ a: g { __typename }, b: f { __typename } }` have identical responses for every
resolver and fuel, including counted errors, while their field identities differ.
The [regression](../../Tests/GraphQL/Theories/NormalForm/Typename.lean) proves
this equivalence and failure of structural correspondence. The resolver-probe
uniqueness statements therefore require `operationTypenameFree` for both operands.
This predicate recursively excludes the actual field name `__typename`, including
aliased and nested occurrences; ordinary fields may still use `__typename` as a
response alias. Both normalizers preserve the predicate. Forward reordering
soundness and normalization soundness do not require this restriction.

## 1. What The Result Says

Let:

- `N` be `normalizeOperation` or `completeNormalizeOperation`;
- `left ~= right` mean resolver-parametric semantic equivalence of full GraphQL
  responses, with object fields compared modulo response-field order; and
- `left =c right` mean structural correspondence up to sibling and complete Boolean
  branch reordering, with field arguments compared by `Argument.argumentsEquivalent`
  after coercion at the resolver boundary.

Subject to the validity, output-shape agreement, and feasibility assumptions in
the public statements, the result is schematically:

```text
N(left) =c N(right)  ->  left ~= right
left ~= right       ->  N(left) =c N(right)
```

The two directions have distinct roles:

```text
semantic completeness / uniqueness:
  left ~= right -> N(left) =c N(right)

reordering soundness:
  N(left) =c N(right) -> left ~= right
```

The public API states them separately because their smallest assumption sets differ.
In particular, every complete-normalization statement uses semantic equivalence
restricted to variable environments containing complete Boolean assignments
(`operationsSemanticallyEquivalentForCompleteBoolVars`): the soundness direction as
its conclusion, and the uniqueness direction as its premise. Both directions
therefore meet at one relation, and together they say that equality up to
reordering characterizes exactly semantic equivalence on complete Boolean
environments. Unrestricted equivalence implies the uniqueness premise, so callers
holding the full relation weaken it in one step.

### Why Reordering Soundness Requires Complete Boolean Environments

A minterm over the operation's Boolean condition variables is a total assignment
that pins every support variable exactly once to `true` or `false`, represented as
a `BoolCase` and characterized by `completeNormalBoolCase`. Complete normalization
produces one branch per minterm; the branch's directive stem encodes the assignment
with one single-directive inline fragment per variable — `@include(if: $v)` for
`v = true` and `@skip(if: $v)` for `v = false` — so a variable environment satisfies
the minterm exactly when every pinned variable resolves to its pinned value.

Consider one source operation and its complete normal form over the support `$v`:

```graphql
query ($v: Boolean = true) {
  id
  f(a: $v) @skip(if: $v)
}
```

```graphql
query ($v: Boolean = true) {
  ... @include(if: $v) {   # minterm v = true: f is skipped
    id
  }
  ... @skip(if: $v) {      # minterm v = false
    id
    f(a: $v)
  }
}
```

A second source operation that writes `f(a: false)` instead of `f(a: $v)`
normalizes to the same shape with `f(a: false)` in its `v = false` branch. The two
normal forms are equal up to reordering with coercion: `=c` pairs branches with
equivalent minterms and compares their bodies only in environments satisfying the
paired minterm, and every environment satisfying `v = false` coerces `$v` to the
literal `false`, making `f(a: $v)` and `f(a: false)` argument-equivalent.

Now execute both normal forms in an environment where `$v` does not resolve to a
Boolean. For a valid operation this happens when the request supplies an explicit
`null`: the non-null default makes the nullable `$v` valid at the `if: Boolean!`
locations (spec 5.8.5), and a supplied `null` is retained rather than defaulted.
Field collection evaluates each condition with the spec's literal "is true" test
(spec 6.3.2), so an unresolvable condition behaves like `false`: the
`... @include(if: $v)` stem is dropped and the `... @skip(if: $v)` stem is kept.
Both operations therefore answer from their `v = false` branch, exactly as if `$v`
were `false`. Argument coercion, however, still observes `$v` as `null` rather than
as `false`: the first operation calls `f` with `a` bound to `null` while the second
calls it with `a: false`. A resolver that distinguishes the two argument values
produces different responses, so these `=c`-equal operations are not semantically
equivalent in that environment.

graphql-js deviates from the spec text in this corner: it coerces directive
arguments at evaluation time and fails both requests with a located error instead
of executing the `v = false` branch (see the execution-model notes in
`docs/spec-conformance.md`). The modeled executor follows the spec text, and the
theorems quantify over the modeled semantics.

Equality up to reordering therefore cannot constrain environments outside the
paired minterms — the restriction is a property of the relation, not a proof
limitation — and `=c -> ~=` holds only on complete Boolean environments. Complete
normalization also preserves source-operation execution on exactly that domain
(`completeNormalizationSemanticsPreserved`), which restricts the source-level
statements for the same reason.

The precise characterization is that normal-form equality abstracts execution at
complete Boolean environments and nothing more. Under the assumptions in the
public statements below, the two directions combine to: `N(left) =c N(right)`
exactly when `left` and `right` are
semantically equivalent on complete Boolean environments — both public directions
are stated at the restricted relation, the soundness conclusion and the uniqueness
premise. An operation's normal form
therefore does not predict behavior at a validly `null` condition variable: two
operations in the same `=c` class can differ there, as above, and the restricted
soundness conclusion is that limitation made explicit. The trade-off is inherent
to coercion-aware argument comparison, which is what identifies `f(a: $v)` under
the `v = false` minterm with `f(a: false)`; a syntactic argument comparison would
determine `null`-environment behavior but would separate operations that agree on
every complete environment. Because field collection treats an unresolved
condition like `false` while argument coercion does not, no single equality
relation can capture both fragments.

For directive-free ground normalization the restriction is vacuous: there are no
Boolean condition variables, and the ground statements remain unrestricted.

Input-coercion fuel accounts for type-wrapper depth as well as input syntax,
referenced variable values, and schema defaults. Singleton-list coercion can
traverse several wrappers without descending into the supplied value; recursive
input objects can revisit wrapped field types. The budget scales the syntax bound
by the maximum depth of the target input type and schema input types. The regression
in `Tests/GraphQL/Theories/NormalForm/ArgumentCoercibility.lean` checks that
`{ f(a: 1) }` at `f(a: [[[Int]]]): String` admits joint coercion, including after
normalization.

`CompleteNormalization.completeBoolCasesJointlyCoercible_of_possibleTypes`
now derives joint coercibility from schema well-formedness, left-operation
validity, possible-type field validity for both operations, and equivalent
variable definitions. It constructs one fully supplied, non-null typed base
environment and overrides its Boolean variables for each complete case.
Operation-default coercion leaves these supplied values unchanged.

The coercion bridge covers validated literals, variables, singleton lists, and
input-object defaults. Schema default-cycle validation bounds default expansion:
each expanded composite default removes its syntax cost from the remaining
reserve, and type-depth scaling covers wrapper steps. Thus the source-level
normalization uniqueness theorem needs no explicit joint-coercibility premise.
The already-normal uniqueness theorem also derives joint coercibility from its
existing assumptions: ordinary validity and complete normality imply
`operationFieldsValidInPossibleTypes`. Grounded bodies use concrete object field
definitions, and the anonymous Boolean stems preserve their validity.
`CompleteNormalization.operationFieldsValidInPossibleTypes_of_completeNormal`
proves this implication, and
`CompleteNormalization.completeBoolCasesJointlyCoercible_of_completeNormal`
constructs the shared environments. `completeBoolCasesJointlyCoercible` now lives
under `Proofs/GraphQL/Theories/NormalForm/CompleteNormalization/ArgumentCoercibility.lean`
as a proof-facing helper. Both public uniqueness statements omit this premise.

For operations that are already complete-normal, equality up to reordering implies
semantic equivalence on complete Boolean environments when
`variableDefinitionsSyntacticallyEquivalent left.variableDefinitions right.variableDefinitions`
holds. That extra condition is necessary because public execution applies
operation-specific defaults and reports request errors from declared variable types,
while the operation equality relation does not compare variable definitions.

The equality relation is indexed by the schema and current parent type. For
every supplied variable environment that both operations coerce
(`Execution.coerceVariableValues`), it takes each operation's coerced values, looks up
the shared field definition, and requires the resulting coerced argument lists to be
argument-equivalent. Complete-normal Boolean branches make the comparison
only in environments satisfying the paired minterms. Consequently, an omitted
argument and an explicit value equal to its schema default can have the same
uniqueness result.

### Normalization As A Decision Procedure

The canonicity theorem reduces semantic equivalence, which quantifies over all
resolver environments, source values, variable values, and fuel values, to a
structural comparison:

```text
1. normalize left
2. normalize right
3. compare the results up to the permitted reorderings and argument coercion
```

Both normalizers are total deterministic Lean functions. The remaining equality
relations are currently specified as propositions. An executable decision procedure
would additionally need a finite characterization of
`operationsEqualUpToReorderingWithCoercion` and
`completeNormalOperationsEqualUpToReorderingWithCoercion`, or a symbolic coercion
pass that produces comparable canonical syntax.

The checked theorem supplies semantic completeness and soundness for such a future
procedure on operations whose variable names and defaults are position-wise
equivalent. The remaining computational work is to characterize the equality
relation finitely and prove the checker correct.

### Normalization As A Proof Principle

Normalization is useful independently of deciding equivalence. It lets later proofs
replace an arbitrary valid operation by semantically equivalent syntax with stronger
structural invariants.

The main reusable theorem families are:

- semantic preservation:
  `groundTypeNormalFormSemanticsPreservation` and
  `completeNormalizationSemanticsPreserved`;
- normal-form production:
  `normalizeOperation_normal` and `completeNormalizeOperation_normal`;
- validity preservation:
  `normalizeOperation_valid` and `completeNormalizeOperation_valid`;
- reordering soundness:
  `normalizeOperations_equalUpToReordering_semanticallyEquivalent` and
  `completeNormalizeOperations_equalUpToReordering_semanticallyEquivalent`;
- semantic uniqueness:
  `normalizeOperation_uniqueUpToReordering` and
  `completeNormalizeOperation_uniqueUpToReordering`.

A common transformation proof can therefore be reduced to normal syntax:

```text
left ~= N(left) =c N(right) ~= right
```

For example, a transformation can be shown semantics-preserving by proving that its
output and input normalize to equal forms up to reordering. Conversely, unequal
normal forms under this relation provide the premise for disproving
semantic equivalence by contraposition of uniqueness.

## 2. Public Statements

The public proposition definitions live in `GraphQL/Theories/NormalForm.lean`. Their theorem
witnesses live in the corresponding uniqueness proof modules.

All operation-level statements below assume
`variableDefinitionsSyntacticallyEquivalent left.variableDefinitions right.variableDefinitions`.
This relation requires every definition on either side to have an equivalent one on
the other: the same name, the same declared type, and an equivalent default, with
matching presence or absence. Order does not matter. Declared types matter because
variable coercion reports a request error for a missing or `null` non-null variable.

### Ground-Type Normalization

Ground equality ignores sibling-selection order and compares resolver-visible argument
maps after coercion. It is restricted to directive-free operations because complete
normalization is responsible for Boolean directive structure. This is the first
normalization layer, not the final result: its already-normal uniqueness theorem is
reused to compare the ground bodies of complete Boolean branches.

Already-normal reordering soundness is:

```lean
def normalOperationsEqualUpToReorderingSemanticallyEquivalent
    (schema : Schema) (left right : Operation) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> operationDirectiveFree left
  -> operationDirectiveFree right
  -> operationNormal schema left
  -> operationNormal schema right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions right.variableDefinitions
  -> operationsEqualUpToReorderingWithCoercion schema left right
  -> operationsSemanticallyEquivalent schema left right
```

Ground-normalization soundness is:

```lean
def normalizeOperationsEqualUpToReorderingSemanticallyEquivalent
    (schema : Schema) (left right : Operation) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> operationDirectiveFree left
  -> operationDirectiveFree right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions right.variableDefinitions
  -> operationsEqualUpToReorderingWithCoercion schema
      (normalizeOperation schema left)
      (normalizeOperation schema right)
  -> operationsSemanticallyEquivalent schema left right
```

Already-normal uniqueness is:

```lean
def normalOperationsSemanticallyEquivalentEqualUpToReordering
    (schema : Schema) (left right : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> operationDirectiveFree left
  -> operationDirectiveFree right
  -> operationTypenameFree left
  -> operationTypenameFree right
  -> operationNormal schema left
  -> operationNormal schema right
  -> operationSubselectionsNonempty schema left
  -> operationSubselectionsNonempty schema right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions
      right.variableDefinitions
  -> operationsSemanticallyEquivalent schema left right
  -> operationsEqualUpToReorderingWithCoercion schema left right
```

`operationSubselectionsNonempty` is the September 2025 rule that every inline fragment
and every composite-typed field has a non-empty selection set. The September 2026
specification allows empty selection sets, and without the premise the statement is
false in two ways:

- An empty inline fragment is unobservable: `{ hero { ... on Droid {} } }` and
  `{ hero {} }` are semantically equivalent normal operations that are not equal up to
  reordering.
- Two fields with empty selection sets are indistinguishable. If `f: Box!` and `g: Box!`,
  the normal operations `{ a: f {} b: g {} }` and `{ a: g {} b: f {} }` always have
  equivalent responses: successful completion exposes only empty objects, while a
  failure bubbles to root null with the same error count. Which resolver call produced
  which response name is unobservable.

Ground-normalization uniqueness is:

```lean
def normalizeOperationUniqueUpToReordering (schema : Schema) (left right : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> operationDirectiveFree left
  -> operationDirectiveFree right
  -> operationTypenameFree left
  -> operationTypenameFree right
  -> operationFieldsValidInPossibleTypes schema left
  -> operationFieldsValidInPossibleTypes schema right
  -> operationFieldsSameOutputShape schema left
  -> operationFieldsSameOutputShape schema right
  -> operationTypeConditionFeasible schema left
  -> operationTypeConditionFeasible schema right
  -> operationSubselectionsNonempty schema left
  -> operationSubselectionsNonempty schema right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions
      right.variableDefinitions
  -> operationsSemanticallyEquivalent schema left right
  -> operationsEqualUpToReorderingWithCoercion schema
      (normalizeOperation schema left) (normalizeOperation schema right)
```

The corresponding theorem witnesses are
`GroundTypeNormalization.normal_operations_equalUpToReordering_semanticallyEquivalent`,
`GroundTypeNormalization.normalizeOperations_equalUpToReordering_semanticallyEquivalent`,
`GroundTypeNormalization.normal_operations_semanticallyEquivalent_equalUpToReordering`,
and `GroundTypeNormalization.normalizeOperation_uniqueUpToReordering`.
The stricter ground type-condition feasibility assumptions ensure all source
field uses survive normalization, so the normalized operations'
all-variables-used facts are derived rather than assumed.
The operation-local `operationFieldsSameOutputShape` premise supplies the wrapper
compatibility needed by normalized validity; schema covariance alone does not.

### Complete Normalization

Complete normalization builds on the ground result by making Boolean directive cases
explicit. Complete normal-form equality additionally ignores root branch order and
the order used to encode each complete Boolean minterm's directive stem.
It does not carry a separate Boolean-support conjunct: ground selection equality
preserves directive variables, while equivalent complete minterms determine the same
support. The proof theorem
`operationBoolVarsEquivalent_of_completeNormalOperationsEqualUpToReorderingWithCoercion`
recovers that fact from the structural relation.

For operations that are already complete-normal, reordering soundness holds on
complete Boolean environments under their variable-definition
equivalence. The restriction is necessary: a condition variable that does not
resolve to a Boolean behaves like `false` during field collection while
argument coercion still observes it as undefined, so guarded-body comparisons,
which pin condition variables to their case values, do not constrain such
environments (`{ f(a: $v) }` and `{ f(a: false) }` under the `$v = false` case
coerce equivalently at every complete environment but produce different
resolver calls when `$v` is undefined):

```lean
def completeNormalOperationsEqualUpToReorderingSemanticallyEquivalent
    (schema : Schema) (left right : Operation) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> completeNormalOperation schema left
  -> completeNormalOperation schema right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions right.variableDefinitions
  -> completeNormalOperationsEqualUpToReorderingWithCoercion schema left right
  -> operationsSemanticallyEquivalentForCompleteBoolVars
      schema (operationBoolVars left) left right
```

The theorem witness is
`CompleteNormalization.complete_normal_operations_equalUpToReordering_semanticallyEquivalent`.

Source-level soundness uses equivalence restricted to complete Boolean variable
environments:

```lean
def operationsSemanticallyEquivalentForCompleteBoolVars
    (schema : Schema) (variables : List BoolVar)
    (left right : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Execution.Resolvers ObjectRef)
    variableValues fuel (source : Execution.ResolverValue ObjectRef),
    boolVarsComplete variables variableValues ->
      Execution.Response.semanticEquivalent
        (Execution.executeQueryWithFuel schema resolvers variableValues left
          fuel source)
        (Execution.executeQueryWithFuel schema resolvers variableValues right
          fuel source)

def completeNormalizeOperationsEqualUpToReorderingSemanticallyEquivalent
    (schema : Schema) (left right : Operation) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions right.variableDefinitions
  -> operationBoolVarsEquivalent left right
  -> completeNormalOperationsEqualUpToReorderingWithCoercion schema
      (completeNormalizeOperation schema left)
      (completeNormalizeOperation schema right)
  -> operationsSemanticallyEquivalentForCompleteBoolVars
      schema (operationBoolVars left) left right
```

Its witness is
`CompleteNormalization.completeNormalizeOperations_equalUpToReordering_semanticallyEquivalent`.
`operationBoolVarsEquivalent` transfers completeness of a runtime environment from
the left operation's Boolean support to the right operation's support.

The already-normal uniqueness direction is:

```lean
def completeNormalOperationsSemanticallyEquivalentEqualUpToReordering
    (schema : Schema) (left right : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> operationTypenameFree left
  -> operationTypenameFree right
  -> completeNormalOperation schema left
  -> completeNormalOperation schema right
  -> operationSubselectionsNonempty schema left
  -> operationSubselectionsNonempty schema right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions
      right.variableDefinitions
  -> operationBoolVarsEquivalent left right
  -> operationsSemanticallyEquivalentForCompleteBoolVars schema
      (operationBoolVars left) left right
  -> completeNormalOperationsEqualUpToReorderingWithCoercion schema left right
```

Boolean-support equivalence is an explicit premise rather than a consequence of the
semantic premise. Under the spec-literal directive semantics an unresolvable
condition variable behaves like `false` during field collection, so an environment
that leaves a one-sided support variable unresolved no longer distinguishes the two
operations: the operation using that variable executes its `false` branch instead of
collecting nothing. Semantic equivalence alone therefore cannot detect one-sided
support variables whose `true` and `false` branch bodies happen to coincide, and the
premise supplies the support alignment directly.

The normalization uniqueness theorem, and the main result of this document, is:

```lean
def completeNormalizeOperationUniqueUpToReordering
    (schema : Schema) (left right : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema left
  -> Validation.operationDefinitionValid schema right
  -> operationTypenameFree left
  -> operationTypenameFree right
  -> operationFieldsValidInPossibleTypes schema left
  -> operationFieldsValidInPossibleTypes schema right
  -> operationFieldsSameOutputShape schema left
  -> operationFieldsSameOutputShape schema right
  -> operationBoolTypeConditionFeasible schema left
  -> operationBoolTypeConditionFeasible schema right
  -> operationSubselectionsNonempty schema left
  -> operationSubselectionsNonempty schema right
  -> variableDefinitionsSyntacticallyEquivalent left.variableDefinitions
      right.variableDefinitions
  -> operationBoolVarsEquivalent left right
  -> operationsSemanticallyEquivalentForCompleteBoolVars schema
      (operationBoolVars left) left right
  -> completeNormalOperationsEqualUpToReorderingWithCoercion schema
      (completeNormalizeOperation schema left)
      (completeNormalizeOperation schema right)
```

Its witness is
`CompleteNormalization.completeNormalizeOperation_uniqueUpToReordering`.
The possible-type, output-shape agreement, and Boolean/type-condition feasibility
assumptions ensure complete normalization preserves validity and does not create
semantically empty branches. The shape premise is the same conservative condition
described in the [normal-form guide](normal-form.md#validity-preservation).
Both normalizers preserve `operationSubselectionsNonempty`, so the normalized
operations meet the premise that the already-normal theorem requires; this is
`CompleteNormalization.completeNormalizeOperation_subselectionsNonempty`, and
`GroundTypeNormalization.normalizeOperation_subselectionsNonempty` is the ground
counterpart. The source premise is checked in each selection's declared scope. Schema
covariance carries it to the object scopes that normalization introduces: a composite
implementation return type has a composite declared type, and its possible types are
possible types of the declared type. Type-condition feasibility keeps a non-empty child
from normalizing to an empty one, since an infeasible stack drops every field below it.
The stricter, mode-free feasibility predicate ensures every Boolean condition
and type-condition path is feasible, so all source field and variable uses
survive in at least one complete branch. The normalized operations'
all-variables-used facts are therefore derived from input validity rather than
assumed.
Unlike the already-normal result, this source-level theorem retains explicit Boolean
support equivalence: semantically redundant directive variables can disappear only
after normalization unless a separate minimization pass is added.

## 3. Proof Development

### Ground-Type Stepping Stone

The ground result extends the ground-typed normal-form construction from GraphCoQL to
this project's execution model. Its selection-set conclusion retains the schema,
parent type, and effective variable environments so it can compare resolver-visible
arguments:

```text
SelectionSetEqualUpToReorderingWithCoercion
  schema leftVariableValues rightVariableValues parentType left right
```

The proof establishes uniqueness by contraposition through a
`NormalSelectionSetDiff`. Its argument-difference case ignores raw
differences such as omission versus an equal schema default because those differences
are not observable. The response-path and resolver separation layers handle response
names, field names, and child-selection differences.

The current separation infrastructure is organized around these theorem surfaces:

- `normalSelectionSetDiff_of_not_equal` constructs the resolver-visible difference
  witness;
- `selectionSetContextualRuntimeDataDiffWitnessWithFuelGe_of_valid_normal_coercion_diff`
  proves that a valid-normal witness separates response data;
- `FocusedOperationBridge.lean` lifts selection-set separation to operations; and
- `NormalizeBridge.lean` applies already-normal uniqueness to normalization output.

### Complete-Normalization Strategy

The complete proof splits on `operationBoolVars left`.

When Boolean support is empty, complete normality reduces to directive-free ground
normality, and the ground operation theorem applies directly.

With nonempty Boolean support, every complete-normal operation contains one root
branch for each complete Boolean case. The proof establishes:

> Every branch on one side has exactly one branch on the other side with an
> extensionally equivalent Boolean case, and their ground-normal bodies are equal up
> to reordering.

The proof proceeds in five layers:

1. Equivalent complete cases agree under the same bindings; nonequivalent cases
   disagree on at least one variable/value pair.
2. A matching binding makes every directive in one stem pass, while a mismatching
   binding makes the stem collect no fields.
3. Validity descends through the anonymous inline-fragment stem, yielding a valid,
   nonempty, directive-free ground-normal body.
4. The selected binding isolates one branch body. Variable independence transfers
   operation equivalence to semantic equivalence of the selected ground bodies.
5. Ground uniqueness equates matching bodies after coercion in the environment fixed
   by the paired Boolean cases. Bidirectional functional matching over noduplicated
   branch lists yields the branch permutation.

An absent matching branch would compare a valid nonempty ground body with the empty
selection set. Ground uniqueness would relate them after coercion, contradicting
nonemptiness. The complete theorem therefore reuses ground uniqueness as its semantic
discriminator instead of constructing a second complete-level separator.

The complete proof files follow these layers:

- `BoolCases.lean`: Boolean case agreement and disagreement;
- `RestrictedSemantics.lean`: proof-only complete-environment equivalence;
- `StemExecution.lean`: matching and nonmatching stem execution;
- `VariableIndependence.lean`: directive-free execution independence from the
  variable map;
- `GroundBridge.lean`: access to ground uniqueness;
- `CaseBodies.lean`: branch readiness, matching, and body equality;
- `OperationBridge.lean`: branch pairing and already-normal uniqueness;
- `ReorderingSoundness.lean`: the reverse semantic direction; and
- `NormalizeBridge.lean`: normalization-level corollaries.

## 4. Semantic Canonicity

The theorem is best described as **semantic canonicity modulo reordering and
coercion**. A normal
form is a **complete invariant** when two inputs have the same invariant exactly when
they belong to the same semantic equivalence class. Here the invariant is normal
structure modulo sibling order and resolver-visible argument coercion.

The result is stronger than semantics preservation alone. Preservation says
normalization does not change an operation's meaning. Uniqueness says the resulting
structure captures all distinctions in that meaning after quotienting argument syntax
that produces the same resolver input.

In term-rewriting terminology, a terminating and confluent rewrite system presenting
an equational theory is canonical or convergent. This development represents the
rewriting strategy indirectly as total Lean functions. Evaluating
`normalizeOperation` and `completeNormalizeOperation` reduces Lean lambda terms using
Lean's definitional computation rules.

The project does not define a separate GraphQL one-step reduction relation, so the
result is not a confluence theorem over arbitrary GraphQL reduction paths. It is
intended as a canonicity theorem for the output of a deterministic functional
normalizer. Equality up to reordering and coercion remains unoriented; a verified
symbolic comparator or canonical representative for the statement-level coercion
relation would make the associated semantic decision method directly executable. Such
a representative would remain separate from spec execution, which does not
canonicalize resolver inputs.

The distinction from ordinary lambda-calculus normalization is semantic. Beta/eta
conversion generates lambda-calculus equality, whereas GraphQL execution semantics is
defined independently. The uniqueness proof shows that execution equivalence is
reified by the syntax produced through Lean computation.

## 5. Verification Status

The public normal-form definitions, equality propositions, binary variable-definition
relation, and proof witnesses compile together. The build, tests, and lint checks pass.
See the [development guide](../development.md) for the verification workflow.
