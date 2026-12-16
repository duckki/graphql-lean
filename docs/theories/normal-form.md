# Normal Forms

This document describes the project-specific normal forms and their public
correctness propositions. Normal forms are not GraphQL specification features;
they are proof and algorithm artifacts used to relate different operation
representations to the same resolver-parametric execution semantics.

The public definitions live in `GraphQL/Theories/NormalForm.lean`. Proof witnesses live
under `Proofs/GraphQL/Theories/NormalForm/GroundTypeNormalization/` and
`Proofs/GraphQL/Theories/NormalForm/CompleteNormalization/`.
The umbrella import is `Proofs.GraphQL.Theories.NormalForm`.

Schema well-formedness permits covariant return strengthening. Normalization
validity and source-normalization uniqueness use an explicit operation-local
output-shape agreement premise; normality and semantics preservation do not.

The public soundness and uniqueness propositions use coerced resolver arguments.
The semantics-preservation and validity witnesses retain declared-scope source evidence
along runtime object paths. The proof-only `runtimeMergeSource` invariant keeps each
source field's declared return scope; schema covariance transfers possible runtime types,
not unrestricted static mergeability. `FieldProjection` traces each normalized field to
a nonempty source group and recursively traces its collected children, preserving the
spec's full response-shape checks when grounding return scopes. Recursive declared lookup
remains available when Boolean filtering empties a composite child body.

## The Two Normal Forms

### Ground-Type Normal Form

`NormalForm.normalizeOperation` is the directive-free normalizer. It rewrites an
operation selection set by:

1. merging fields with the same response name into one field head whose child
   selection set contains the merged subselections from the source group, and
2. grounding abstract return types by replacing their child selections with one
   inline fragment per possible concrete object type.

The resulting shape is described by `operationNormal`: selection layers are
grounded to object type conditions where needed and are non-redundant by
response name and inline-fragment type condition.

### Complete Normal Form

`NormalForm.completeNormalizeOperation` is the directive-aware normalizer for
the modeled `@skip` and `@include` directives. It computes the Boolean variables
mentioned by those directives, enumerates complete BoolCases once at the
operation root, and wraps each nonempty branch in unconditional inline fragments
carrying that BoolCase's directive tests.

Inside a selected BoolCase branch, fields are normalized with the same
ground-type machinery. Nested field child normalization receives the selected
BoolCase as context; it does not introduce another directive-only DNF at every
composite field.

The resulting shape is described by `completeNormalOperation`: the operation is
a complete Boolean DNF at the root, and every branch body is directive-free
ground-type normal form. Each root branch is guarded by one minterm of the
operation's Boolean condition variables — a total assignment pinning every support
variable exactly once (`completeNormalBoolCase`), encoded as a stem of
single-directive inline fragments with `@include(if: $v)` for `v = true` and
`@skip(if: $v)` for `v = false`.

## Proved Properties

Each normalizer has four public property families: normality, semantics preservation,
validity preservation, and uniqueness up to reordering.

### Normality

Normality says the output has the intended syntactic shape.

- `NormalForm.normalizeOperationNormal` is witnessed by
  `GraphQL.NormalForm.GroundTypeNormalization.normalizeOperation_normal` in
  `Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Normality`.
  It assumes schema well-formedness and operation validity.
- `NormalForm.completeNormalizeOperationNormal` is witnessed by
  `GraphQL.NormalForm.CompleteNormalization.completeNormalizeOperation_normal`
  in `Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.OperationNormality`.
  It assumes schema well-formedness and operation validity, because the complete
  normal shape depends on the operation's modeled directive variables and
  validated root shape.

### Semantics Preservation

Semantics preservation says the original and normalized operations execute to
the same response for every resolver environment, explicit fuel value, source value,
and variable assignment in the theorem's stated runtime domain.

- `NormalForm.groundTypeNormalFormSemanticsPreservation` is witnessed by
  `GraphQL.NormalForm.GroundTypeNormalization.groundTypeNormalFormSemanticsPreservation`
  in `Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.OperationSemantics`.
  It assumes schema well-formedness, operation validity, and
  `operationDirectiveFree operation`.
- `NormalForm.completeNormalizationSemanticsPreserved` is witnessed by
  `GraphQL.NormalForm.CompleteNormalization.completeNormalizationSemanticsPreserved`
  in `Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.OperationSemantics`.
  It assumes schema well-formedness, operation validity, and
  `coercedOperationBoolVarsComplete operation variableValues`, so every modeled
  directive variable used by the operation has a Boolean runtime value after
  successful variable coercion. A request error needs no premise.

Both statements compare `Execution.executeQueryWithFuel` at the same explicit
fuel. This avoids making a false syntax-size preservation claim: normalization
can change the operation size, so comparing schema-aware default fuel bounds
would not be stable.

### Validity Preservation

Validity preservation says the normalized output is also accepted by
`Validation.operationDefinitionValid`. These theorems intentionally need extra
assumptions that are not GraphQL validation rules.

- `NormalForm.normalizeOperationValid` is witnessed by
  `GraphQL.NormalForm.GroundTypeNormalization.normalizeOperation_valid` in
  `Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Validity.Operation`.
  In addition to schema well-formedness, operation validity, and
  directive-freeness, it assumes `operationFieldsValidInPossibleTypes`,
  `operationFieldsSameOutputShape`, and `operationTypeConditionFeasible`.
- `NormalForm.completeNormalizeOperationValid` is witnessed by
  `GraphQL.NormalForm.CompleteNormalization.completeNormalizeOperation_valid`
  in `Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.Validity.Operation`.
  In addition to schema well-formedness and operation validity, it assumes
  `operationFieldsValidInPossibleTypes`, `operationFieldsSameOutputShape`, and
  `operationBoolTypeConditionFeasible`.

The extra assumptions are important because they expose a real gap between
GraphQL operation validity and runtime semantics.

`operationFieldsSameOutputShape` is included specifically to satisfy the spec's
unconditional `SameResponseShape` check after normalization. It is a conservative
sufficient condition over the field names occurring in the operation, including
nested and inactive selections.
For each such name, `fieldSameOutputShape` requires every declaration-to-possible-object
lookup across the schema to preserve list/non-null wrappers and leaf types.
It does not restrict unused field names, but it can restrict declarations outside
the operation's reachable scopes when they share a used name. It is not claimed
to be necessary for normalization validity and is not a GraphQL validation rule.

For example, this schema permits covariant strengthening:

```graphql
interface I { value: String }
type Query implements I { value: String!, node: I, safe: String }
type Plain implements I { value: String }
```

The valid query `{ node { value } }` grounds to `Query` and `Plain` branches with
`String!` and `String` return types. The spec's unconditional `SameResponseShape`
check rejects that normalized query even though its execution is preserved.
`Tests.GraphQL.Theories.NormalForm.OutputCovariance` proves source validity,
normalized invalidity, and semantics preservation. It also checks that selecting
only `safe` satisfies output-shape agreement despite the schema's unrelated strengthening.
`Tests.GraphQL.SchemaWellFormedness.OutputCovariance` covers scalar and list
strengthening acceptance and invalid weakening/list-shape rejection.

Spec 5.8.4 requires every declared variable to remain syntactically used. The
ground feasibility assumption requires every selected field's complete
type-condition stack to be feasible in each concrete scope introduced by
grounding. Every nonempty composite child must also have at least one possible
concrete type. Consequently ground normalization preserves every variable use;
`normalizeOperation_operationVariablesUsed` derives the normalized operation's
all-variables-used property from input validity.

For complete normalization, `operationBoolTypeConditionFeasible` additionally
requires every selection to survive in at least one Boolean case compatible
with its ancestors. It also requires every admitted case for a nonempty child
selection set to retain a child. Thus every original variable use is preserved
in at least one normalized branch: Boolean directive variables occur in the
generated case wrappers, while other variables remain in a surviving branch.
`completeNormalizeOperation_operationVariablesUsed` therefore derives the
normalized all-variables-used property from input validity and feasibility.

First, GraphQL operation validity admits syntactically empty selection sets,
`{}`, on composite fields, inline fragments, and the operation root, and a
syntactically nonempty selection set can also be semantically empty for a
particular scope. For example, all child selections of a composite field may be
under infeasible type-condition stacks.

The validation rule for inline-fragment applicability is local to the current
parent scope, so the following operation can be valid even though no runtime
value of `f` can satisfy the full `A`, `I`, and `B` stack:

```graphql
interface I {
  id: ID
}

type A implements I {
  id: ID
}

type B implements I {
  id: ID
  data: String
}

type Query {
  f: A
}
```

```graphql
{
  f {
    ... on I {
      ... on B {
        data
      }
    }
  }
}
```

`A` overlaps `I` because `A` implements `I`, and `I` overlaps `B` because `B`
implements `I`, but the intersection of `A` and `B` is empty. Execution never
reaches `data` for any runtime object returned by `f`, and normalization drops
the infeasible scopes, leaving `{ f {} }`. That empty child selection set is valid,
but a variable used only in the dropped field's arguments would no longer be used,
which Spec 5.8.4 rejects. `operationTypeConditionFeasible` rules this out for ground
normalization by requiring every field stack to be feasible; selection-shape and
field-merge validity of the normalized operation do not depend on it. The mode-free
`operationBoolTypeConditionFeasible` strengthens that condition for complete
normalization: all selection paths have feasible type conditions, every
selection has a compatible Boolean case, and every case admitted by a surviving
composite selection retains at least one child.

Second, a field selected under an interface type condition is validated against
the interface field definition. Ground normalization makes concrete
implementation object scopes explicit. A field selection that is valid under the
interface may become invalid under one of those implementation object types, for
example when the implementation field requires arguments that the interface field
did not require or default. Normalization can therefore change the field definition
used for argument coercion and the semantic argument map passed to the resolver. The
`operationFieldsValidInPossibleTypes` assumption records the operation-specific
compatibility needed for every concrete branch introduced by normalization.

For example:

```graphql
interface I {
  value(x: Int! = 7): String
}

type T implements I {
  value(x: Int!): String
}

type Query {
  i: I
}
```

```graphql
{
  i {
    value
  }
}
```

The operation is valid when checked under `I.value`, because `x` has a default
there. If `i` resolves to a `T`, execution coerces arguments for `T.value`,
where `x` is non-null and has no default, so the modeled resolver argument map
omits `x`. The validity assumption rules out exposing that changed resolver input.
This is the same shape as GraphQL spec issue
[#1121: ProvidedRequiredArgumentsRule fails to evaluate all potential runtime
types](https://github.com/graphql/graphql-spec/issues/1121). That issue lists
several possible spec fixes, including changing required-argument validation to
inspect possible runtime types. `operationFieldsValidInPossibleTypes` is the
operation-local theorem assumption corresponding to that style of fix.

These assumptions are deliberately outside `GraphQL.Validation`: they are not spec
validation requirements. They are theorem-specific preconditions for asking a stronger
question, namely whether a normalized operation is itself a valid GraphQL operation.

### Uniqueness Up To Reordering

Uniqueness requires `operationTypenameFree` for both operations: no selected field
may have the name `__typename`, at any depth, regardless of its response alias.
Both normalizers preserve this predicate. The builtin remains supported by
execution and normalization soundness. The
[uniqueness guide](normal-form-uniqueness.md) explains why deterministic type-name
leaves require this domain restriction and links the proved counterexample.

Uniqueness says valid normal operations with the same resolver-parametric semantics
have the same structure modulo order, with corresponding field arguments compared
after the schema and operation variables coerce them to the lists seen by resolvers.
The raw selection-only `*EqualUpToReordering` relations are proof-layer helpers in
`GroundTypeNormalization/Uniqueness/SyntaxDiff.lean`. Public resolver-boundary
relations use the `*EqualUpToReorderingWithCoercion` suffix.

Every operation-level soundness and uniqueness statement assumes the binary
relation
`variableDefinitionsSyntacticallyEquivalent left.variableDefinitions right.variableDefinitions`.
It requires every definition on either side to have an equivalent one on the other:
the same name, the same declared type, and an equivalent default, with matching
presence or absence. Order does not matter. Declared types matter because variable
coercion reports a request error for a missing or `null` non-null variable.

- `NormalForm.normalOperationsEqualUpToReorderingSemanticallyEquivalent` is witnessed
  by `normal_operations_equalUpToReordering_semanticallyEquivalent` in
  `Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Uniqueness`.
  It lifts selection-set reordering soundness to operation execution.
- `NormalForm.normalizeOperationsEqualUpToReorderingSemanticallyEquivalent` is
  witnessed by `normalizeOperations_equalUpToReordering_semanticallyEquivalent` in
  `Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Uniqueness`.
  It lifts normalized-operation reordering equality back to source-operation semantics.
- `NormalForm.normalOperationsSemanticallyEquivalentEqualUpToReordering` is witnessed
  by `normal_operations_semanticallyEquivalent_equalUpToReordering` in
  `Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Uniqueness`.
  It concludes `operationsEqualUpToReorderingWithCoercion`, comparing
  directive-free ground-normal siblings up to reordering for every supplied variable
  environment.
  Both operations must satisfy `operationSubselectionsNonempty`, the September 2025 rule
  that inline fragments and composite fields have non-empty selection sets; without it,
  an empty inline fragment makes two different normal operations equivalent.
- `NormalForm.normalizeOperationUniqueUpToReordering` is witnessed by
  `GraphQL.NormalForm.GroundTypeNormalization.normalizeOperation_uniqueUpToReordering`
  in `Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Uniqueness`.
  Both source operations satisfy the same output-shape agreement and other
  preconditions as ground-normalization validity. They must also satisfy
  `operationSubselectionsNonempty`, which normalization preserves.
- `NormalForm.completeNormalOperationsSemanticallyEquivalentEqualUpToReordering` is
  witnessed by `complete_normal_operations_semanticallyEquivalent_equalUpToReordering`
  in `Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.Uniqueness`.
  It concludes `completeNormalOperationsEqualUpToReorderingWithCoercion` and
  additionally ignores complete Boolean branch order and minterm stem order;
  field arguments are compared in environments satisfying each paired minterm.
  Boolean-support equivalence is an explicit premise: an unresolvable condition
  variable behaves like `false` during field collection, so execution equivalence
  alone cannot detect a one-sided support variable whose branch bodies coincide.
  As in the ground case, both operations must satisfy `operationSubselectionsNonempty`.
  Its semantic premise is likewise restricted to complete Boolean environments.
  Ordinary validity and complete normality imply possible-type field validity,
  which supplies joint argument-coercion witnesses for every Boolean case. No
  separate coercibility or possible-type validity premise is needed here.
- `NormalForm.completeNormalizeOperationsEqualUpToReorderingSemanticallyEquivalent`
  is witnessed by
  `completeNormalizeOperations_equalUpToReordering_semanticallyEquivalent` in
  `Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.Uniqueness`.
  Its semantic conclusion is restricted to complete Boolean environments, with
  source Boolean-support equivalence stated explicitly because normalized equality
  only compares normalized support. It also requires position-wise
  variable-definition equivalence, since public execution applies
  operation-specific defaults.
- `NormalForm.completeNormalizeOperationUniqueUpToReordering` is witnessed by
  `GraphQL.NormalForm.CompleteNormalization.completeNormalizeOperation_uniqueUpToReordering`
  in `Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.Uniqueness`.
  It uses the same possible-type, output-shape agreement, and Boolean/type-condition
  feasibility assumptions as complete-normalization validity, plus
  `operationSubselectionsNonempty`, and compares operations with
  equivalent Boolean variable support. Its semantic premise is restricted to complete
  Boolean environments, matching the soundness conclusion, so the two directions together
  characterize exactly that fragment of the semantics. Joint Boolean-case argument
  coercibility is derived from possible-type field validity and equivalent variable
  definitions; callers do not need to provide a separate coercibility premise.

The ground and complete proofs are summarized in
`docs/theories/normal-form-uniqueness.md`.

## Proof Shape

The ground-type proof follows the same broad strategy as GraphCoQL's normal-form
argument: prove selection-set preservation first, then lift it to operations.
The key field case relates execution's collected response-name group to the
normalizer's syntactic response-name group, uses field-merge validation to show
the representative field resolves the same field with the same arguments, and
then applies the recursive preservation theorem to the merged child selection
set.

The complete-normalization proof adds a Boolean layer. It proves that the
runtime directive assignment selects the same BoolCase branch that static
filtering chose, then reuses the ground-type preservation theorem on that
directive-free branch. Its validity proof uses filtered branch invariants rather
than requiring the Boolean-filtered intermediate syntax to be fully valid as raw
GraphQL.
