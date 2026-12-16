# Query Execution

This guide documents the specification-facing
[`GraphQL.Execution`](../GraphQL/Execution.lean) model and its shared input and
response abstractions. The target is the
[GraphQL September 2026 Edition](https://spec.graphql.org/September2026/).
Schema and operation representation and validity are documented in
[schemas](schema.md) and [operations](operations.md).
See the [conformance summary](spec-conformance.md) for coverage and exclusions,
[algorithms](algorithms.md) for alternative executors, and
[incremental delivery](incremental-delivery/README.md) for the separate draft model.

## Resolver and response boundary

Execution is parameterized by abstract resolver functions. Runtime object values
carry a GraphQL object type and a resolver-owned opaque reference. The reference
type `ObjectRef` defaults to `PUnit`; final responses contain neither object
identity nor detailed error metadata.
Semantic equivalence can therefore quantify over resolver environments, variable
values, explicit fuel values, and source values.

Execution collects fields by response name, resolves a grouped field, completes
its value, and accumulates counted errors. `Response` is a data/errors envelope;
`Result` distinguishes completed data from an error bubbling through a non-null
position. The explicit fuel parameter bounds recursive completion, with
`Execution.outOfFuel` represented by `.error 1`.

## Type-name introspection

Spec 4.1 `__typename` is an implicit `String!` field on objects, interfaces, and
unions. `resolveFieldValue` resolves it through `resolveTypenameField`, returning
the concrete type name carried by `ResolverValue.object` without invoking the
user resolver. A selection through an interface or union therefore returns the
runtime object's name. Aliases determine response keys; the field name determines
built-in dispatch. Normal collection, directives, completion, and fuel rules apply.
A non-object source fails resolution and uses the ordinary non-null error path.

The named-fragment, incremental, and alternative executors share this behavior.
The breadth executor maps the same built-in resolution over its source batch
without calling the host batch resolver. Schema introspection through `__schema`
and `__type` remains outside scope.

## Inputs and defaults

`coerceVariableValues` models spec 6.1.2 without its per-type input coercion rules.
A non-null variable that is missing without an operation default, or supplied as
`null`, is a request error: `coerceVariableValues` returns `none`, and execution
returns null data with one counted error, as for a root value of the wrong type.
Otherwise it returns the coerced values: each missing variable gets its operation
default, including an explicit `null` default. Any supplied value, including supplied
`null` for a nullable variable, takes precedence. Supplied values are retained as given.
Statements about the values execution runs with name them through
`coerceVariableValues operation variableValues = some coercedValues`; the defaulting
step has no separate public role, because the spec defines none.

The "Variable Value Validity" section of `GraphQL/Execution.lean` names the conditions
that the spec checks before execution and that validation cannot see, because they
depend on the supplied values:

- `variableValuesConform`: each supplied value for a declared variable has the
  variable's type. This is the per-type branch of 6.1.2 that execution does not run.
  It rules out a supplied `null` for a non-null variable, and checks built-in scalars
  and enums with the same literal rules as validation.
- `requiredVariablesSupplied`: each non-null variable without an operation default has
  a supplied value.
- `variableValuesValid`: both of the above. Successful coercion follows:
  `variableValuesValid_iff_coerces` in `Proofs/GraphQL/Execution/VariableCoercion.lean`
  shows that valid values are exactly conforming values that `coerceVariableValues`
  accepts.

Operation validity, `Validation.operationDefinitionValid`, stays a separate premise.
Theorems that need type-conformant variable values assume both. See
[coerced variable values](theories/execution-readiness.md#coerced-variable-values).

Before a resolver is invoked, `coerceArgumentValues` removes variable syntax and
materializes schema argument defaults and nested input-object field defaults.
Omitted values and undefined variables activate defaults; explicit `null` does
not. Execution remains bounded for permissive raw schemas; this does not impose
a bound on finite, user-supplied recursive inputs through nullable or list fields.
Schema default and cycle requirements are described in
[schemas](schema.md#input-object-cycles).

Custom-scalar payloads pass through as opaque constant values, including objects
and lists. Argument preparation preserves their contents without applying
input-object field checks or defaults inside the payload. Custom-scalar coercion
remains an assumption, and execution does not convert built-in scalar values.
Missing arguments, defaults, nullability, and list wrappers still use the
ordinary input-preparation rules.

Defaulting happens before directive evaluation. The `if` argument of `@skip`
and `@include` has type `Boolean!`, but spec 5.8.5 permits a nullable Boolean
variable at that location when its operation definition has a non-null default.
An omitted variable uses that default during field collection.

## Specification correspondence

`GraphQL.Execution` follows the September 2026 execution algorithm names where
practical:

- `coerceVariableValues` models spec 6.1.2 before query execution and therefore
  before `@skip` / `@include` evaluation: the request error for a missing or `null`
  non-null variable, then operation defaults for missing variables.
- `collectFields` / `collectSubfields` model spec 6.3.2 field collection with
  ordered list-backed response-name groups. `@skip` / `@include` conditions are
  evaluated dynamically during collection with the spec's literal "is true"
  test and never raise errors: a condition that does not resolve to a Boolean
  (an undefined variable, an explicit `null`, or a non-Boolean binding) behaves
  like `false` for both directives, so `@skip` keeps the selection and
  `@include` drops it. Spec validation (5.8.5) makes the undefined-variable
  case unreachable for valid documents; the explicit-`null` case is reachable
  through a nullable variable with a non-null default. Note that graphql-js
  deviates from the spec algorithm here: it coerces directive arguments at the
  evaluation point and raises a located error for `null` conditions. The model
  follows the spec text.
- `executeRootSelectionSet`, `executeCollectedFields`, `executeField`,
  `completeValue`, and `completeValueList` model the spec 6.3/6.4 execution
  ladder at an explicit recursion-fuel bound.
- `executeField` performs the schema lookup once and passes the resulting
  `FieldDefinition` to `resolveFieldValue`; resolver argument coercion reuses that
  definition instead of repeating the lookup.
- `Result` carries the spec 6.4.4 null-bubbling control flow. `.error n` means
  an execution error has bubbled through a non-null response position;
  `.ok (value, n)` means completion produced data and accumulated `n` execution
  errors below it.
- Runtime output-shape mismatches complete as `null` with one error at the
  failing nullable position. Non-null wrappers propagate that counted error;
  nullable list items retain their position without nulling the enclosing list.
- `Response` models the spec 7.1 execution result as `data` plus a `Nat` count
  standing in for the detailed non-empty `errors` list.
- Resolver failure is modeled as `none` and handled like a field execution
  error. Schema lookup misses, empty collected field groups, invalid root source
  values, fuel exhaustion, and runtime/type-shape mismatches are counted errors
  in this partial executable model; validation and store well-typedness
  assumptions rule out the invalid-operation cases used by semantic proofs.
- `executeCollectedFields` combines the ordered response field lists with
  `List.append`, matching the spec's ordered collection behavior directly.
- Scalar/enum result coercion and abstract `ResolveAbstractType` are abstracted:
  scalar results are represented as strings, and object runtime type is carried
  by `ResolverValue.object`.

## Named-fragment execution

[`GraphQL.NamedFragment`](../GraphQL/NamedFragment/) provides direct
fragment-aware execution and static inlining into the core operation model.
Syntax and validation are described in [operations](operations.md#named-fragments).
Direct collection threads the spec's
`visitedFragments` context and filters repeated spreads. The execution bridge
shows that the repeated fields retained by static inlining are absorbed during
execution.

## Conformance fixtures

The graphql-js oracle compares ordered response data and `errors.length` for
the core and named-fragment executors. Messages, paths, locations, extensions,
asynchronous scheduling, and resolver information metadata are projected away.
The fixtures include omitted nullable Boolean variables with non-null defaults
used by `@skip` and `@include`.

Generation, build, and oracle commands live in the
[fixture guide](../conformance/graphql-js/README.md).
