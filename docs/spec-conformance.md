# Spec Conformance Summary

The main model targets the
[GraphQL September 2026 Edition](https://spec.graphql.org/September2026/).
A separate incremental-delivery model targets
[PR #1110, revision 045e193](https://github.com/graphql/graphql-spec/tree/045e19363c2b55f127960bd3b5e8072a15b29aec).

This page records coverage and exclusions, not full-spec
conformance or proof completion. Representation details and specification mappings
are documented in [schemas](schema.md), [operations](operations.md),
[execution](execution.md), and
[incremental delivery](incremental-delivery/README.md).

## Main model: covered

- **Schema and types:** objects, interfaces, unions, enums, scalars, input objects,
  lists, and non-null types; schema well-formedness for name uniqueness, members,
  references, defaults, input-object cycles, root types, interface inheritance,
  and field implementation. Inheritance validation includes explicit ancestor
  declarations, self-implementation rejection, and cycle rejection.
- **Query operations:** fields, aliases, arguments, variables and defaults, inline
  fragments, runtime type conditions, and `@skip` / `@include`.
- **Type-name introspection:** implicit `__typename: String!` on objects,
  interfaces, and unions, resolved from the concrete runtime object type.
- **Operation validation:** field and argument validity, required arguments,
  literal and default acceptance at built-in scalars and enums, variable uses and
  input-type compatibility, leaf and composite selection shape
  (empty selection sets admitted), fragment applicability, and same-response-name
  merge compatibility.
- **Named fragments:** a separate fragment-aware layer with syntax, validation,
  execution, and inlining.
- **Input preparation:** operation-variable defaults, the request error for a missing
  or `null` non-null variable, argument materialization,
  schema argument defaults, nested input-object defaults, and opaque custom-scalar
  payloads.
- **Execution:** resolver-parametric field collection and grouped execution,
  nullable/non-null/list completion, null bubbling, ordered response data, and
  execution-error counts.

## Main model: assumptions and exclusions

Literals and defaults at built-in scalars and enums are checked by kind, the 32-bit
`Int` range, and enum membership; custom-scalar payloads are opaque. Default
materialization and the request error for a missing or `null` non-null variable are
covered; per-type input coercion of variable values and other request errors are not.
Theorems that need conforming variable values assume `Execution.variableValuesValid`,
which applies the same literal rules, alongside operation validity. A request error is
reported as null data with one counted error. Execution is a finite, pure model with
bounded recursion. Errors are represented by counts rather than detailed error objects.
An absent selection set and an empty one, `{}`, share a representation, so a leaf
field with `{}` and a composite field with no selection set, both invalid, cannot be
expressed.

Interface field implementations allow covariant return types, including
nullable-to-non-null strengthening within lists. Normalization validity has
separate operation-local assumptions; see [normal forms](theories/normal-form.md).

Not covered:

- Name grammar and reserved-name validation, including the `__` prefix. Names are
  modeled as uninterpreted strings; spelling restrictions are deliberately not modeled.
- Mutation and subscription execution.
- Custom directives and directive definitions beyond the modeled built-ins.
- Custom-scalar coercion, float literal magnitude, execution-time conversion of
  scalar values, and result coercion.
- Schema introspection, including `__schema` and `__type`.
- Request errors other than variable nullability, detailed execution errors,
  messages, paths, locations, and response `extensions`.
- Response serialization, transport, and HTTP behavior.
- Asynchronous resolver effects, host scheduling, resolver context, and resolver
  information metadata.
- Schema extensions and type-system extension syntax.

## Incremental-delivery draft: covered

The separate draft model shares the main schema, input, resolver, and response
abstractions. It covers:

- Inline-fragment `@defer`, field `@stream`, directive conditions and labels,
  aliases, runtime type conditions, and overlapping deferred selections.
- Deferred field grouping and shared work, initial list prefixes, subsequent
  streamed items, and zero-item stream lifecycles at exhausted initial boundaries.
- Initial and subsequent responses, pending IDs, patches, completion notices,
  batching, counted errors, and modeled failure/cancellation.
- Alternative finite work schedules, interrupted observations, and completed runs,
  under an explicit model-supplied scheduler contract.

The draft leaves scheduler behavior underspecified. The additional scheduler
contract is a proposed model contribution, not a claim of literal specification
coverage.

## Incremental-delivery draft: assumptions and exclusions

The main model's exclusions also apply. In addition:

- Incremental-delivery-specific validation and named-fragment delivery are not implemented.
- Directive placement/types, non-repeatability, literal unique labels, and
  non-overlapping streamed field selections are assumed valid.
- Stream execution includes a model extension for steps absent from the draft spec.
- Effectful resolvers, infinite sources, real-time availability, fairness, host
  future termination, and external transport cancellation are not modeled.
- Optional coalescing of later updates into the initial response is not modeled.
- Optional ignoring of active incremental directives is not modeled.

## Conformance checks: coverage boundary

graphql-js fixtures compare the main and named-fragment models' ordered response
data and execution-error counts. They do not compare detailed errors, transport,
or asynchronous behavior, and do not establish universal correctness of the
incremental model. The [fixture guide](../conformance/graphql-js/README.md)
documents the test workflow.
