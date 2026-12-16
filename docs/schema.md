# Schemas And Well-Formedness

[`GraphQL.Schema`](../GraphQL/Schema.lean) defines raw type-system syntax and
lookup helpers. [`GraphQL.SchemaWellFormedness`](../GraphQL/SchemaWellFormedness.lean)
states the schema validity assumptions used by proofs. The target is the
[GraphQL September 2026 Edition](https://spec.graphql.org/September2026/).
See [operations](operations.md) for executable syntax and validation,
[execution](execution.md) for runtime behavior, and the
[conformance summary](spec-conformance.md) for coverage and exclusions.

## Representation

`Schema` stores the query root name and user-defined types. `Schema.allTypes`
adds the built-in scalars for lookup. `TypeDefinition` distinguishes scalars,
objects, interfaces, unions, enums, and input objects; `TypeRef` represents named,
list, and non-null references.

Object and interface definitions carry field definitions and lists of declared
interfaces. Field definitions carry output types and argument definitions. Input
value definitions carry input types and optional constant defaults.

`CustomScalarType` records a scalar's name without coercion rules. Custom scalars
are valid input and output leaf types; their constant defaults may contain opaque
object or list payloads. Those payloads do not use input-object field definitions.

`Schema.leafTypeAcceptsConstInputValue` states which literals a named leaf type
accepts, following the input coercion rules of spec 3.5 and 3.9:

| Type | Accepts |
|---|---|
| `Int` | an integer from -2^31 to 2^31 - 1 |
| `Float` | an integer or a float |
| `String` | a string |
| `Boolean` | a boolean |
| `ID` | a string or an integer |
| an enum | one of its own values, written as an enum literal |
| a custom scalar | any payload |

Float literals are kept as source text, so their magnitude is not checked. Constant
defaults (`Schema.ConstInputValueIsCorrectType`) and operation literals
(`Validation.ValueIsCorrectTypeAtLocation`) both use this rule at named leaf types.

`Schema.lookupDeclaredField` searches only explicit object/interface fields.
`Schema.lookupField` additionally supplies the implicit `__typename: String!`
field, with no arguments, on objects, interfaces, and unions. The implicit
definition takes precedence over conflicting raw declarations. It does not add
members to declared field lists or satisfy their non-emptiness requirement.

Raw syntax remains permissive. Invalid references, duplicate declarations,
self-implementation, and cycles are representable. Lookup and finite reachability
helpers do not require a well-formedness proof.

## Well-formedness

`SchemaWellFormedness.schemaWellFormed` combines name uniqueness, a query object
root, per-type well-formedness, input-object cycle checks, possible-object lookup
invariants, and compatible field definitions on possible runtime objects.
`WellFormedSchema` bundles a schema with this proof; it does not change the raw
representation or executable lookup functions.

Per-type predicates keep field and argument validity separate from type
membership and inheritance. For example, `fieldDefinitionWellFormed` checks the
output type and argument definitions, while `fieldDefinitionImplements` checks
return covariance and compatibility with an inherited field's arguments.

## Interface implementation

`possibleObjectFieldDefinitionsImplement` requires fields declared on a parent
type to have compatible definitions on every possible object type. Return types
are related by `Schema.outputTypeSubtype`, following the spec's
[interface implementation rules](https://spec.graphql.org/September2026/#sec-Objects).
An object field returning `String!` can implement an interface field returning
`String`; strengthening is also permitted recursively within lists.

`interfacesIncludeInherited` expresses `IsValidImplementation` step 1: every
declared interface's own interfaces must also appear in the implementing type's
declaration list. Both objects and interfaces satisfy this closure condition.
Interfaces must additionally exclude their own name from their implementation
list. Together, these rules exclude every nonempty inheritance cycle.

Runtime reachability remains separate from declaration validity. Its Boolean and
propositional helpers follow transitive inheritance even on cyclic or dangling
raw schemas; they do not silently complete an implementation list for validation.

Schema covariance is distinct from operation
[field-merge compatibility](operations.md#field-merging). Schema well-formedness
alone does not ensure that grounding abstract returns preserves operation
validity. The additional normalization premises are documented in
[normal forms](theories/normal-form.md#validity-preservation).

## Input-object cycles

`inputObjectCircularReferencesValid` combines two checks. Singular non-null input
fields must not form an unbroken cycle; nullable and list fields break that chain.
Separately, `inputDefaultExpansionAcyclic` rejects cycles reached by following
defaults for absent input-object fields. These checks do not prohibit finite
recursive supplied values through nullable or list fields. Runtime default
materialization is described in [execution](execution.md#inputs-and-defaults).

## Proofs and regressions

- `Proofs.GraphQL.SchemaWellFormedness.FieldLookup` derives field lookup and output
  type facts from well-formedness.
- `Proofs.GraphQL.Schema.LeafInputValues` shows that a type accepting a literal is
  not an input object, and that every other named input type accepts a non-null
  literal when its enums have values. `schemaWellFormed_leafTypeInhabited` in
  `Proofs.GraphQL.SchemaWellFormedness.InputInhabited` discharges the enum premise
  from well-formedness. `Tests.GraphQL.Schema.LeafInputValues` covers each rule and
  the rejected defaults, literals, and variable values.
- `Proofs.GraphQL.SchemaWellFormedness.PossibleTypes` supplies possible-object and
  covariance bridges used by execution and transformation proofs.
- `Proofs.GraphQL.SchemaWellFormedness.InterfaceInheritance` proves finite raw
  reachability correspondence, explicit ancestor membership, and cycle exclusion.
  `interfaceTypeWellFormed_noInheritanceCycle` requires an initial declared edge
  before a return path, since raw reachability itself is reflexive.
- `Tests.GraphQL.SchemaWellFormedness.InterfaceValidation` covers valid
  inheritance, missing ancestors, self-implementation, cycles, and invalid targets.
  `Tests.GraphQL.SchemaWellFormedness.InterfaceInheritance` separately checks
  permissive raw reachability.
- `Tests.GraphQL.SchemaWellFormedness.OutputCovariance` covers scalar and list
  strengthening, invalid weakening, and list-shape mismatch.
