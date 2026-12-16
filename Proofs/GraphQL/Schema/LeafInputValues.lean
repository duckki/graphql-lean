import GraphQL.Schema

/-! Literal acceptance at named leaf input types.

A type that accepts a literal through `Schema.leafTypeAcceptsConstInputValue` is not an
input object. Every named input type other than an input object accepts some non-null,
non-object literal, provided an enum there has a value.
-/

namespace GraphQL.Schema

theorem leafTypeAcceptsConstInputValue_lookupInputObject {schema : Schema} {name : Name}
    {value : ConstInputValue}
    (haccepts : schema.leafTypeAcceptsConstInputValue name value)
    : schema.lookupInputObject name = none := by
  unfold leafTypeAcceptsConstInputValue at haccepts
  unfold lookupInputObject
  split at haccepts <;> simp_all

theorem exists_leafTypeAcceptsConstInputValue {schema : Schema} {name : Name}
    (hinput : (TypeRef.named name).isInputType schema)
    (hlookup : schema.lookupInputObject name = none)
    (henum
      : ∀ enumType,
          schema.lookupType name = some (.enum enumType) -> enumType.values ≠ [])
    : ∃ value : ConstInputValue,
        value ≠ .null
        ∧ (∀ fields, value ≠ .object fields)
        ∧ schema.leafTypeAcceptsConstInputValue name value := by
  obtain ⟨definition, hdefinition, hinputDefinition⟩ := hinput
  cases definition with
  | builtinScalar scalar =>
      cases scalar
      case boolean =>
        refine ⟨.boolean true, by simp, by simp, ?_⟩
        simp [leafTypeAcceptsConstInputValue, hdefinition,
          BuiltinScalar.acceptsConstInputValue]
      case string =>
        refine ⟨.string "", by simp, by simp, ?_⟩
        simp [leafTypeAcceptsConstInputValue, hdefinition,
          BuiltinScalar.acceptsConstInputValue]
      all_goals
        refine ⟨.int 1, by simp, by simp, ?_⟩
        simp [leafTypeAcceptsConstInputValue, hdefinition,
          BuiltinScalar.acceptsConstInputValue]
  | customScalar scalar =>
      refine ⟨.int 1, by simp, by simp, ?_⟩
      simp [leafTypeAcceptsConstInputValue, hdefinition]
  | enum enumType =>
      cases hvalues : enumType.values with
      | nil => exact absurd hvalues (henum enumType hdefinition)
      | cons first _ =>
          refine ⟨.enum first, by simp, by simp, ?_⟩
          simp [leafTypeAcceptsConstInputValue, hdefinition, hvalues]
  | inputObject inputObject =>
      simp [lookupInputObject, hdefinition] at hlookup
  | object _ | interface _ | union _ =>
      cases hinputDefinition

end GraphQL.Schema
