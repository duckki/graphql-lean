import Proofs.GraphQL.Theories.ExecutionReadiness.VariableValues
import Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.Validity.Branches.Directives

/-! After spec 6.1.2 variable coercion, an `@skip`/`@include` variable fails to resolve to
a Boolean only when it is bound to `null`. -/

namespace GraphQL
namespace ExecutionReadiness

open Execution NormalForm.CompleteNormalization

-- A non-null constant of type `Boolean` is a Boolean literal.
private theorem boolean_of_correctType_boolean {schema : Schema} {value : ConstInputValue}
    (hvalue : Schema.ConstInputValueIsCorrectType schema value (.named "Boolean"))
    (hnotNull : value ≠ .null)
    : ∃ bit, value = .boolean bit := by
  cases hvalue with
  | nullNamed => exact absurd rfl hnotNull
  | objectNamed _ _ _ _ hlookup =>
      have hnone : schema.lookupInputObject "Boolean" = none := rfl
      rw [hnone] at hlookup
      cases hlookup
  | objectCustomScalar _ _ _ _ hlookup =>
      have hnone : schema.lookupCustomScalar "Boolean" = none := rfl
      rw [hnone] at hlookup
      cases hlookup
  | namedLeaf _ _ _ _ _ haccepts =>
      have htype : schema.lookupType "Boolean" = some (.builtinScalar .boolean) := rfl
      simp only [Schema.leafTypeAcceptsConstInputValue, htype] at haccepts
      cases value <;> simp_all [BuiltinScalar.acceptsConstInputValue]

theorem coercedVariableConditionsResolve_holds {schema : Schema} {operation : Operation}
    : CoercedVariableConditionsResolve schema operation := by
  intro hvalid variableValues coercedValues hvalues hcoerce
  constructor
  · intro hcomplete name hname hnull
    obtain ⟨bit, hbit⟩ := hcomplete name hname
    simp [inputValueBoolean?, hnull, ConstInputValue.toInputValue,
      InputValue.staticBoolean?] at hbit
  · intro hnotNull name hname
    have hsource : name ∈ selectionSetBooleanVariables operation.selectionSet :=
      (mem_dedupBoolVars_iff name _).1 hname
    obtain ⟨definition, hlookup, husage⟩ :=
      directiveIfArgumentValid_of_selectionSetBooleanVariables schema
        operation.variableDefinitions name (operation.rootType schema)
        operation.selectionSet hsource
        (Validation.operationDefinitionValid_selectionSetValid hvalid)
    have hmem : definition ∈ operation.variableDefinitions :=
      List.mem_of_find?_eq_some hlookup
    have hdefinitionName : definition.name = name := by
      simpa using List.find?_some hlookup
    have hbound :=
      variablesHaveValuesOrOmitted_of_coerceVariableValues hvalid hvalues.1 hcoerce
        definition hmem
    rw [hdefinitionName] at hbound
    rcases husage with ⟨hinput, _, hcompatible⟩
    -- The bound value is a Boolean literal; unbound is impossible, since validation gives
    -- the variable a non-null type or a non-null default.
    have hboolean
        : ∃ bit, lookupVariableValue? coercedValues name = some (.boolean bit) := by
      cases hentry : lookupVariableValue? coercedValues name with
      | none =>
          simp only [hentry] at hbound
          cases htype : definition.typeRef with
          | named typeName =>
              simp only [Validation.booleanNonNullType, htype,
                Validation.areInputTypesCompatible] at hcompatible
              obtain ⟨value, hdefault, _⟩ :=
                hcompatible.1.resolve_right (by simp [Validation.defaultValueNonNull])
              rw [hbound.2] at hdefault
              cases hdefault
          | list inner =>
              simp only [Validation.booleanNonNullType, htype,
                Validation.areInputTypesCompatible] at hcompatible
              exact False.elim hcompatible.2
          | nonNull inner =>
              simp [htype, TypeRef.isNonNull] at hbound
      | some value =>
          simp only [hentry] at hbound
          have hvalueNotNull : value ≠ .null := fun h => hnotNull name hname (h ▸ hentry)
          cases htype : definition.typeRef with
          | named typeName =>
              simp only [Validation.booleanNonNullType, htype,
                Validation.areInputTypesCompatible] at hcompatible
              rw [htype, hcompatible.2] at hbound
              obtain ⟨bit, rfl⟩ := boolean_of_correctType_boolean hbound hvalueNotNull
              exact ⟨bit, rfl⟩
          | list inner =>
              simp only [Validation.booleanNonNullType, htype,
                Validation.areInputTypesCompatible] at hcompatible
              exact False.elim hcompatible.2
          | nonNull inner =>
              cases inner with
              | named typeName =>
                  simp only [Validation.booleanNonNullType, htype,
                    Validation.areInputTypesCompatible] at hcompatible
                  rw [htype, hcompatible] at hbound
                  cases hbound with
                  | nonNull _ _ _ _ hinner =>
                      obtain ⟨bit, rfl⟩ := boolean_of_correctType_boolean hinner hvalueNotNull
                      exact ⟨bit, rfl⟩
              | list inner =>
                  simp only [Validation.booleanNonNullType, htype,
                    Validation.areInputTypesCompatible] at hcompatible
              | nonNull inner =>
                  simp [htype, TypeRef.isInputType] at hinput
    obtain ⟨bit, hentry⟩ := hboolean
    exact ⟨
      bit,
      by simp [inputValueBoolean?, hentry, ConstInputValue.toInputValue,
        InputValue.staticBoolean?]
    ⟩

end ExecutionReadiness
end GraphQL
