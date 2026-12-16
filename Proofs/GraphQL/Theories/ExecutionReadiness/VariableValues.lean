import Proofs.GraphQL.Execution.VariableCoercion
import Proofs.GraphQL.Theories.ExecutionReadiness.SchemaConstraints
import Proofs.GraphQL.Theories.QueryInclusion.Execution

/-! After spec 6.1.2 variable coercion, validation leaves one cause of argument-coercion
failure: a variable bound to `null` read at a non-null input location. -/

namespace GraphQL
namespace ExecutionReadiness

open Execution SchemaWellFormedness NormalForm

-- Coercion leaves each declared variable bound to its supplied value or its default, and
-- unbound only when it is nullable without a default. With conforming supplied values,
-- every bound value, `null` included, has its variable's type.
theorem variablesHaveValuesOrOmitted_of_coerceVariableValues {schema : Schema}
    {operation : Operation} {variableValues coercedValues : VariableValues}
    (hvalid : Validation.operationDefinitionValid schema operation)
    (htyped : variableValuesConform schema operation variableValues)
    (hcoerce : coerceVariableValues operation variableValues = some coercedValues)
    : variablesHaveValuesOrOmitted schema operation.variableDefinitions
        coercedValues := by
  have hdefinitions := Validation.operationDefinitionValid_variableDefinitionsValid hvalid
  have hallowed := coerceVariableValues_allowed hcoerce
  obtain rfl := coerceVariableValues_eq_some hcoerce
  intro definition hmem
  have hat := QueryInclusion.lookupVariableValue?_applyVariableDefaults_at_definition
    hdefinitions.1 hmem variableValues
  have hallowedDefinition : variableValueAllowedBool variableValues definition = true :=
    List.all_eq_true.mp hallowed definition hmem
  cases hsupplied : lookupVariableValue? variableValues definition.name with
  | some value =>
      rw [hsupplied] at hat
      simp only [hat]
      exact htyped definition value hmem hsupplied
  | none =>
      rw [hsupplied] at hat
      cases hdefault : definition.defaultValue with
      | some defaultValue =>
          rw [hdefault] at hat
          simp only [hat]
          have hcorrect := (hdefinitions.2 definition hmem).2
          rw [hdefault] at hcorrect
          exact hcorrect
      | none =>
          rw [hdefault] at hat
          simp only [hat]
          refine ⟨?_, by trivial⟩
          simpa [variableValueAllowedBool, hsupplied, hdefault] using hallowedDefinition

-----------------------------------------------------------------------------------------
-- Necessity: successful coercion reads no `null` at a non-null location
-----------------------------------------------------------------------------------------

private theorem coerceInputValueListBounded_item_ne_error {schema : Schema}
    {values : VariableValues} {fuel : Nat} {inner : TypeRef}
    : ∀ {items : List InputValue} {coerced : List CoercedInputValue},
        coerceInputValueListBounded schema values fuel inner items = .ok coerced
        -> ∀ {item},
            item ∈ items
            -> coerceInputValueBounded schema values fuel inner item ≠ .error := by
  intro items
  induction items with
  | nil => intro _ _ _ hmem; cases hmem
  | cons head rest ih =>
      intro coerced h item hmem
      rcases List.mem_cons.mp hmem with rfl | hmem
      · intro herror
        simp [coerceInputValueListBounded, herror] at h
      · have hrest
            : ∃ restCoerced,
                coerceInputValueListBounded schema values fuel inner rest
                = .ok restCoerced := by
          cases hrestResult
                : coerceInputValueListBounded schema values fuel inner rest with
          | ok restCoerced => exact ⟨restCoerced, rfl⟩
          | error e =>
              simp only [coerceInputValueListBounded, hrestResult] at h
              split at h <;> (try split at h) <;> simp_all
        obtain ⟨restCoerced, hrest⟩ := hrest
        exact ih hrest hmem

private theorem coerceInputObjectFieldsBounded_field_ne_error {schema : Schema}
    {values : VariableValues} {fuel : Nat} {fields : List (Name × InputValue)}
    : ∀ {definitions : List InputValueDefinition}
        {coerced : List (Name × CoercedInputValue)},
        coerceInputObjectFieldsBounded schema values fuel definitions fields = .ok coerced
        -> ∀ {definition fieldValue},
            definition ∈ definitions
            -> lookupInputObjectFieldValue? fields definition.name = some fieldValue
            -> coerceInputValueBounded schema values fuel definition.inputType fieldValue
                ≠ .error := by
  intro definitions
  induction definitions with
  | nil => intro _ _ _ _ hmem; cases hmem
  | cons head rest ih =>
      intro coerced h definition fieldValue hmem hfield
      rw [coerceInputObjectFieldsBounded_cons] at h
      rcases List.mem_cons.mp hmem with rfl | hmem
      · intro herror
        simp [coerceInputObjectFieldValueBounded, hfield, herror] at h
      · have hrest
            : ∃ restCoerced,
                coerceInputObjectFieldsBounded schema values fuel rest fields
                = .ok restCoerced := by
          cases hrestResult
                : coerceInputObjectFieldsBounded schema values fuel rest fields with
          | ok restCoerced => exact ⟨restCoerced, rfl⟩
          | error e =>
              rw [hrestResult] at h
              split at h <;> simp_all
        obtain ⟨restCoerced, hrest⟩ := hrest
        exact ih hrest hmem hfield

-- Spec 6.4.1 rejects `null` at a non-null location, and the error reaches the enclosing
-- value, so coercion that does not fail reads every `null` at a nullable location.
theorem nullable_of_coerceInputValueBounded_ne_error {schema : Schema}
    {values : VariableValues} {value : InputValue} {locationType : TypeRef}
    {name : Name} {useType : TypeRef}
    (huse : InputValueVariableUse schema value locationType name useType)
    : ∀ {fuel},
        lookupVariableValue? values name = some .null
        -> coerceInputValueBounded schema values fuel locationType value ≠ .error
        -> useType.isNonNull = false := by
  induction huse with
  | «variable» variableName locationType =>
      intro fuel hnull hne
      cases fuel with
      | zero => simp [coerceInputValueBounded] at hne
      | succ fuel =>
          simp only [coerceInputValueBounded, hnull, ConstInputValue.toInputValue] at hne
          cases fuel with
          | zero => simp [coerceInputValueBounded] at hne
          | succ fuel =>
              cases locationType <;>
                simp_all [coerceInputValueBounded, TypeRef.isNonNull]
  | nonNull value inner _ _ hnotVariable _ ih =>
      intro fuel hnull hne
      cases fuel with
      | zero => simp [coerceInputValueBounded] at hne
      | succ fuel =>
          by_cases hvalueNull : value = .null
          · subst hvalueNull
            simp [coerceInputValueBounded] at hne
          · rw [coerceInputValueBounded_nonNull schema values fuel inner value hvalueNull
              hnotVariable] at hne
            exact ih hnull hne
  | listItem items inner _ _ _ hmem _ ih =>
      intro fuel hnull hne
      cases fuel with
      | zero => simp [coerceInputValueBounded] at hne
      | succ fuel =>
          cases hlist : coerceInputValueListBounded schema values fuel inner items with
          | ok coerced =>
              exact ih hnull (coerceInputValueListBounded_item_ne_error hlist hmem)
          | error e => simp [coerceInputValueBounded, hlist] at hne
  | singletonItem value inner variableName useType hnotList hnotVariable hinner ih =>
      intro fuel hnull hne
      cases fuel with
      | zero => simp [coerceInputValueBounded] at hne
      | succ fuel =>
          by_cases hvalueNull : value = .null
          · subst hvalueNull
            exact absurd hinner
              (InputValueVariableUse.not_toInputValue (value := ConstInputValue.null))
          · rw [coerceInputValueBounded_singleton schema values fuel inner value hvalueNull
              hnotVariable hnotList] at hne
            apply ih (fuel := fuel) hnull
            intro herror
            simp [herror] at hne
  | objectField fields _ inputObject _ _ _ _ hlookup hdefinition hfield _ ih =>
      intro fuel hnull hne
      cases fuel with
      | zero => simp [coerceInputValueBounded] at hne
      | succ fuel =>
          cases hknown : inputObjectFieldsKnownBool inputObject.inputFields fields with
          | false => simp [coerceInputValueBounded, hlookup, hknown] at hne
          | true =>
              cases hfields
                    : coerceInputObjectFieldsBounded schema values fuel
                        inputObject.inputFields fields with
              | ok coerced =>
                  exact ih hnull
                    (coerceInputObjectFieldsBounded_field_ne_error hfields hdefinition
                      hfield)
              | error e => simp [coerceInputValueBounded, hlookup, hknown, hfields] at hne

private theorem coerceArgumentValues_entry_ne_error {schema : Schema}
    {values : VariableValues} {arguments : List Argument}
    : ∀ {definitions : List InputValueDefinition},
        (coerceArgumentValues schema values definitions arguments).isSuccess = true
        -> ∀ {definition},
            definition ∈ definitions
            -> coerceArgumentValue schema values definition arguments ≠ .error := by
  intro definitions
  induction definitions with
  | nil => intro _ _ hmem; cases hmem
  | cons head rest ih =>
      intro h definition hmem
      cases hrest : coerceArgumentValues schema values rest arguments with
      | error => simp [coerceArgumentValues, hrest] at h
      | success coercedRest =>
          rcases List.mem_cons.mp hmem with rfl | hmem
          · intro herror
            simp [coerceArgumentValues, hrest, herror] at h
          · exact ih (by simp [hrest]) hmem

theorem argumentsNullVariablesAtNullable_of_coerceArgumentValues {schema : Schema}
    {values : VariableValues} {definitions : List InputValueDefinition}
    {arguments : List Argument}
    (h : (coerceArgumentValues schema values definitions arguments).isSuccess = true)
    : argumentsNullVariablesAtNullable schema values definitions arguments := by
  intro definition value hdefinition hlookup name useType huse hnull
  have hentry := coerceArgumentValues_entry_ne_error h hdefinition
  apply nullable_of_coerceInputValueBounded_ne_error huse hnull
    (fuel := coerceInputValueFuel schema values definition.inputType value)
  intro herror
  apply hentry
  simp [coerceArgumentValue, hlookup, coerceInputValue, herror]

mutual
  theorem selectionNullVariablesAtNullable_of_argumentsCoercible {schema : Schema}
      {values : VariableValues} {parentType : Name} (selection : Selection)
      (h : selectionArgumentsCoercible schema values parentType selection)
      : selectionNullVariablesAtNullable schema values parentType selection := by
    cases selection with
    | field responseName fieldName arguments directives children =>
        intro hdirectives definition hlookup
        obtain ⟨hcoerces, hchildren⟩ := h hdirectives definition hlookup
        exact ⟨
          argumentsNullVariablesAtNullable_of_coerceArgumentValues hcoerces,
          fun runtimeType hruntime =>
            selectionSetNullVariablesAtNullable_of_argumentsCoercible children
              (hchildren runtimeType hruntime)
        ⟩
    | inlineFragment condition directives children =>
        intro hdirectives hcondition
        exact selectionSetNullVariablesAtNullable_of_argumentsCoercible children
          (h hdirectives hcondition)

  theorem selectionSetNullVariablesAtNullable_of_argumentsCoercible {schema : Schema}
      {values : VariableValues} {parentType : Name} (selections : List Selection)
      (h : selectionSetArgumentsCoercible schema values parentType selections)
      : selectionSetNullVariablesAtNullable schema values parentType selections := by
    cases selections with
    | nil => trivial
    | cons head rest =>
        exact ⟨
          selectionNullVariablesAtNullable_of_argumentsCoercible head h.1,
          selectionSetNullVariablesAtNullable_of_argumentsCoercible rest h.2
        ⟩
end

-----------------------------------------------------------------------------------------
-- Sufficiency: valid inputs with no `null` at a non-null location coerce
-----------------------------------------------------------------------------------------

mutual
  theorem selectionArgumentsCoercible_of_variablesHaveValuesOrOmitted
      {schema : Schema} (hschema : schemaWellFormed schema)
      (hdefaults : schemaInterfaceArgumentDefaultsPreserved schema)
      {variables : List VariableDefinition} {values : VariableValues}
      (hvalues : variablesHaveValuesOrOmitted schema variables values)
      {sourceType runtimeType : Name}
      (hpossible : runtimeType ∈ schema.getPossibleTypes sourceType)
      (selection : Selection)
      (hvalid : Validation.selectionValid schema variables sourceType selection)
      (homitted : selectionCoercibleInPossibleTypes schema values runtimeType selection)
      (hnulls : selectionNullVariablesAtNullable schema values runtimeType selection)
      : selectionArgumentsCoercible schema values runtimeType selection := by
    cases selection with
    | field responseName fieldName arguments directives children =>
        intro hdirectives field hlookup
        have homitted := homitted hdirectives
        have hnulls := hnulls hdirectives field hlookup
        obtain ⟨source, hsource, harguments, hchildren⟩ :=
          Validation.selectionValid_field_lookup hvalid
        simp only [hlookup] at homitted
        constructor
        · exact coerceArgumentValues_success_of_implementation_of_omitted hschema hvalues
            (SchemaWellFormedness.schemaWellFormed_lookupField_wellFormed hschema hlookup).2
            (schemaWellFormed_possibleObject_lookupField_argumentsImplement hschema
              hpossible hsource hlookup)
            (schemaInterfaceArgumentDefaultsPreserved_lookupField hschema hdefaults
              hpossible hsource hlookup)
            harguments homitted.1 hnulls.1
        · intro childType hchildPossible
          have hmember : childType ∈ schema.getPossibleTypes field.outputType.namedType := by
            simpa [Schema.typeIncludesObjectBool] using hchildPossible
          have hsourcePossible := typeIncludesObjectBool_of_outputTypeSubtype_namedType schema
            (schemaWellFormed_possibleObject_lookupField_outputTypeSubtype hschema hpossible
              hsource hlookup)
            hchildPossible
          have hsourceMember
              : childType ∈ schema.getPossibleTypes source.outputType.namedType := by
            simpa [Schema.typeIncludesObjectBool] using hsourcePossible
          exact selectionSetArgumentsCoercible_of_variablesHaveValuesOrOmitted
            hschema hdefaults hvalues hsourceMember children
            (fieldSelectionSetValid_child_of_possibleType hchildren hsourceMember)
            (homitted.2 childType hmember) (hnulls.2 childType hchildPossible)
    | inlineFragment condition directives children =>
        cases condition with
        | none =>
            intro hdirectives _
            exact selectionSetArgumentsCoercible_of_variablesHaveValuesOrOmitted
              hschema hdefaults hvalues hpossible children
              (Validation.selectionValid_inlineFragment_none_selectionSetValid hvalid)
              (homitted hdirectives) (hnulls hdirectives trivial)
        | some condition =>
            intro hdirectives hcondition
            have hmember : runtimeType ∈ schema.getPossibleTypes condition := by
              simpa [Schema.typeIncludesObjectBool] using hcondition
            exact selectionSetArgumentsCoercible_of_variablesHaveValuesOrOmitted
              hschema hdefaults hvalues hmember children
              (Validation.selectionValid_inlineFragment_some_selectionSetValid hvalid)
              (homitted hdirectives hcondition) (hnulls hdirectives hcondition)

  theorem selectionSetArgumentsCoercible_of_variablesHaveValuesOrOmitted
      {schema : Schema} (hschema : schemaWellFormed schema)
      (hdefaults : schemaInterfaceArgumentDefaultsPreserved schema)
      {variables : List VariableDefinition} {values : VariableValues}
      (hvalues : variablesHaveValuesOrOmitted schema variables values)
      {sourceType runtimeType : Name}
      (hpossible : runtimeType ∈ schema.getPossibleTypes sourceType)
      (selections : List Selection)
      (hvalid : Validation.selectionSetValid schema variables sourceType selections)
      (homitted
        : selectionSetCoercibleInPossibleTypes schema values runtimeType selections)
      (hnulls : selectionSetNullVariablesAtNullable schema values runtimeType selections)
      : selectionSetArgumentsCoercible schema values runtimeType selections := by
    cases selections with
    | nil => trivial
    | cons head rest =>
        unfold Validation.selectionSetValid at hvalid
        exact ⟨
          selectionArgumentsCoercible_of_variablesHaveValuesOrOmitted hschema
            hdefaults hvalues hpossible head (hvalid head (by simp)) homitted.1 hnulls.1,
          selectionSetArgumentsCoercible_of_variablesHaveValuesOrOmitted hschema
            hdefaults hvalues hpossible rest
            (by
              unfold Validation.selectionSetValid
              exact fun selection hmem => hvalid selection (List.mem_cons_of_mem _ hmem))
            homitted.2 hnulls.2
        ⟩
end

theorem coercedVariableArgumentsCoercible_holds {schema : Schema} {operation : Operation}
    : CoercedVariableArgumentsCoercible schema operation := by
  intro hschema hvalid variableValues coercedValues hvalues hcoerce
  constructor
  · exact selectionSetNullVariablesAtNullable_of_argumentsCoercible _
  · intro hdefaults hnulls
    have hroot : schema.objectType (operation.rootType schema) := by
      cases operation.operationType
      exact hschema.2.1
    apply selectionSetArgumentsCoercible_of_variablesHaveValuesOrOmitted hschema hdefaults
      (variablesHaveValuesOrOmitted_of_coerceVariableValues hvalid hvalues.1 hcoerce)
      (sourceType := operation.rootType schema) ?_ operation.selectionSet
      (Validation.operationDefinitionValid_selectionSetValid hvalid)
      (operationCoercibleInPossibleTypes_of_schema hschema hdefaults hvalid coercedValues)
      hnulls
    simpa [Schema.typeIncludesObjectBool]
      using object_typeIncludesObjectBool_self schema hroot

end ExecutionReadiness
end GraphQL
