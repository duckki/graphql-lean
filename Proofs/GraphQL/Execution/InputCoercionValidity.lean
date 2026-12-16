import Proofs.GraphQL.Execution.InputCoercionSupport
import Proofs.GraphQL.Execution.InputValues
import Proofs.GraphQL.Validation.ConstantInputs

namespace GraphQL.Execution

-- Coercion of a valid input value either succeeds or leaves an unbound variable
-- undefined. A non-null location reached that way has a non-null default to fall back on.
def InputCoercionSucceedsOrOmits (values : VariableValues) (inputType : TypeRef)
    (value : InputValue) (locationDefault : Option ConstInputValue)
    (result : InputCoercionResult)
    : Prop :=
  (∃ coerced, result = .success coerced)
  ∨ (result = .undefined
      ∧ (∃ name, value = .variable name ∧ lookupVariableValue? values name = none)
      ∧ (inputType.isNonNull = true -> Validation.defaultValueNonNull locationDefault))

-- Constants contain no variables, so coercing one reads no variable.
private theorem mem_valuesToInputValues {values : List ConstInputValue}
    {item : InputValue} (hmem : item ∈ ConstInputValue.valuesToInputValues values)
    : ∃ value : ConstInputValue, value.toInputValue = item := by
  rw [Validation.valuesToInputValues_eq_map] at hmem
  obtain ⟨value, _, hvalue⟩ := List.mem_map.mp hmem
  exact ⟨value, hvalue⟩

private theorem lookupInputObjectFieldValue_objectFieldsToInputFields
    {fields : List (Name × ConstInputValue)} {name : Name} {fieldValue : InputValue}
    (hlookup
      : lookupInputObjectFieldValue? (ConstInputValue.objectFieldsToInputFields fields)
          name
        = some fieldValue)
    : ∃ value : ConstInputValue, value.toInputValue = fieldValue := by
  induction fields with
  | nil => simp [ConstInputValue.objectFieldsToInputFields,
      lookupInputObjectFieldValue?] at hlookup
  | cons head rest ih =>
      rcases head with ⟨fieldName, value⟩
      simp only [ConstInputValue.objectFieldsToInputFields, lookupInputObjectFieldValue?]
        at hlookup
      split at hlookup
      · exact ⟨value, Option.some.inj hlookup⟩
      · exact ih hlookup

theorem _root_.GraphQL.InputValueVariableUse.not_toInputValue {schema : Schema}
    {value : ConstInputValue} {locationType : TypeRef} {name : Name} {useType : TypeRef}
    : ¬ InputValueVariableUse schema value.toInputValue locationType name useType := by
  intro huse
  generalize hinput : value.toInputValue = input at huse
  induction huse generalizing value with
  | «variable» variableName _ =>
      exact Validation.toInputValue_ne_variable value variableName hinput
  | nonNull _ _ _ _ _ _ ih => exact ih hinput
  | listItem items _ item _ _ hmem _ ih =>
      cases value <;> simp [ConstInputValue.toInputValue] at hinput
      subst hinput
      obtain ⟨constant, hconstant⟩ := mem_valuesToInputValues hmem
      exact ih hconstant
  | singletonItem _ _ _ _ _ _ _ ih => exact ih hinput
  | objectField fields _ _ _ _ _ _ _ _ hfield _ ih =>
      cases value <;> simp [ConstInputValue.toInputValue] at hinput
      subst hinput
      obtain ⟨constant, hconstant⟩ :=
        lookupInputObjectFieldValue_objectFieldsToInputFields hfield
      exact ih hconstant

-- Declared variables bound to `null` are read only at nullable locations of `value`.
-- Undeclared names do not reach coercion of a valid value.
def declaredNullVariablesAtNullable (schema : Schema)
    (definitions : List VariableDefinition) (values : VariableValues)
    (value : InputValue) (inputType : TypeRef)
    : Prop :=
  ∀ name useType,
    InputValueVariableUse schema value inputType name useType
    -> (∃ definition, definition ∈ definitions ∧ definition.name = name)
    -> lookupVariableValue? values name = some .null
    -> useType.isNonNull = false

namespace declaredNullVariablesAtNullable

theorem of_inputValue {schema : Schema} {definitions : List VariableDefinition}
    {values : VariableValues} {value : InputValue} {inputType : TypeRef}
    (h : inputValueNullVariablesAtNullable schema values value inputType)
    : declaredNullVariablesAtNullable schema definitions values value inputType :=
  fun name useType huse _ hnull => h name useType huse hnull

theorem of_nonNullOrOmitted {schema : Schema} {definitions : List VariableDefinition}
    {values : VariableValues}
    (hvalues : variablesHaveNonNullValuesOrOmitted schema definitions values)
    (value : InputValue) (inputType : TypeRef)
    : declaredNullVariablesAtNullable schema definitions values value inputType := by
  rintro name _ _ ⟨definition, hmem, rfl⟩ hnull
  have hentry := hvalues definition hmem
  rw [hnull] at hentry
  exact absurd rfl hentry.1

theorem toInputValue {schema : Schema} {definitions : List VariableDefinition}
    {values : VariableValues} (value : ConstInputValue) (inputType : TypeRef)
    : declaredNullVariablesAtNullable schema definitions values value.toInputValue
        inputType :=
  fun _ _ huse => absurd huse InputValueVariableUse.not_toInputValue

end declaredNullVariablesAtNullable

theorem coerceInputValueBounded_succeedsOrOmits_of_valid_of_defaults
    (schema : Schema) (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (definitions : List VariableDefinition) (values : VariableValues)
    (hvalues : variablesHaveValuesOrOmitted schema definitions values)
    (reserve width : Nat)
    (hwidthFields
      : ∀ name inputObject definition,
          schema.lookupInputObject name = some inputObject
          -> definition ∈ inputObject.inputFields
          -> inputTypeCoercionDepth definition.inputType ≤ width)
    (hdefaults
      : ∀ name inputObject definition defaultValue,
          schema.lookupInputObject name = some inputObject
          -> definition ∈ inputObject.inputFields
          -> definition.defaultValue = some defaultValue
          -> ∀ fuel,
              reserve ≤ fuel
              -> ∃ coerced,
                  coerceInputValueBounded schema values fuel definition.inputType
                    defaultValue.toInputValue
                  = .success coerced)
    : ∀ fuel inputType value locationDefault,
        Validation.ValueIsCorrectTypeAtLocation schema definitions value inputType
          locationDefault
        -> declaredNullVariablesAtNullable schema definitions values value inputType
        -> inputTypeCoercionDepth inputType ≤ width
        -> inputCoercionBudget reserve width values inputType value ≤ fuel
        -> InputCoercionSucceedsOrOmits values inputType value locationDefault
            (coerceInputValueBounded schema values fuel inputType value) := by
  intro fuel
  induction fuel with
  | zero =>
      intro inputType value locationDefault _ _ _ hbudget
      have hpositive := inputTypeCoercionDepth_pos inputType
      unfold inputCoercionBudget at hbudget
      omega
  | succ fuel ih =>
      intro inputType value locationDefault hvalid hnulls hwidth hbudget
      -- A non-variable value never coerces to undefined.
      have hsuccess
          : ∀ {inputType value locationDefault},
              (∀ name, value ≠ InputValue.variable name)
              -> InputCoercionSucceedsOrOmits values inputType value locationDefault
                  (coerceInputValueBounded schema values fuel inputType value)
              -> ∃ coerced,
                  coerceInputValueBounded schema values fuel inputType value
                  = .success coerced := by
        intro inputType value locationDefault hnotVariable hresult
        rcases hresult with hresult | ⟨_, ⟨name, hname, _⟩, _⟩
        · exact hresult
        · exact absurd hname (hnotVariable name)
      cases hvalid with
      | «variable» name inputType locationDefault definition hinput hlookup husage =>
          have hmem : definition ∈ definitions := List.mem_of_find?_eq_some hlookup
          have hname : definition.name = name := by
            simpa using List.find?_some hlookup
          have hentry := hvalues definition hmem
          rw [hname] at hentry
          cases hvalue : lookupVariableValue? values name with
          | some value =>
              simp only [hvalue] at hentry
              -- A `null` value is read here, so the location is nullable.
              have htyped
                  : Schema.ConstInputValueIsCorrectType schema value inputType := by
                by_cases hnull : value = .null
                · subst hnull
                  have hnullable := hnulls name inputType (.variable name inputType)
                    ⟨definition, hmem, hname⟩ hvalue
                  cases inputType with
                  | named typeName => exact .nullNamed typeName hinput
                  | list inner => exact .nullList inner hinput
                  | nonNull inner => simp [TypeRef.isNonNull] at hnullable
                · exact Validation.constInputValue_correctType_of_variableUsageAllowed
                    hentry hnull husage
              have hsource := Validation.constInputValue_valid_toInputValue schema
                definitions locationDefault htyped
              have hsize
                  : inputCoercionSyntaxSize values value.toInputValue + 1
                    ≤ inputCoercionSyntaxSize values (.variable name) := by
                simp [inputCoercionSyntaxSize, referencedVariableValuesCoercionFuel,
                  hvalue, referencedVariableValuesCoercionFuel_const,
                  inputValueCoercionFuel]
              have hchild := inputCoercionBudget_child reserve width values
                (parentType := inputType) hsize hwidth
              obtain ⟨coerced, hcoerced⟩ := hsuccess
                (Validation.toInputValue_ne_variable value)
                (ih inputType value.toInputValue locationDefault hsource
                  (declaredNullVariablesAtNullable.toInputValue value inputType) hwidth
                  (by omega))
              exact Or.inl ⟨coerced, by simp [coerceInputValueBounded, hvalue, hcoerced]⟩
          | none =>
              simp only [hvalue] at hentry
              obtain ⟨hnullable, hdefault⟩ := hentry
              refine Or.inr
                ⟨by simp [coerceInputValueBounded, hvalue], ⟨name, rfl, hvalue⟩, ?_⟩
              exact Validation.defaultValueNonNull_of_variableUsageAllowed_nullable husage
                hnullable hdefault
      | nullNamed name _ _ =>
          exact Or.inl ⟨.null, by simp [coerceInputValueBounded]⟩
      | nullList inner _ _ =>
          exact Or.inl ⟨.null, by simp [coerceInputValueBounded]⟩
      | nonNull value inner _ _ hnotNull hnotVariable hinner =>
          have hwidthInner : inputTypeCoercionDepth inner ≤ width := by
            simp only [inputTypeCoercionDepth] at hwidth; omega
          have hbudgetInner
              : inputCoercionBudget reserve width values inner value ≤ fuel := by
            simp only [inputCoercionBudget, inputTypeCoercionDepth] at hbudget ⊢; omega
          obtain ⟨coerced, hcoerced⟩ :=
            hsuccess hnotVariable
              (ih inner value none hinner
                (fun name useType huse =>
                  hnulls name useType (.nonNull value inner name useType hnotVariable huse))
                hwidthInner hbudgetInner)
          exact Or.inl
            ⟨
              coerced,
              by rw [coerceInputValueBounded_nonNull
                schema values fuel inner value hnotNull hnotVariable, hcoerced]
            ⟩
      | list items inner _ _ hitems =>
          have hwidthInner : inputTypeCoercionDepth inner ≤ width := by
            simp only [inputTypeCoercionDepth] at hwidth; omega
          have hcoerceItems
              : ∀ item,
                  item ∈ items
                  -> (∃ coerced,
                        coerceInputValueBounded schema values fuel inner item
                        = .success coerced)
                      ∨ (coerceInputValueBounded schema values fuel inner item
                            = .undefined
                          ∧ inner.isNonNull = false) := by
            intro item hmem
            have hchild := inputCoercionBudget_child reserve width values
              (parentType := .list inner) (inputCoercionSyntaxSize_mem_list values hmem) hwidthInner
            rcases ih inner item none (hitems item hmem)
                (fun name useType huse =>
                  hnulls name useType (.listItem items inner item name useType hmem huse))
                hwidthInner (by omega) with
              hresult | ⟨hundefined, _, hdefault⟩
            · exact Or.inl hresult
            · refine Or.inr ⟨hundefined, ?_⟩
              cases hnonNull : inner.isNonNull with
              | false => rfl
              | true =>
                  obtain ⟨_, hnone, _⟩ := hdefault hnonNull
                  cases hnone
          obtain ⟨coerced, hcoerced⟩ :=
            coerceInputValueListBounded_success_of_items_or_undefined hcoerceItems
          exact Or.inl ⟨.list coerced, by simp [coerceInputValueBounded, hcoerced]⟩
      | objectCustomScalar fields name _ scalar _ hlookup hconst =>
          obtain ⟨coerced, heq⟩ := hconst
          refine Or.inl ⟨coerced, ?_⟩
          rw [heq]
          exact coerceInputValueBounded_customScalar_const schema values fuel name scalar
            coerced hlookup
      | objectNamed fields name _ inputObject _ hlookup hfields =>
          have hobjectWell
              : SchemaWellFormedness.inputObjectTypeWellFormed schema inputObject :=
            hschema.2.2.1 (.inputObject inputObject)
              (SchemaWellFormedness.lookupInputObject_mem hlookup)
          cases hfields with
          | intro _ _ _ hknown htyped hrequired _ =>
              have hknownBool := inputObjectFieldsKnownBool_of_known hknown
              have hreserve : reserve ≤ fuel := by
                simp only [inputCoercionBudget, inputTypeCoercionDepth] at hbudget; omega
              have hfieldCoercion
                  : ∀ definition,
                      definition ∈ inputObject.inputFields
                      -> coerceInputObjectFieldValueBounded schema values fuel definition
                            fields
                          ≠ .error := by
                intro definition hdefinition
                cases hsupplied : lookupInputObjectFieldValue? fields definition.name with
                | some value =>
                    have hmem := lookupInputObjectFieldValue_mem hsupplied
                    have hlookupDef :=
                      SchemaWellFormedness.inputValueDefinitions_lookupArgument_of_mem
                        hobjectWell.2.1 hdefinition
                    have hsource :=
                      htyped definition.name value definition hmem hlookupDef
                    have hfieldWidth :=
                      hwidthFields name inputObject definition hlookup hdefinition
                    have hchild := inputCoercionBudget_child reserve width values
                      (parentType := .named name) (inputCoercionSyntaxSize_mem_object values hmem) hfieldWidth
                    rcases ih definition.inputType value definition.defaultValue
                        hsource
                        (fun variableName useType huse =>
                          hnulls variableName useType
                            (.objectField fields name inputObject definition value
                              variableName useType hlookup hdefinition hsupplied huse))
                        hfieldWidth (by omega) with
                      ⟨coerced, hcoerced⟩ | ⟨hundefined, _, hdefaultNonNull⟩
                    · simp [coerceInputObjectFieldValueBounded, hsupplied, hcoerced]
                    · cases hdefault : definition.defaultValue with
                      | some defaultValue =>
                          obtain ⟨coerced, hcoerced⟩ :=
                            hdefaults name inputObject definition defaultValue
                              hlookup hdefinition hdefault fuel hreserve
                          simp [coerceInputObjectFieldValueBounded, hsupplied, hundefined,
                            hdefault, hcoerced]
                      | none =>
                          have hnullable : definition.inputType.isNonNull = false := by
                            cases hnonNull : definition.inputType.isNonNull with
                            | false => rfl
                            | true =>
                                obtain ⟨_, hnone, _⟩ := hdefaultNonNull hnonNull
                                rw [hdefault] at hnone
                                cases hnone
                          simp [coerceInputObjectFieldValueBounded, hsupplied, hundefined,
                            hdefault, hnullable]
                | none =>
                    cases hdefault : definition.defaultValue with
                    | some defaultValue =>
                        obtain ⟨coerced, hcoerced⟩ :=
                          hdefaults name inputObject definition defaultValue
                            hlookup hdefinition hdefault fuel hreserve
                        simp [coerceInputObjectFieldValueBounded, hsupplied, hdefault,
                          hcoerced]
                    | none =>
                        have hnullable : definition.inputType.isNonNull = false := by
                          cases htype : definition.inputType with
                          | named _ => rfl
                          | list _ => rfl
                          | nonNull inner =>
                              have hreq : definition.isRequired := by
                                simp [InputValueDefinition.isRequired, htype, hdefault]
                              have hpresent := hrequired definition hdefinition hreq
                              rw [← lookupInputObjectFieldValue_eq_validation, hsupplied]
                                at hpresent
                              cases hpresent
                        simp [coerceInputObjectFieldValueBounded, hsupplied, hdefault,
                          hnullable]
              obtain ⟨coerced, hcoerced⟩ :=
                coerceInputObjectFieldsBounded_success_of_fields hfieldCoercion
              exact Or.inl
                ⟨
                  .object coerced,
                  by simp [coerceInputValueBounded, hlookup, hknownBool, hcoerced]
                ⟩
      | objectAsListItem fields inner _ _ hitem =>
          cases hitem with
          | intro _ _ hinner =>
              have hwidthInner : inputTypeCoercionDepth inner ≤ width := by
                simp only [inputTypeCoercionDepth] at hwidth; omega
              have hbudgetInner
                  : inputCoercionBudget reserve width values inner (.object fields)
                    ≤ fuel := by
                simp only [inputCoercionBudget, inputTypeCoercionDepth] at hbudget ⊢; omega
              obtain ⟨coerced, hcoerced⟩ := hsuccess (by simp)
                (ih inner (.object fields) none hinner
                  (fun name useType huse =>
                    hnulls name useType
                      (.singletonItem (.object fields) inner name useType (by simp)
                        (by simp) huse))
                  hwidthInner hbudgetInner)
              exact Or.inl ⟨.list [coerced], by simp [coerceInputValueBounded, hcoerced]⟩
      | singletonListItem value inner _ _ hnotList _ hnotNull hnotVariable hinner =>
          have hwidthInner : inputTypeCoercionDepth inner ≤ width := by
            simp only [inputTypeCoercionDepth] at hwidth; omega
          have hbudgetInner
              : inputCoercionBudget reserve width values inner value ≤ fuel := by
            simp only [inputCoercionBudget, inputTypeCoercionDepth] at hbudget ⊢; omega
          obtain ⟨coerced, hcoerced⟩ :=
            hsuccess hnotVariable
              (ih inner value none hinner
                (fun name useType huse =>
                  hnulls name useType
                    (.singletonItem value inner name useType hnotList hnotVariable huse))
                hwidthInner hbudgetInner)
          refine Or.inl ⟨.list [coerced], ?_⟩
          rw [coerceInputValueBounded_singleton schema values fuel inner value
            hnotNull hnotVariable hnotList, hcoerced]
      | namedLeaf value name _ _ hnotObject hnotNull hnotVariable hconst =>
          obtain ⟨coerced, heq, haccepts⟩ := hconst
          have hlookup := Schema.leafTypeAcceptsConstInputValue_lookupInputObject haccepts
          have hconverted : ConstInputValue.ofInputValue? value = some coerced :=
            heq ▸ ofInputValue_toInputValue coerced
          refine Or.inl ⟨coerced, ?_⟩
          cases value <;> simp_all [coerceInputValueBounded]

-- With every declared variable bound to a non-null value, a valid variable use is never
-- undefined.
theorem lookupVariableValue_ne_none_of_valid
    {schema : Schema} {definitions : List VariableDefinition} {values : VariableValues}
    (hvalues : variablesHaveNonNullValues schema definitions values)
    {name : Name} {inputType : TypeRef} {locationDefault : Option ConstInputValue}
    (hvalid
      : Validation.ValueIsCorrectTypeAtLocation schema definitions (.variable name)
          inputType locationDefault)
    : lookupVariableValue? values name ≠ none := by
  cases hvalid with
  | «variable» _ _ _ definition _ hlookup _ =>
      have hmem : definition ∈ definitions := List.mem_of_find?_eq_some hlookup
      have hname : definition.name = name := by
        simpa using List.find?_some hlookup
      obtain ⟨value, hvalue, _⟩ := hvalues definition hmem
      rw [← hname, hvalue]
      simp
  | nonNull _ _ _ _ _ hnotVariable _ => exact absurd rfl (hnotVariable name)
  | singletonListItem _ _ _ _ _ _ _ hnotVariable _ => exact absurd rfl (hnotVariable name)
  | namedLeaf _ _ _ _ _ _ hnotVariable _ =>
      exact absurd rfl (hnotVariable name)

theorem coerceInputValueBounded_success_of_valid_of_defaults
    (schema : Schema) (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (definitions : List VariableDefinition) (values : VariableValues)
    (hvalues : variablesHaveNonNullValues schema definitions values)
    (reserve width : Nat)
    (hwidthFields
      : ∀ name inputObject definition,
          schema.lookupInputObject name = some inputObject
          -> definition ∈ inputObject.inputFields
          -> inputTypeCoercionDepth definition.inputType ≤ width)
    (hdefaults
      : ∀ name inputObject definition defaultValue,
          schema.lookupInputObject name = some inputObject
          -> definition ∈ inputObject.inputFields
          -> definition.defaultValue = some defaultValue
          -> ∀ fuel,
              reserve ≤ fuel
              -> ∃ coerced,
                  coerceInputValueBounded schema values fuel definition.inputType
                    defaultValue.toInputValue
                  = .success coerced)
    : ∀ fuel inputType value locationDefault,
        Validation.ValueIsCorrectTypeAtLocation schema definitions value inputType
          locationDefault
        -> inputTypeCoercionDepth inputType ≤ width
        -> inputCoercionBudget reserve width values inputType value ≤ fuel
        -> ∃ coerced,
            coerceInputValueBounded schema values fuel inputType value
            = .success coerced := by
  intro fuel inputType value locationDefault hvalid hwidth hbudget
  have hvaluesOrOmitted :=
    variablesHaveNonNullValuesOrOmitted_of_variablesHaveNonNullValues hvalues
  rcases coerceInputValueBounded_succeedsOrOmits_of_valid_of_defaults schema hschema
      definitions values
      (variablesHaveValuesOrOmitted_of_variablesHaveNonNullValuesOrOmitted
        hvaluesOrOmitted)
      reserve width hwidthFields hdefaults fuel inputType value locationDefault hvalid
      (declaredNullVariablesAtNullable.of_nonNullOrOmitted hvaluesOrOmitted value
        inputType)
      hwidth hbudget with
    hsuccess | ⟨_, ⟨name, hname, hlookup⟩, _⟩
  · exact hsuccess
  · subst hname
    exact absurd hlookup (lookupVariableValue_ne_none_of_valid hvalues hvalid)

theorem inputValueDefinition_depth_le {definitions : List InputValueDefinition}
    {definition : InputValueDefinition} (hmem : definition ∈ definitions)
    : inputTypeCoercionDepth definition.inputType
      ≤ inputValueDefinitionsCoercionDepth definitions := by
  induction definitions with
  | nil => cases hmem
  | cons head rest ih =>
      rcases List.mem_cons.mp hmem with rfl | hmem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

theorem inputObjectField_depth_le_schema {schema : Schema} {name : Name}
    {inputObject : InputObjectType} {definition : InputValueDefinition}
    (hlookup : schema.lookupInputObject name = some inputObject)
    (hmem : definition ∈ inputObject.inputFields)
    : inputTypeCoercionDepth definition.inputType ≤ schemaInputCoercionDepth schema := by
  have hobject := SchemaWellFormedness.lookupInputObject_mem hlookup
  have hfield := inputValueDefinition_depth_le hmem
  unfold schemaInputCoercionDepth
  generalize schema.types = types at hobject ⊢
  induction types with
  | nil => cases hobject
  | cons head rest ih =>
      rcases List.mem_cons.mp hobject with heq | hmem
      · subst head
        exact Nat.le_trans hfield (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

-- The remaining schema-only obligation: every input-object field default succeeds
-- within the part of the budget reserved for schema defaults.
def schemaInputDefaultsCoercible (schema : Schema) : Prop :=
  ∀ name inputObject definition defaultValue,
    schema.lookupInputObject name = some inputObject
    -> definition ∈ inputObject.inputFields
    -> definition.defaultValue = some defaultValue
    -> ∀ values fuel,
        schemaInputCoercionFuel schema * schemaInputCoercionDepth schema ≤ fuel
        -> ∃ coerced,
            coerceInputValueBounded schema values fuel definition.inputType
              defaultValue.toInputValue
            = .success coerced

theorem coerceInputValue_succeedsOrOmits_of_valid_of_defaults
    {schema : Schema} (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hdefaults : schemaInputDefaultsCoercible schema)
    {definitions : List VariableDefinition} {values : VariableValues}
    (hvalues : variablesHaveValuesOrOmitted schema definitions values)
    {inputType : TypeRef} {value : InputValue} {locationDefault : Option ConstInputValue}
    (hvalid
      : Validation.ValueIsCorrectTypeAtLocation schema definitions value inputType
          locationDefault)
    (hnulls : declaredNullVariablesAtNullable schema definitions values value inputType)
    : InputCoercionSucceedsOrOmits values inputType value locationDefault
        (coerceInputValue schema values inputType value) := by
  let width := max (inputTypeCoercionDepth inputType) (schemaInputCoercionDepth schema)
  let reserve := schemaInputCoercionFuel schema * width
  have hwidthFields : ∀ name inputObject definition,
      schema.lookupInputObject name = some inputObject ->
      definition ∈ inputObject.inputFields -> inputTypeCoercionDepth definition.inputType ≤ width := by
    intro name object definition hlookup hmem
    exact Nat.le_trans (inputObjectField_depth_le_schema hlookup hmem) (Nat.le_max_right _ _)
  have hdefaultFuel : schemaInputCoercionFuel schema * schemaInputCoercionDepth schema ≤ reserve :=
    Nat.mul_le_mul_left _ (Nat.le_max_right _ _)
  apply coerceInputValueBounded_succeedsOrOmits_of_valid_of_defaults schema hschema
    definitions values hvalues reserve width hwidthFields
    (fun name object definition defaultValue hlookup hmem hdefault fuel hfuel =>
      hdefaults name object definition defaultValue hlookup hmem hdefault values fuel
        (Nat.le_trans hdefaultFuel hfuel))
    _ inputType value locationDefault hvalid hnulls (Nat.le_max_left _ _)
  have hpositive := inputCoercionSyntaxSize_pos values value
  have hsplit : inputCoercionSyntaxSize values value =
      (inputCoercionSyntaxSize values value - 1) + 1 := by omega
  have hmul := congrArg (fun n => n * width) hsplit
  simp only [Nat.add_mul, Nat.one_mul] at hmul
  have hwidth : inputTypeCoercionDepth inputType ≤ width := Nat.le_max_left _ _
  unfold coerceInputValueFuel
  rw [Nat.add_assoc]
  change reserve + (inputCoercionSyntaxSize values value - 1) * width
    + inputTypeCoercionDepth inputType ≤ (schemaInputCoercionFuel schema
      + inputCoercionSyntaxSize values value) * width
  rw [Nat.add_mul]
  change reserve + _ + _ ≤ reserve + _
  omega

theorem coerceInputValue_success_of_valid_of_defaults
    {schema : Schema} (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hdefaults : schemaInputDefaultsCoercible schema)
    {definitions : List VariableDefinition} {values : VariableValues}
    (hvalues : variablesHaveNonNullValues schema definitions values)
    {inputType : TypeRef} {value : InputValue} {locationDefault : Option ConstInputValue}
    (hvalid
      : Validation.ValueIsCorrectTypeAtLocation schema definitions value inputType
          locationDefault)
    : ∃ coerced, coerceInputValue schema values inputType value = .success coerced := by
  have hvaluesOrOmitted :=
    variablesHaveNonNullValuesOrOmitted_of_variablesHaveNonNullValues hvalues
  rcases coerceInputValue_succeedsOrOmits_of_valid_of_defaults hschema hdefaults
      (variablesHaveValuesOrOmitted_of_variablesHaveNonNullValuesOrOmitted
        hvaluesOrOmitted)
      hvalid
      (declaredNullVariablesAtNullable.of_nonNullOrOmitted hvaluesOrOmitted value
        inputType) with
    hsuccess | ⟨_, ⟨name, hname, hlookup⟩, _⟩
  · exact hsuccess
  · subst hname
    exact absurd hlookup (lookupVariableValue_ne_none_of_valid hvalues hvalid)

end GraphQL.Execution
