import GraphQL.Execution
import GraphQL.Theories.ExecutionReadiness
import GraphQL.Validation

/-! Spec 6.1.2 variable coercion: request errors and the coerced environment. -/

namespace GraphQL.Execution

theorem coerceVariableValues_eq_some_iff {operation : Operation}
    {variableValues coercedValues : VariableValues}
    : coerceVariableValues operation variableValues = some coercedValues
      ↔ operation.variableDefinitions.all (variableValueAllowedBool variableValues) = true
        ∧ coercedValues = applyVariableDefaults operation variableValues := by
  unfold coerceVariableValues
  cases operation.variableDefinitions.all (variableValueAllowedBool variableValues) with
  | true =>
      simp only [↓reduceIte, Option.some.injEq, true_and]
      exact eq_comm
  | false => simp

-- A successful coercion yields the default-materialized environment.
theorem coerceVariableValues_eq_some {operation : Operation}
    {variableValues coercedValues : VariableValues}
    (hcoerce : coerceVariableValues operation variableValues = some coercedValues)
    : coercedValues = applyVariableDefaults operation variableValues :=
  (coerceVariableValues_eq_some_iff.mp hcoerce).2

theorem coerceVariableValues_allowed {operation : Operation}
    {variableValues coercedValues : VariableValues}
    (hcoerce : coerceVariableValues operation variableValues = some coercedValues)
    : operation.variableDefinitions.all (variableValueAllowedBool variableValues)
      = true :=
  (coerceVariableValues_eq_some_iff.mp hcoerce).1

theorem coerceVariableValues_of_allowed {operation : Operation}
    {variableValues : VariableValues}
    (hallowed
      : operation.variableDefinitions.all (variableValueAllowedBool variableValues)
        = true)
    : coerceVariableValues operation variableValues
      = some (applyVariableDefaults operation variableValues) :=
  coerceVariableValues_eq_some_iff.mpr ⟨hallowed, rfl⟩

theorem coerceVariableValues_eq_some_of_isSome {operation : Operation}
    {variableValues : VariableValues}
    (hcoerce : (coerceVariableValues operation variableValues).isSome = true)
    : coerceVariableValues operation variableValues
      = some (applyVariableDefaults operation variableValues) := by
  cases hresult : coerceVariableValues operation variableValues with
  | none => simp [hresult] at hcoerce
  | some coercedValues => rw [coerceVariableValues_eq_some hresult]

-- A conforming supplied value is not `null` at a non-null type.
private theorem conformingValue_ne_null_of_nonNull {schema : Schema}
    {definition : VariableDefinition} {value : ConstInputValue}
    (hcorrect : Schema.ConstInputValueIsCorrectType schema value definition.typeRef)
    (hnonNull : definition.typeRef.isNonNull = true)
    : value ≠ .null := by
  intro hnull
  subst hnull
  cases htype : definition.typeRef with
  | nonNull inner =>
      rw [htype] at hcorrect
      cases hcorrect
      contradiction
  | named typeName => simp [htype, TypeRef.isNonNull] at hnonNull
  | list inner => simp [htype, TypeRef.isNonNull] at hnonNull

-- Valid variable values are exactly conforming values that pass coercion: conformance
-- rules out a supplied `null` at a non-null type, so coercion adds only the required
-- variables.
theorem variableValuesValid_iff_coerces {schema : Schema} {operation : Operation}
    {variableValues : VariableValues}
    : variableValuesValid schema operation variableValues
      ↔ variableValuesConform schema operation variableValues
        ∧ (coerceVariableValues operation variableValues).isSome = true := by
  constructor
  · rintro ⟨hconform, hrequired⟩
    refine ⟨hconform, ?_⟩
    have hallowed
        : operation.variableDefinitions.all (variableValueAllowedBool variableValues)
          = true := by
      rw [List.all_eq_true]
      intro definition hmem
      unfold variableValueAllowedBool
      cases hlookup : lookupVariableValue? variableValues definition.name with
      | none =>
          cases hnonNull : definition.typeRef.isNonNull with
          | false => simp
          | true =>
              cases hdefault : definition.defaultValue with
              | none =>
                  have hsupplied := hrequired definition hmem hnonNull hdefault
                  simp [hlookup] at hsupplied
              | some _ => simp
      | some value =>
          cases value
          case null =>
            cases hnonNull : definition.typeRef.isNonNull with
            | false => simp
            | true =>
                exact absurd rfl (conformingValue_ne_null_of_nonNull
                  (hconform definition .null hmem hlookup) hnonNull)
          all_goals rfl
    simp [coerceVariableValues_of_allowed hallowed]
  · rintro ⟨hconform, hcoerces⟩
    refine ⟨hconform, ?_⟩
    intro definition hmem hnonNull hdefault
    have hallowed := coerceVariableValues_allowed
      (coerceVariableValues_eq_some_of_isSome hcoerces)
    have hdefinition := List.all_eq_true.mp hallowed definition hmem
    unfold variableValueAllowedBool at hdefinition
    cases hlookup : lookupVariableValue? variableValues definition.name with
    | none => simp [hlookup, hnonNull, hdefault] at hdefinition
    | some _ => rfl

-- Valid variable values pass coercion.
theorem variableValuesValid.coerces {schema : Schema} {operation : Operation}
    {variableValues : VariableValues}
    (hvalid : variableValuesValid schema operation variableValues)
    : (coerceVariableValues operation variableValues).isSome = true :=
  (variableValuesValid_iff_coerces.mp hvalid).2

-- Coercion reads only the operation's variable definitions.
theorem coerceVariableValues_congr {left right : Operation}
    (hdefinitions : left.variableDefinitions = right.variableDefinitions)
    (variableValues : VariableValues)
    : coerceVariableValues left variableValues
      = coerceVariableValues right variableValues := by
  simp [coerceVariableValues, applyVariableDefaults, hdefinitions]

theorem coerceVariableValues_isSome_iff {operation : Operation}
    {variableValues : VariableValues}
    : (coerceVariableValues operation variableValues).isSome = true
      ↔ ∀ definition,
          definition ∈ operation.variableDefinitions
          -> variableValueAllowedBool variableValues definition = true := by
  unfold coerceVariableValues
  rw [← List.all_eq_true]
  cases operation.variableDefinitions.all (variableValueAllowedBool variableValues) <;>
    simp

-- Equivalent definitions share name, type, and default presence, so they impose the
-- same request-error rule.
theorem variableValueAllowedBool_eq_of_equivalent {left right : VariableDefinition}
    (hequivalent : VariableDefinition.equivalent left right)
    (variableValues : VariableValues)
    : variableValueAllowedBool variableValues left
      = variableValueAllowedBool variableValues right := by
  rcases left with ⟨leftName, leftType, leftDefault⟩
  rcases right with ⟨rightName, rightType, rightDefault⟩
  rcases hequivalent with ⟨hname, htype, hdefault⟩
  simp only at hname htype
  subst hname
  subst htype
  cases leftDefault <;> cases rightDefault <;> simp_all [variableValueAllowedBool]

theorem coerceVariableValues_isSome_eq_of_variableDefinitionsSyntacticallyEquivalent
    {left right : Operation}
    (hdefinitions
      : variableDefinitionsSyntacticallyEquivalent left.variableDefinitions
          right.variableDefinitions)
    (variableValues : VariableValues)
    : (coerceVariableValues left variableValues).isSome
      = (coerceVariableValues right variableValues).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [coerceVariableValues_isSome_iff, coerceVariableValues_isSome_iff]
  constructor
  · intro hleft definition hmem
    obtain ⟨source, hsource, hequivalent⟩ := hdefinitions.2 definition hmem
    rw [← variableValueAllowedBool_eq_of_equivalent hequivalent]
    exact hleft source hsource
  · intro hright definition hmem
    obtain ⟨target, htarget, hequivalent⟩ := hdefinitions.1 definition hmem
    rw [variableValueAllowedBool_eq_of_equivalent hequivalent]
    exact hright target htarget

theorem lookupVariableValue?_applyVariableDefaults_of_not_mem
    (operation : Operation) (variableValues : VariableValues) (name : Name)
    (hname : name ∉ operation.variableDefinitions.map VariableDefinition.name)
    : lookupVariableValue? (applyVariableDefaults operation variableValues) name
      = lookupVariableValue? variableValues name := by
  unfold applyVariableDefaults
  generalize operation.variableDefinitions = definitions at hname
  induction definitions generalizing variableValues with
  | nil => rfl
  | cons definition rest ih =>
      simp only [List.map_cons, List.mem_cons, not_or] at hname
      simp only [List.foldl_cons]
      apply (ih _ hname.2).trans
      split
      · rfl
      · split
        · simp only [lookupVariableValue?]
          split
          · rename_i heq
            exact (hname.1 heq.symm).elim
          · rfl
        · rfl

-- With unique variable names, a declared variable keeps its supplied value or takes its
-- operation default.
theorem lookupVariableValue?_applyVariableDefaults_of_mem
    {operation : Operation} {definition : VariableDefinition}
    (hnodup : (operation.variableDefinitions.map VariableDefinition.name).Nodup)
    (hdefinition : definition ∈ operation.variableDefinitions)
    (variableValues : VariableValues)
    : lookupVariableValue? (applyVariableDefaults operation variableValues)
        definition.name
      = match lookupVariableValue? variableValues definition.name with
        | some value => some value
        | none => definition.defaultValue := by
  unfold applyVariableDefaults
  generalize operation.variableDefinitions = definitions at hnodup hdefinition
  induction definitions generalizing variableValues with
  | nil => simp at hdefinition
  | cons candidate rest ih =>
      let restOperation : Operation := { selectionSet := [], variableDefinitions := rest }
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hdefinition with rfl | hrest
      · simp only [List.foldl_cons]
        refine (lookupVariableValue?_applyVariableDefaults_of_not_mem restOperation _
          definition.name hnodup.1).trans ?_
        cases hlookup : lookupVariableValue? variableValues definition.name with
        | some value => simp [hlookup]
        | none =>
            cases definition.defaultValue <;> simp [hlookup, lookupVariableValue?]
      · simp only [List.foldl_cons]
        have hne : candidate.name ≠ definition.name := by
          intro heq
          apply hnodup.1
          rw [heq]
          exact List.mem_map.mpr ⟨definition, hrest, rfl⟩
        rw [ih _ hnodup.2 hrest]
        congr 1
        split
        · rfl
        · split
          · simp [lookupVariableValue?, hne]
          · rfl

-- Defaulting preserves variable-coercion success when names are unique and no non-null
-- variable has a `null` default; operation validation supplies both facts.
theorem coerceVariableValues_applyVariableDefaults_isSome
    {operation : Operation} {variableValues : VariableValues}
    (hnodup : (operation.variableDefinitions.map VariableDefinition.name).Nodup)
    (hdefaults
      : ∀ definition,
          definition ∈ operation.variableDefinitions
          -> definition.typeRef.isNonNull = true
          -> definition.defaultValue ≠ some .null)
    (hcoerce : (coerceVariableValues operation variableValues).isSome = true)
    : (coerceVariableValues operation
        (applyVariableDefaults operation variableValues)).isSome
      = true := by
  rw [coerceVariableValues_isSome_iff] at hcoerce ⊢
  intro definition hmem
  have hallowed := hcoerce definition hmem
  unfold variableValueAllowedBool at hallowed ⊢
  rw [lookupVariableValue?_applyVariableDefaults_of_mem hnodup hmem]
  cases hlookup : lookupVariableValue? variableValues definition.name with
  | some value => simpa [hlookup] using hallowed
  | none =>
      have hnull := hdefaults definition hmem
      cases hnonNull : definition.typeRef.isNonNull
      <;> cases hdefault : definition.defaultValue with
      | none => simp_all
      | some defaultValue => cases defaultValue <;> simp_all

-- Operation validation rules out a `null` default for a non-null variable.
theorem defaultValue_ne_null_of_variableDefinitionsValid {schema : Schema}
    {definitions : List VariableDefinition}
    (hvalid : Validation.variableDefinitionsValid schema definitions)
    : ∀ definition,
        definition ∈ definitions
        -> definition.typeRef.isNonNull = true
        -> definition.defaultValue ≠ some .null := by
  intro definition hmem hnonNull hdefault
  have hdefinition := (hvalid.2 definition hmem).2
  rw [hdefault] at hdefinition
  cases htype : definition.typeRef with
  | nonNull inner =>
      rw [htype] at hdefinition
      cases hdefinition with
      | nonNull _value _inner _hinput hnotNull _hinner => exact hnotNull rfl
  | named _ | list _ => simp [htype, TypeRef.isNonNull] at hnonNull

end GraphQL.Execution

namespace GraphQL

-- `operationArgumentsCoercible` in terms of the default-materialized environment.
theorem operationArgumentsCoercible_iff {schema : Schema}
    {suppliedValues : Execution.VariableValues} {operation : Operation}
    : operationArgumentsCoercible schema suppliedValues operation
      ↔ (Execution.coerceVariableValues operation suppliedValues).isSome = true
        ∧ selectionSetArgumentsCoercible schema
            (Execution.applyVariableDefaults operation suppliedValues)
            (operation.rootType schema) operation.selectionSet := by
  constructor
  · rintro ⟨coercedValues, hcoerce, harguments⟩
    obtain rfl := Execution.coerceVariableValues_eq_some hcoerce
    exact ⟨by simp [hcoerce], harguments⟩
  · rintro ⟨hcoerces, harguments⟩
    exact ⟨_, Execution.coerceVariableValues_eq_some_of_isSome hcoerces, harguments⟩

theorem operationArgumentsCoercible.coerces {schema : Schema}
    {suppliedValues : Execution.VariableValues} {operation : Operation}
    (h : operationArgumentsCoercible schema suppliedValues operation)
    : (Execution.coerceVariableValues operation suppliedValues).isSome = true :=
  (operationArgumentsCoercible_iff.mp h).1

theorem operationArgumentsCoercible.arguments {schema : Schema}
    {suppliedValues : Execution.VariableValues} {operation : Operation}
    (h : operationArgumentsCoercible schema suppliedValues operation)
    : selectionSetArgumentsCoercible schema
        (Execution.applyVariableDefaults operation suppliedValues)
        (operation.rootType schema) operation.selectionSet :=
  (operationArgumentsCoercible_iff.mp h).2

theorem operationArgumentsCoercible.intro {schema : Schema}
    {suppliedValues : Execution.VariableValues} {operation : Operation}
    (hcoerces : (Execution.coerceVariableValues operation suppliedValues).isSome = true)
    (harguments
      : selectionSetArgumentsCoercible schema
          (Execution.applyVariableDefaults operation suppliedValues)
          (operation.rootType schema) operation.selectionSet)
    : operationArgumentsCoercible schema suppliedValues operation :=
  operationArgumentsCoercible_iff.mpr ⟨hcoerces, harguments⟩

-- `coercedOperationBoolVarsComplete` in terms of the default-materialized environment.
theorem coercedOperationBoolVarsComplete_iff {operation : Operation}
    {variableValues : Execution.VariableValues}
    : coercedOperationBoolVarsComplete operation variableValues
      ↔ ((Execution.coerceVariableValues operation variableValues).isSome = true
          -> operationBoolVarsComplete operation
              (Execution.applyVariableDefaults operation variableValues)) := by
  constructor
  · intro hcomplete hcoerces
    exact hcomplete _ (Execution.coerceVariableValues_eq_some_of_isSome hcoerces)
  · intro hcomplete coercedValues hcoerce
    obtain rfl := Execution.coerceVariableValues_eq_some hcoerce
    exact hcomplete (by simp [hcoerce])

theorem coercedOperationBoolVarsComplete.complete {operation : Operation}
    {variableValues : Execution.VariableValues}
    (h : coercedOperationBoolVarsComplete operation variableValues)
    (hcoerces : (Execution.coerceVariableValues operation variableValues).isSome = true)
    : operationBoolVarsComplete operation
        (Execution.applyVariableDefaults operation variableValues) :=
  coercedOperationBoolVarsComplete_iff.mp h hcoerces

theorem coercedOperationBoolVarsComplete_of_complete {operation : Operation}
    {variableValues : Execution.VariableValues}
    (h
      : operationBoolVarsComplete operation
          (Execution.applyVariableDefaults operation variableValues))
    : coercedOperationBoolVarsComplete operation variableValues :=
  coercedOperationBoolVarsComplete_iff.mpr fun _ => h

end GraphQL
