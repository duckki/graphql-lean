import Proofs.GraphQL.Theories.TreeSummary.StaticCost
import Proofs.GraphQL.Theories.TreeSummary.ExactCases.Relation

/-! The per-runtime-type static cost estimate is never above IBM's static rule. -/

namespace GraphQL
namespace TreeSummary
namespace StaticCost
namespace IBMStatic

private theorem bound_le_refl (bound : Bound) : bound ≤ bound :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem bound_le_trans {lower middle upper : Bound}
    (hlower : lower ≤ middle) (hupper : middle ≤ upper)
    : lower ≤ upper :=
  ⟨Nat.le_trans hlower.1 hupper.1, Nat.le_trans hlower.2 hupper.2⟩

private theorem bound_zero_le (bound : Bound) : Bound.zero ≤ bound :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem bound_add_mono {leftLower leftUpper rightLower rightUpper : Bound}
    (hleft : leftLower ≤ leftUpper) (hright : rightLower ≤ rightUpper)
    : Bound.add leftLower rightLower ≤ Bound.add leftUpper rightUpper :=
  ⟨Nat.add_le_add hleft.1 hright.1, Nat.add_le_add hleft.2 hright.2⟩

private theorem bound_max_mono {leftLower leftUpper rightLower rightUpper : Bound}
    (hleft : leftLower ≤ leftUpper) (hright : rightLower ≤ rightUpper)
    : Bound.max leftLower rightLower ≤ Bound.max leftUpper rightUpper :=
  ⟨
    Nat.max_le.mpr
      ⟨
        Nat.le_trans hleft.1 (Nat.le_max_left _ _),
        Nat.le_trans hright.1 (Nat.le_max_right _ _)
      ⟩,
    Nat.max_le.mpr
      ⟨
        Nat.le_trans hleft.2 (Nat.le_max_left _ _),
        Nat.le_trans hright.2 (Nat.le_max_right _ _)
      ⟩
  ⟩

private theorem bound_foldl_max_ge_init {α : Type} (project : α -> Bound)
    (values : List α) (initial : Bound)
    : initial
      ≤ values.foldl (fun maximum value => Bound.max maximum (project value))
          initial := by
  induction values generalizing initial with
  | nil => exact bound_le_refl _
  | cons first rest ih =>
      exact bound_le_trans ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩ (ih _)

private theorem bound_foldl_max_ge_of_mem {α : Type} (project : α -> Bound)
    (values : List α) (initial : Bound) {value : α} (hvalue : value ∈ values)
    : project value
      ≤ values.foldl (fun maximum value => Bound.max maximum (project value))
          initial := by
  induction values generalizing initial with
  | nil => simp at hvalue
  | cons first rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hvalue with heq | hrest
      · subst heq
        exact bound_le_trans ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
          (bound_foldl_max_ge_init project rest _)
      · exact ih _ hrest

/-- At one parent type, the per-runtime-type transfer is at most IBM's transfer whenever
the per-runtime-type child summary is, at every runtime type, at most IBM's child
summary. -/
theorem fieldUseCostAtParentTypeWithVariables_le (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (parentType : Name)
    (childSummary : StaticCost.Summary) (ibmChildSummary : Summary)
    (hchild
      : ∀ sizedFields runtimeType,
          childSummary sizedFields runtimeType ≤ ibmChildSummary sizedFields)
    (inheritedSizedFields : List SizedField) (fieldName : Name)
    (arguments : List Argument)
    : StaticCost.Internal.fieldUseCostAtParentTypeWithVariables schema model
        variableValues parentType childSummary inheritedSizedFields fieldName arguments
      ≤ Internal.fieldUseCostAtParentTypeWithVariables schema model variableValues
          parentType ibmChildSummary inheritedSizedFields fieldName arguments := by
  unfold StaticCost.Internal.fieldUseCostAtParentTypeWithVariables
    Internal.fieldUseCostAtParentTypeWithVariables
  cases hlookup : schema.lookupField parentType fieldName with
  | none => exact bound_le_refl _
  | some definition =>
      simp only [StaticCost.Internal.fieldUseCostAtParentType,
        Internal.fieldUseCostAtParentType, hlookup]
      let coordinate := fieldCoordinate parentType fieldName
      let coercedArguments :=
        StaticCost.Internal.argumentCoercionResultArguments
          (Execution.coerceArgumentValues schema variableValues definition.arguments
            arguments)
      let expectedSize :=
        StaticCost.Internal.expectedListSize? model coordinate coercedArguments
      let childContext := StaticCost.Internal.childSizedFields model coordinate expectedSize
      have hreturned :=
        returnedValueBound_le_of_child_le schema model definition.outputType
          (childSummary childContext) (ibmChildSummary childContext)
          (fun runtimeType _hruntimeType => hchild childContext runtimeType)
      constructor
      · exact Int.toNat_le_toNat
          (Int.mul_le_mul_of_nonneg_left hreturned.1 (Int.natCast_nonneg _))
      · exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hreturned.2) _

/-- A field group's per-runtime-type contribution is at most its IBM contribution, the
maximum over the group's possible parent types. -/
theorem groupCost_le (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (childSummary : StaticCost.Summary) (ibmChildSummary : Summary)
    (hchild
      : ∀ sizedFields runtimeType,
          childSummary sizedFields runtimeType ≤ ibmChildSummary sizedFields)
    (inheritedSizedFields : List SizedField) (parentType : Name)
    : StaticCost.Internal.groupCost schema model variableValues group childSummary
        inheritedSizedFields parentType
      ≤ Internal.groupCost schema model variableValues group ibmChildSummary
          inheritedSizedFields := by
  unfold StaticCost.Internal.groupCost
  by_cases hparent : parentType ∈ group.condition.possibleTypes
  · simp only [List.contains_iff_mem.mpr hparent, ↓reduceIte]
    exact bound_le_trans
      (fieldUseCostAtParentTypeWithVariables_le schema model variableValues parentType
        childSummary ibmChildSummary hchild inheritedSizedFields
        group.representativeField.fieldName group.representativeField.arguments)
      (bound_foldl_max_ge_of_mem
        (fun parentType =>
          Internal.fieldUseCostAtParentTypeWithVariables schema model variableValues
            parentType ibmChildSummary inheritedSizedFields
            group.representativeField.fieldName group.representativeField.arguments)
        _ _ hparent)
  · have hcontains : group.condition.possibleTypes.contains parentType = false := by
      simpa using hparent
    simp only [hcontains, Bool.false_eq_true, ↓reduceIte]
    exact bound_zero_le _

/-- The per-runtime-type summary is at most IBM's summary at every runtime type. The
relation is preserved by every algebra operation, so it lifts through the shared
exact-case forest. -/
def relation (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : Algebra.Relation (StaticCost.algebra schema model variableValues)
        (algebra schema model variableValues) where
  related lower upper :=
    ∀ (sizedFields : List SizedField) (runtimeType : Name),
      (lower : StaticCost.Summary) sizedFields runtimeType ≤ (upper : Summary) sizedFields
  empty_related := fun _sizedFields _runtimeType => bound_le_refl _
  combine_related := by
    intro leftValue leftEstimate rightValue rightEstimate hleft hright sizedFields
      runtimeType
    exact bound_add_mono (hleft sizedFields runtimeType) (hright sizedFields runtimeType)
  field_related := by
    intro group leftChildren rightChildren hchildren sizedFields runtimeType
    exact groupCost_le schema model variableValues group leftChildren rightChildren
      hchildren sizedFields runtimeType
  join_related := by
    intro leftValue leftEstimate rightValue rightEstimate hleft hright sizedFields
      runtimeType
    exact bound_max_mono (hleft sizedFields runtimeType) (hright sizedFields runtimeType)

end IBMStatic

namespace ExactCases

/-- Witness for `EstimateWithinIBMStatic`. Both estimates summarize the same exact-case
forest, and `IBMStatic.relation` lifts through it; the root adds the same query-type
weight to both and clamps both at zero. -/
theorem estimateWithinIBMStatic (schema : Schema) (model : CostModel)
    : EstimateWithinIBMStatic schema model := by
  intro variableValues operation
  have hrelated :=
    TreeSummary.ExactCases.CaseForest.summarizeConditionTree_related
      (StaticCost.algebra schema model
        (Execution.coerceVariableValues operation variableValues))
      (IBMStatic.algebra schema model
        (Execution.coerceVariableValues operation variableValues))
      (IBMStatic.relation schema model
        (Execution.coerceVariableValues operation variableValues))
      schema []
      (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
        (operation.rootType schema) []
        (Execution.coerceVariableValues operation variableValues) operation.selectionSet)
      (Execution.coerceVariableValues operation variableValues)
      (Execution.coerceVariableValues operation variableValues)
  have hselection := hrelated [] schema.queryType
  unfold estimateOperationWithVariables IBMStatic.ExactCases.estimateOperationWithVariables
  simp only [TreeSummary.ExactCases.summarizeOperationWithVariables,
    TreeSummary.ExactCases.CaseForest.summarizeSelectionSet]
  refine ⟨?_, hselection.2⟩
  have htype := hselection.1
  simp only [Int.ofNat_eq_natCast]
  omega

end ExactCases

end StaticCost
end TreeSummary
end GraphQL
