import Proofs.GraphQL.Theories.TreeSummary.StaticCost
import Proofs.GraphQL.Theories.TreeSummary.ExactCases.CaseForestRuntimeCases
import Proofs.GraphQL.Theories.TreeSummary.PossibleTypeRegions
import Proofs.GraphQL.Theories.ConditionTree.Reduce.RuntimeBundles
import Proofs.GraphQL.Theories.TreeSummary.ExactCases.CaseForestSoundness
import Proofs.GraphQL.Theories.TreeSummary.ExecutionValidity
import Proofs.GraphQL.Theories.QueryInclusion.RegionSearch
import Proofs.GraphQL.Theories.QueryInclusion.Algebra
import Proofs.GraphQL.Validation.Variables

/-! Monotonicity of the exact-case static cost estimate under query inclusion. -/

namespace GraphQL
namespace TreeSummary
namespace StaticCost
namespace Monotonicity

open Internal
open GraphQL.ConditionTree
open GraphQL.ConditionTree.Termination
open _root_.GraphQL.TreeSummary.Measure
open _root_.GraphQL.TreeSummary.ExactCases.Measure
open GraphQL.TreeSummary.ExactCases

-----------------------------------------------------------------------------------------
-- Sums matched by response name
-----------------------------------------------------------------------------------------

private theorem sum_map_filter_split {α : Type} (xs : List α) (p : α -> Bool)
    (f : α -> Nat)
    : (xs.map f).sum
      = ((xs.filter p).map f).sum + ((xs.filter fun x => !p x).map f).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      cases hx : p x <;> simp [hx, ih] <;> omega

private theorem length_le_one_of_keys_eq {α : Type} (xs : List α) (key : α -> Name)
    (name : Name) (hkeys : ∀ x, x ∈ xs -> key x = name) (hnodup : (xs.map key).Nodup)
    : xs = [] ∨ ∃ x, xs = [x] := by
  match xs, hkeys, hnodup with
  | [], _, _ => exact Or.inl rfl
  | [x], _, _ => exact Or.inr ⟨x, rfl⟩
  | first :: second :: rest, hkeys, hnodup =>
      exfalso
      have hfirst := hkeys first (by simp)
      have hsecond := hkeys second (by simp)
      simp only [List.map_cons, List.nodup_cons, List.mem_cons] at hnodup
      exact hnodup.1 (Or.inl (by rw [hfirst, hsecond]))

/-- Distinct response names on both sides let each left item be charged against its own
right item, so a pointwise match bounds the left sum by the right sum. -/
theorem sum_le_of_keyMatch {α β : Type} (xs : List α) (ys : List β)
    (kx : α -> Name) (ky : β -> Name) (fx : α -> Nat) (fy : β -> Nat)
    (hxs : (xs.map kx).Nodup) (hys : (ys.map ky).Nodup)
    (hmatch : ∀ x, x ∈ xs -> ∃ y, y ∈ ys ∧ ky y = kx x ∧ fx x ≤ fy y)
    : (xs.map fx).sum ≤ (ys.map fy).sum := by
  induction ys generalizing xs with
  | nil =>
      cases xs with
      | nil => exact Nat.le_refl _
      | cons x rest =>
          rcases hmatch x (by simp) with ⟨y, hy, _⟩
          simp at hy
  | cons y rest ih =>
      have hysTail : (rest.map ky).Nodup := (List.nodup_cons.mp hys).2
      have hyFresh : ky y ∉ rest.map ky := (List.nodup_cons.mp hys).1
      rw [sum_map_filter_split xs (fun x => kx x == ky y) fx]
      have hsame :
          ((xs.filter fun x => kx x == ky y).map fx).sum ≤ fy y := by
        have hkeys : ∀ x, x ∈ xs.filter (fun x => kx x == ky y) -> kx x = ky y := by
          intro x hx
          exact beq_iff_eq.mp (List.mem_filter.mp hx).2
        have hnodup : ((xs.filter fun x => kx x == ky y).map kx).Nodup :=
          List.Nodup.sublist ((List.filter_sublist).map kx) hxs
        rcases length_le_one_of_keys_eq _ kx (ky y) hkeys hnodup with hnil | ⟨x, hsingle⟩
        · rw [hnil]
          exact Nat.zero_le _
        · rw [hsingle]
          have hxmem : x ∈ xs.filter (fun x => kx x == ky y) := by
            rw [hsingle]
            simp
          have hxkey := hkeys x hxmem
          rcases hmatch x (List.mem_filter.mp hxmem).1 with ⟨y', hy', hkey', hle⟩
          simp only [List.mem_cons] at hy'
          rcases hy' with rfl | hy'
          · simpa using hle
          · exact absurd (List.mem_map.mpr ⟨y', hy', by rw [hkey', hxkey]⟩) hyFresh
      have hother :
          ((xs.filter fun x => !(kx x == ky y)).map fx).sum ≤ (rest.map fy).sum := by
        apply ih _ (List.Nodup.sublist ((List.filter_sublist).map kx) hxs) hysTail
        intro x hx
        have hxmem := (List.mem_filter.mp hx).1
        have hxkey : kx x ≠ ky y := by
          intro heq
          have := (List.mem_filter.mp hx).2
          simp [heq] at this
        rcases hmatch x hxmem with ⟨y', hy', hkey', hle⟩
        simp only [List.mem_cons] at hy'
        rcases hy' with rfl | hy'
        · exact absurd hkey'.symm hxkey
        · exact ⟨y', hy', hkey', hle⟩
      simp only [List.map_cons, List.sum_cons]
      omega

-----------------------------------------------------------------------------------------
-- Pointwise combination and joins of static-cost summaries
-----------------------------------------------------------------------------------------

theorem bound_le_refl (bound : Bound) : bound ≤ bound :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem bound_le_trans {lower middle upper : Bound}
    (hlower : lower ≤ middle) (hupper : middle ≤ upper)
    : lower ≤ upper :=
  ⟨Nat.le_trans hlower.1 hupper.1, Nat.le_trans hlower.2 hupper.2⟩

theorem bound_zero_le (bound : Bound) : Bound.zero ≤ bound :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩

/-- Combining static-cost summaries adds both components at every sizing context and
runtime type. -/
theorem combineMap_apply (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) {α : Type} (items : List α)
    (summary : α -> (algebra schema model variableValues).Summary)
    (sizedFields : List SizedField) (runtimeType : Name)
    : (combineMap (algebra schema model variableValues) items
        fun item _hitem => summary item)
        sizedFields runtimeType
      = {
        typeCost :=
          (items.map fun item => (summary item sizedFields runtimeType).typeCost).sum
        fieldCost :=
          (items.map fun item => (summary item sizedFields runtimeType).fieldCost).sum
      } := by
  induction items with
  | nil =>
      rw [combineMap.eq_def]
      rfl
  | cons item rest ih =>
      rw [combineMap.eq_def]
      change Bound.add (summary item sizedFields runtimeType)
          ((combineMap (algebra schema model variableValues) rest
            fun item _hitem => summary item) sizedFields runtimeType)
        = _
      rw [ih]
      rfl

theorem joinMap_apply_le (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) {α : Type} (items : List α)
    (summary : α -> (algebra schema model variableValues).Summary)
    (sizedFields : List SizedField) (runtimeType : Name)
    (upper : Bound)
    (hitems : ∀ item, item ∈ items -> summary item sizedFields runtimeType ≤ upper)
    : (joinMap (algebra schema model variableValues) items
        fun item _hitem => summary item)
        sizedFields runtimeType
      ≤ upper := by
  match items, hitems with
  | [], _ =>
      rw [joinMap.eq_def]
      exact bound_zero_le upper
  | [item], hitems =>
      rw [joinMap.eq_def]
      exact hitems item (by simp)
  | item :: next :: rest, hitems =>
      rw [joinMap.eq_def]
      have hrest := joinMap_apply_le schema model variableValues (next :: rest) summary
        sizedFields runtimeType upper
        (fun candidate hcandidate => hitems candidate (by simp_all))
      have hitem := hitems item (by simp)
      exact ⟨Nat.max_le.mpr ⟨hitem.1, hrest.1⟩, Nat.max_le.mpr ⟨hitem.2, hrest.2⟩⟩

theorem le_joinMap_apply (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) {α : Type} (items : List α)
    (summary : α -> (algebra schema model variableValues).Summary)
    (sizedFields : List SizedField) (runtimeType : Name)
    {selected : α} (hselected : selected ∈ items)
    : summary selected sizedFields runtimeType
      ≤ (joinMap (algebra schema model variableValues) items
          fun item _hitem => summary item)
          sizedFields runtimeType := by
  match items, hselected with
  | [item], hselected =>
      simp only [List.mem_singleton] at hselected
      subst hselected
      rw [joinMap.eq_def]
      exact bound_le_refl _
  | item :: next :: rest, hselected =>
      rw [joinMap.eq_def]
      simp only [List.mem_cons] at hselected
      rcases hselected with rfl | hselected
      · exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
      · have hrest := le_joinMap_apply schema model variableValues (next :: rest) summary
          sizedFields runtimeType (by simpa only [List.mem_cons] using hselected)
        exact ⟨Nat.le_trans hrest.1 (Nat.le_max_right _ _),
          Nat.le_trans hrest.2 (Nat.le_max_right _ _)⟩

-----------------------------------------------------------------------------------------
-- A forest summary at one runtime type is its runtime case
-----------------------------------------------------------------------------------------

private theorem sum_map_eq_zero {α : Type} (items : List α) (f : α -> Nat)
    (hzero : ∀ item, item ∈ items -> f item = 0)
    : (items.map f).sum = 0 := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [hzero item (by simp),
        ih (fun candidate hcandidate => hzero candidate (by simp_all))]

theorem CaseForest.fieldGroups_condition_possibleTypes (forest : CaseForest)
    (inheritedBooleanCondition : List BooleanLiteral) (possibleTypes : PossibleTypeRegion)
    (group : CollectedFieldGroup)
    (hgroup : group ∈ forest.fieldGroups inheritedBooleanCondition possibleTypes)
    : group.condition.possibleTypes = possibleTypes := by
  unfold CaseForest.fieldGroups TreeSummary.fieldGroupsWithContext at hgroup
  rcases List.mem_map.mp hgroup with ⟨_source, _hsource, rfl⟩
  rfl

/-- A static-cost forest summary charges nothing at a runtime type outside its scope:
every region it joins lies inside the scope, and every field group it finally charges
carries its region as its condition. -/
theorem CaseForest.summarize_le_zero_of_not_mem (schema : Schema) (model : CostModel)
    (algebraValues : Execution.VariableValues)
    (inheritedBooleanCondition : List BooleanLiteral) (forest : CaseForest)
    (possibleTypes : PossibleTypeRegion)
    (variableValues fixedVariableValues : Execution.VariableValues)
    (sizedFields : List SizedField) (runtimeType : Name)
    (hruntime : runtimeType ∉ possibleTypes)
    : (CaseForest.summarize (algebra schema model algebraValues) schema
        inheritedBooleanCondition forest possibleTypes variableValues fixedVariableValues)
        sizedFields runtimeType
      ≤ Bound.zero := by
  rw [CaseForest.summarize]
  split <;> rename_i hbranches
  · split
    · exact CaseForest.summarize_le_zero_of_not_mem schema model algebraValues
        (CaseForest.extendBooleanCondition inheritedBooleanCondition
          forest.booleanVariables variableValues)
        (forest.resolveBranches possibleTypes variableValues) possibleTypes
        variableValues fixedVariableValues sizedFields runtimeType hruntime
    · unfold CaseForest.summarizeTypeRegions
      apply joinMap_apply_le
      intro region hregion
      have hsubset :=
        ((possibleTypeRegions_exact possibleTypes forest.typeBranchPossibleTypes).1
          region hregion).2
      exact CaseForest.summarize_le_zero_of_not_mem schema model algebraValues
        (CaseForest.extendBooleanCondition inheritedBooleanCondition
          forest.booleanVariables variableValues)
        (forest.resolveBranches region variableValues) region
        variableValues fixedVariableValues sizedFields runtimeType
        (fun hmem => hruntime (hsubset runtimeType hmem))
  · unfold CaseForest.summarizeFieldGroups
    rw [combineMap_apply]
    have hzero : ∀ group, group ∈ forest.fieldGroups inheritedBooleanCondition possibleTypes
        -> (algebra schema model algebraValues).field group
            (CaseForest.summarizeChildTypes (algebra schema model algebraValues) schema
              group (childParentTypes schema group) variableValues fixedVariableValues)
            sizedFields runtimeType
          = Bound.zero := by
      intro group hgroup
      have hcondition :=
        CaseForest.fieldGroups_condition_possibleTypes forest inheritedBooleanCondition
          possibleTypes group hgroup
      change groupCost schema model algebraValues group _ sizedFields runtimeType = _
      simp [groupCost, hcondition, hruntime]
    constructor
    · dsimp only
      rw [sum_map_eq_zero _ _ (fun group hgroup => by rw [hzero group hgroup]; rfl)]
      exact Nat.zero_le _
    · dsimp only
      rw [sum_map_eq_zero _ _ (fun group hgroup => by rw [hzero group hgroup]; rfl)]
      exact Nat.zero_le _
termination_by
  (caseForestResponseDepth forest, caseForestUnresolvedCount forest, 3, 0)
decreasing_by
  all_goals
    apply quadruple_lt_of_depth_le_of_control_lt
    · exact resolveBranches_responseDepth_le _ variableValues forest
    · apply resolveBranches_unresolvedCount_lt
      assumption

/-- At a runtime type in scope, the joined forest summary is no larger than the runtime
case that selects the region containing that type: every other region charges nothing
there. -/
theorem CaseForest.summarize_le_runtime (schema : Schema) (model : CostModel)
    (algebraValues : Execution.VariableValues) (parentType : Name)
    (inheritedBooleanCondition : List BooleanLiteral) (forest : CaseForest)
    (possibleTypes : PossibleTypeRegion)
    (variableValues fixedVariableValues : Execution.VariableValues)
    (sizedFields : List SizedField) (runtimeType : Name)
    (hruntime : runtimeType ∈ possibleTypes)
    : (CaseForest.summarize (algebra schema model algebraValues) schema
        inheritedBooleanCondition forest possibleTypes variableValues fixedVariableValues)
        sizedFields runtimeType
      ≤ (CaseForestRuntimeCase.summarize (algebra schema model algebraValues) schema
          parentType inheritedBooleanCondition forest possibleTypes runtimeType
          variableValues fixedVariableValues)
          sizedFields runtimeType := by
  rw [CaseForestRuntimeCase.summarize.eq_1, CaseForest.summarize]
  split <;> rename_i hbranches
  · split <;> rename_i htypes
    · have hempty : forest.typeBranchPossibleTypes = [] := List.isEmpty_iff.mp htypes
      rw [CaseForestRuntimeCase.chooseTypeRegion_eq_scope_of_no_typeBranches forest
        possibleTypes runtimeType hempty]
      exact CaseForest.summarize_le_runtime schema model algebraValues parentType
        (CaseForest.extendBooleanCondition inheritedBooleanCondition
          forest.booleanVariables variableValues)
        (forest.resolveBranches possibleTypes variableValues) possibleTypes
        variableValues fixedVariableValues sizedFields runtimeType hruntime
    · unfold CaseForest.summarizeTypeRegions
      apply joinMap_apply_le
      intro region hregion
      by_cases hregionRuntime : runtimeType ∈ region
      · rw [CaseForestRuntimeCase.chooseTypeRegion_eq_of_mem forest possibleTypes
          runtimeType hruntime region hregion hregionRuntime]
        exact CaseForest.summarize_le_runtime schema model algebraValues parentType
          (CaseForest.extendBooleanCondition inheritedBooleanCondition
            forest.booleanVariables variableValues)
          (forest.resolveBranches region variableValues) region
          variableValues fixedVariableValues sizedFields runtimeType hregionRuntime
      · exact bound_le_trans
          (CaseForest.summarize_le_zero_of_not_mem schema model algebraValues
            (CaseForest.extendBooleanCondition inheritedBooleanCondition
              forest.booleanVariables variableValues)
            (forest.resolveBranches region variableValues) region
            variableValues fixedVariableValues sizedFields runtimeType hregionRuntime)
          (bound_zero_le _)
  · exact bound_le_refl _
termination_by
  (caseForestResponseDepth forest, caseForestUnresolvedCount forest, 3, 0)
decreasing_by
  all_goals
    apply quadruple_lt_of_depth_le_of_control_lt
    · exact resolveBranches_responseDepth_le _ variableValues forest
    · apply resolveBranches_unresolvedCount_lt
      assumption

/-- Field-group sums compare when every left group is matched, by response name, by a
right group charging at least as much at the same sizing context and runtime type. -/
theorem summarizeFieldGroups_le_of_keyMatch (schema : Schema) (model : CostModel)
    (leftValues rightValues : Execution.VariableValues)
    (leftGroups rightGroups : List CollectedFieldGroup)
    (leftFixed rightFixed : Execution.VariableValues)
    (sizedFields : List SizedField) (runtimeType : Name)
    (hleft : (leftGroups.map CollectedFieldGroup.responseName).Nodup)
    (hright : (rightGroups.map CollectedFieldGroup.responseName).Nodup)
    (hmatch
      : ∀ group,
          group ∈ leftGroups
          -> ∃ other,
              other ∈ rightGroups
              ∧ other.responseName = group.responseName
              ∧ (algebra schema model leftValues).field group
                  (CaseForest.summarizeChildTypes (algebra schema model leftValues) schema
                    group (childParentTypes schema group) leftValues leftFixed)
                  sizedFields runtimeType
                ≤ (algebra schema model rightValues).field other
                    (CaseForest.summarizeChildTypes (algebra schema model rightValues)
                      schema other (childParentTypes schema other) rightValues rightFixed)
                    sizedFields runtimeType)
    : (CaseForest.summarizeFieldGroups (algebra schema model leftValues) schema leftGroups
        leftValues leftFixed)
        sizedFields runtimeType
      ≤ (CaseForest.summarizeFieldGroups (algebra schema model rightValues) schema
          rightGroups rightValues rightFixed)
          sizedFields runtimeType := by
  unfold CaseForest.summarizeFieldGroups
  rw [combineMap_apply, combineMap_apply]
  constructor
  · exact sum_le_of_keyMatch leftGroups rightGroups CollectedFieldGroup.responseName
      CollectedFieldGroup.responseName _ _ hleft hright
      (fun group hgroup => by
        rcases hmatch group hgroup with ⟨other, hother, hname, hle⟩
        exact ⟨other, hother, hname, hle.1⟩)
  · exact sum_le_of_keyMatch leftGroups rightGroups CollectedFieldGroup.responseName
      CollectedFieldGroup.responseName _ _ hleft hright
      (fun group hgroup => by
        rcases hmatch group hgroup with ⟨other, hother, hname, hle⟩
        exact ⟨other, hother, hname, hle.2⟩)

/-- A runtime group's merged child selection set is strictly shallower than the selection
set whose tree produced the group. -/
theorem runtimeFieldGroup_mergedSelectionSet_depth_lt (schema : Schema)
    (parentType : Name) (inheritedBooleanCondition : List BooleanLiteral)
    (variableValues : Execution.VariableValues) (selectionSet : List Selection)
    (caseParentType : Name) (caseInheritedBooleanCondition : List BooleanLiteral)
    (runtimeType : Name) (caseValues : Execution.VariableValues)
    (group : CollectedFieldGroup)
    (hgroup
      : let tree :=
          ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema parentType
            inheritedBooleanCondition variableValues selectionSet
        group
        ∈ CaseForestRuntimeCase.fieldGroups caseParentType caseInheritedBooleanCondition
            (.ofConditionTree tree) tree.condition.possibleTypes runtimeType caseValues)
    : Termination.selectionSetResponseDepth group.mergedSelectionSet
      < Termination.selectionSetResponseDepth selectionSet := by
  dsimp only at hgroup
  have hmember := collectedFieldGroupResponseDepth_le_of_mem group _ hgroup
  have hgroups := CaseForestRuntimeCase.fieldGroups_responseDepth_le caseParentType
    caseInheritedBooleanCondition
    (.ofConditionTree
      (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema parentType
        inheritedBooleanCondition variableValues selectionSet))
    (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema parentType
      inheritedBooleanCondition variableValues selectionSet).condition.possibleTypes
    runtimeType caseValues
  have htree :=
    conditionTreeResponseDepth_ofSelectionSetInScopeWithKnownFalsePruning schema
      parentType inheritedBooleanCondition variableValues selectionSet
  have hforest :
      caseForestResponseDepth
          (.ofConditionTree
            (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema parentType
              inheritedBooleanCondition variableValues selectionSet))
        = conditionTreeResponseDepth
            (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema parentType
              inheritedBooleanCondition variableValues selectionSet) := by
    simp [caseForestResponseDepth, CaseForest.ofConditionTree, activeTreesResponseDepth]
  unfold collectedFieldGroupResponseDepth at hmember
  omega

theorem childTreeWithKnownFalsePruning_possibleTypes (group : CollectedFieldGroup)
    (schema : Schema) (childParentType : Name) (variableValues : Execution.VariableValues)
    : (group.childTreeWithKnownFalsePruning schema childParentType
        variableValues).condition.possibleTypes
      = schema.getPossibleTypes childParentType := by
  unfold CollectedFieldGroup.childTreeWithKnownFalsePruning
    ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning
  rw [ConditionTree.ofSelectionSetInScope_condition]
  rfl

/-- One runtime case of a group's child tree for parent type `childParentType`. -/
abbrev childRuntimeCase (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (childParentType runtimeType : Name)
    : Summary :=
  let childTree :=
    group.childTreeWithKnownFalsePruning schema childParentType variableValues
  CaseForestRuntimeCase.summarize (algebra schema model variableValues) schema
    childParentType group.childInheritedBooleanCondition (.ofConditionTree childTree)
    childTree.condition.possibleTypes runtimeType variableValues variableValues

/-- Child summaries compare at every possible type of the output that the right group
reads, once each left child tree's runtime case at such a type is dominated by the right
group's child tree for that output. -/
theorem summarizeChildTypes_le (schema : Schema) (model : CostModel)
    (leftValues rightValues : Execution.VariableValues)
    (group other : CollectedFieldGroup) (outputTypeName : Name)
    (houtput : outputTypeName ∈ childParentTypes schema other)
    (hstep
      : ∀ childParentType,
          childParentType ∈ childParentTypes schema group
          -> ∀ runtimeType,
              runtimeType ∈ schema.getPossibleTypes childParentType
              -> runtimeType ∈ schema.getPossibleTypes outputTypeName
              -> ∀ sizedFields,
                  childRuntimeCase schema model leftValues group childParentType
                    runtimeType sizedFields runtimeType
                  ≤ childRuntimeCase schema model rightValues other outputTypeName
                      runtimeType sizedFields runtimeType)
    (sizedFields : List SizedField) (runtimeType : Name)
    (hruntime : runtimeType ∈ schema.getPossibleTypes outputTypeName)
    : (CaseForest.summarizeChildTypes (algebra schema model leftValues) schema group
        (childParentTypes schema group) leftValues leftValues)
        sizedFields runtimeType
      ≤ (CaseForest.summarizeChildTypes (algebra schema model rightValues) schema other
          (childParentTypes schema other) rightValues rightValues)
          sizedFields runtimeType := by
  rw [CaseForest.summarizeChildTypes.eq_1, CaseForest.summarizeChildTypes.eq_1]
  apply joinMap_apply_le
  intro childParentType hchildParentType
  dsimp only
  by_cases hscope : runtimeType ∈ schema.getPossibleTypes childParentType
  · have hleftScope :
        runtimeType
          ∈ (group.childTreeWithKnownFalsePruning schema childParentType
              leftValues).condition.possibleTypes := by
      rw [childTreeWithKnownFalsePruning_possibleTypes]
      exact hscope
    have hrightScope :
        runtimeType
          ∈ (other.childTreeWithKnownFalsePruning schema outputTypeName
              rightValues).condition.possibleTypes := by
      rw [childTreeWithKnownFalsePruning_possibleTypes]
      exact hruntime
    have hleft := CaseForest.summarize_le_runtime schema model leftValues childParentType
      group.childInheritedBooleanCondition
      (.ofConditionTree
        (group.childTreeWithKnownFalsePruning schema childParentType leftValues))
      _ leftValues leftValues sizedFields runtimeType hleftScope
    have hright := CaseForestRuntimeCase.summarize_le
      (algebra schema model rightValues) (algebraLawful schema model rightValues) schema
      outputTypeName other.childInheritedBooleanCondition
      (.ofConditionTree (other.childTreeWithKnownFalsePruning schema outputTypeName
        rightValues))
      _ runtimeType rightValues rightValues hrightScope sizedFields runtimeType
    have hjoin := le_joinMap_apply schema model rightValues (childParentTypes schema other)
      (fun childParentType =>
        let childTree :=
          other.childTreeWithKnownFalsePruning schema childParentType rightValues
        CaseForest.summarize (algebra schema model rightValues) schema
          other.childInheritedBooleanCondition (.ofConditionTree childTree)
          childTree.condition.possibleTypes rightValues rightValues)
      sizedFields runtimeType houtput
    exact bound_le_trans hleft
      (bound_le_trans
        (hstep childParentType hchildParentType runtimeType hscope hruntime sizedFields)
        (bound_le_trans hright hjoin))
  · have hleftScope :
        runtimeType
          ∉ (group.childTreeWithKnownFalsePruning schema childParentType
              leftValues).condition.possibleTypes := by
      rw [childTreeWithKnownFalsePruning_possibleTypes]
      exact hscope
    exact bound_le_trans
      (CaseForest.summarize_le_zero_of_not_mem schema model leftValues
        group.childInheritedBooleanCondition
        (.ofConditionTree
          (group.childTreeWithKnownFalsePruning schema childParentType leftValues))
        _ leftValues leftValues sizedFields runtimeType hleftScope)
      (bound_zero_le _)

-----------------------------------------------------------------------------------------
-- Variables used by collected fields
-----------------------------------------------------------------------------------------

section CollectedVariables

open Execution
open GraphQL.Algorithms.ExecutionUngroupedUncached.Eager

private theorem selectionSetVariables_append (left right : List Selection)
    : Validation.selectionSetVariables (left ++ right)
      = Validation.selectionSetVariables left
        ++ Validation.selectionSetVariables right := by
  induction left with
  | nil => rfl
  | cons selection rest ih =>
      simp [Validation.selectionSetVariables, ih, List.append_assoc]

theorem mem_selectionSetVariables_mergedFieldSelectionSet
    (fields : List ExecutableField) (name : Name)
    (hname : name ∈ Validation.selectionSetVariables (mergedFieldSelectionSet fields))
    : ∃ field,
        field ∈ fields ∧ name ∈ Validation.selectionSetVariables field.selectionSet := by
  rw [FieldGroups.mergedFieldSelectionSet_eq_flatMap] at hname
  induction fields with
  | nil => simp [Validation.selectionSetVariables] at hname
  | cons field rest ih =>
      rw [List.flatMap_cons, selectionSetVariables_append, List.mem_append] at hname
      rcases hname with hname | hname
      · exact ⟨field, by simp, hname⟩
      · rcases ih hname with ⟨candidate, hcandidate, hvariable⟩
        exact ⟨candidate, by simp [hcandidate], hvariable⟩

/-- Every variable used below a collected response-name group occurs in the selection set
the group was collected from. -/
theorem collectFields_group_variablesWithin {ObjectRef : Type}
    (schema : Schema) (variableValues : VariableValues)
    (parentType : Name) (source : ResolverValue ObjectRef)
    (selectionSet : List Selection) {responseName : Name}
    {fields : List ExecutableField}
    (hgroup
      : (responseName, fields)
        ∈ collectFields schema variableValues parentType source selectionSet)
    : (∀ field,
        field ∈ fields
        -> ∀ name,
            name ∈ Validation.argumentsVariables field.arguments
              ∨ name ∈ Validation.selectionSetVariables field.selectionSet
            -> name ∈ Validation.selectionSetVariables selectionSet)
      ∧ ∀ name,
          name ∈ Validation.selectionSetVariables (mergedFieldSelectionSet fields)
          -> name ∈ Validation.selectionSetVariables selectionSet := by
  have hwithin : ∀ field, field ∈ fields
      -> ∀ name,
          name ∈ Validation.argumentsVariables field.arguments
            ∨ name ∈ Validation.selectionSetVariables field.selectionSet
          -> name ∈ Validation.selectionSetVariables selectionSet :=
    fun field hfield =>
      QueryInclusion.collectFields_executableFieldVariables schema variableValues
        parentType source selectionSet field
        (collectedExecutableFields_mem_of_group_mem hgroup hfield)
  refine ⟨hwithin, ?_⟩
  intro name hname
  rcases mem_selectionSetVariables_mergedFieldSelectionSet fields name hname with
    ⟨field, hfield, hvariable⟩
  exact hwithin field hfield name (Or.inr hvariable)

end CollectedVariables

-----------------------------------------------------------------------------------------
-- Comparing runtime cases along selected paths
-----------------------------------------------------------------------------------------

section RuntimeCaseComparison

open Execution
open GraphQL.Algorithms.ExecutionUngroupedUncached.Eager
open GraphQL.TreeSummary.ExactCases.WithVariablesProof

/-- The static-cost runtime case of a selection set at one runtime type, after pruning
known-false selections under the same variable values. -/
abbrev runtimeCase (schema : Schema) (model : CostModel)
    (variableValues : VariableValues) (parentType : Name)
    (inheritedBooleanCondition : List BooleanLiteral) (selectionSet : List Selection)
    (runtimeType : Name)
    : Summary :=
  let tree :=
    ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema parentType
      inheritedBooleanCondition variableValues selectionSet
  CaseForestRuntimeCase.summarize (algebra schema model variableValues) schema parentType
    inheritedBooleanCondition (.ofConditionTree tree) tree.condition.possibleTypes
    runtimeType variableValues variableValues

theorem ofSelectionSetInScopeWithKnownFalsePruning_possibleTypes (schema : Schema)
    (parentType : Name) (inheritedBooleanCondition : List BooleanLiteral)
    (variableValues : VariableValues) (selectionSet : List Selection)
    : (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema parentType
        inheritedBooleanCondition variableValues selectionSet).condition.possibleTypes
      = schema.getPossibleTypes parentType := by
  unfold ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning
  rw [ConditionTree.ofSelectionSetInScope_condition]
  rfl

/-- Validation facts about one side's executed selection set at a concrete object type. -/
structure SideReady (schema : Schema) (runtimeType : Name) (selectionSet : List Selection)
    : Prop where
  object : schema.objectType runtimeType
  ready : NormalForm.selectionSetSemanticsReady schema runtimeType selectionSet
  source : NormalForm.runtimeMergeSource schema runtimeType selectionSet
  argumentsNodup : selectionSetArgumentsNodup selectionSet

/-- Every path the left selection set selects at a concrete object type, the right one
selects too, each under its own variable values. -/
def SelectsPathsWithin (schema : Schema) (runtimeType : Name)
    (leftValues : VariableValues) (leftSelectionSet : List Selection)
    (rightValues : VariableValues) (rightSelectionSet : List Selection)
    : Prop :=
  ∀ (step : ResponsePath.PathStep) (rest : List ResponsePath.PathStep),
    step.parentObject = runtimeType
    -> ResponsePath.collectedFieldsSelectPath schema leftValues
        (collectFields schema leftValues runtimeType (.object runtimeType PUnit.unit)
          leftSelectionSet)
        (step :: rest)
    -> ResponsePath.collectedFieldsSelectPath schema rightValues
        (collectFields schema rightValues runtimeType (.object runtimeType PUnit.unit)
          rightSelectionSet)
        (step :: rest)

/-- Variables used by both selection sets have equivalent values on both sides. -/
def VariablesAgree (leftValues rightValues : VariableValues)
    (leftSelectionSet rightSelectionSet : List Selection)
    : Prop :=
  ∀ name,
    name ∈ Validation.selectionSetVariables leftSelectionSet
    -> name ∈ Validation.selectionSetVariables rightSelectionSet
    -> Option.Rel
        (fun leftValue rightValue =>
          InputValue.equivalent leftValue.toInputValue rightValue.toInputValue)
        (lookupVariableValue? leftValues name) (lookupVariableValue? rightValues name)

private def executableFieldOf (field : ConditionTree.Field) : ExecutableField :=
  {
    fieldName := field.fieldName
    arguments := field.arguments
    selectionSet := field.selectionSet
  }

private theorem executableRepresentative_mem (group : CollectedFieldGroup)
    : executableFieldOf group.representativeField ∈ group.toExecutableGroup.2 := by
  simp [executableFieldOf, CollectedFieldGroup.toExecutableGroup,
    CollectedFieldGroup.representativeField, CollectedFieldGroup.fields,
    ConditionTree.FieldGroup.fields]

private theorem argumentsEquivalent_refl (arguments : List Argument)
    : Argument.argumentsEquivalent arguments arguments :=
  ⟨
    fun argument hargument => ⟨argument, hargument, ⟨rfl, inputValue_equivalent_refl _⟩⟩,
    fun argument hargument => ⟨argument, hargument, ⟨rfl, inputValue_equivalent_refl _⟩⟩
  ⟩

private theorem collectFields_keysNodup {ObjectRef : Type} (schema : Schema)
    (variableValues : VariableValues) (parentType : Name)
    (source : ResolverValue ObjectRef) (selectionSet : List Selection)
    : ((collectFields schema variableValues parentType source selectionSet).map
        Prod.fst).Nodup :=
  (FieldGroups.executableGroupNamesNodup_iff_map_fst_nodup _).mp
    (NormalForm.collectFields_namesNodup schema variableValues parentType source
      selectionSet)

/-- If every path the left selection set selects at a runtime type is selected by the
right one too, the left runtime case costs no more than the right one there. Each left
response-name group is matched to the right group with the same response name: the two
select the same field with equivalent arguments, so they charge the same field cost, and
their children compare by induction on the left selection set's response depth. -/
theorem runtimeCase_le (schema : Schema) (model : CostModel)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    : ∀ (depth : Nat) (leftValues rightValues : VariableValues)
        (leftParentType rightParentType : Name)
        (leftInherited rightInherited : List BooleanLiteral)
        (leftSelectionSet leftExecution rightSelectionSet rightExecution : List Selection)
        (runtimeType : Name),
        Termination.selectionSetResponseDepth leftSelectionSet < depth
        -> leftSelectionSet.Perm leftExecution
        -> rightSelectionSet.Perm rightExecution
        -> booleanConditionAllows leftValues leftInherited = true
        -> booleanConditionAllows rightValues rightInherited = true
        -> runtimeType ∈ schema.getPossibleTypes leftParentType
        -> runtimeType ∈ schema.getPossibleTypes rightParentType
        -> SideReady schema runtimeType leftExecution
        -> SideReady schema runtimeType rightExecution
        -> SelectsPathsWithin schema runtimeType leftValues leftExecution rightValues
            rightExecution
        -> VariablesAgree leftValues rightValues leftExecution rightExecution
        -> ∀ sizedFields,
            runtimeCase schema model leftValues leftParentType leftInherited
              leftSelectionSet runtimeType sizedFields runtimeType
            ≤ runtimeCase schema model rightValues rightParentType rightInherited
                rightSelectionSet runtimeType sizedFields runtimeType := by
  intro depth
  induction depth with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ _ hdepth
      exact absurd hdepth (Nat.not_lt_zero _)
  | succ depth ih =>
      intro leftValues rightValues leftParentType rightParentType leftInherited
        rightInherited leftSelectionSet leftExecution rightSelectionSet rightExecution
        runtimeType hdepth hleftPerm hrightPerm hleftInherited hrightInherited
        hleftRuntime hrightRuntime hleftReady hrightReady hpaths hagree sizedFields
      let leftTree := ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
        leftParentType leftInherited leftValues leftSelectionSet
      let rightTree := ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
        rightParentType rightInherited rightValues rightSelectionSet
      let leftGroups := CaseForestRuntimeCase.fieldGroups leftParentType leftInherited
        (.ofConditionTree leftTree) leftTree.condition.possibleTypes runtimeType leftValues
      let rightGroups := CaseForestRuntimeCase.fieldGroups rightParentType rightInherited
        (.ofConditionTree rightTree) rightTree.condition.possibleTypes runtimeType
        rightValues
      have hleftScope : runtimeType ∈ leftTree.condition.possibleTypes := by
        change runtimeType
          ∈ (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
              leftParentType leftInherited leftValues leftSelectionSet).condition.possibleTypes
        rw [ofSelectionSetInScopeWithKnownFalsePruning_possibleTypes]
        exact hleftRuntime
      have hrightScope : runtimeType ∈ rightTree.condition.possibleTypes := by
        change runtimeType
          ∈ (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
              rightParentType rightInherited rightValues
              rightSelectionSet).condition.possibleTypes
        rw [ofSelectionSetInScopeWithKnownFalsePruning_possibleTypes]
        exact hrightRuntime
      have hleftBridge :
          FieldGroups.RuntimeGroupsPermutationEquivalent
            (leftGroups.map CollectedFieldGroup.toExecutableGroup)
            (collectFields schema leftValues runtimeType (.object runtimeType PUnit.unit)
              leftExecution) :=
        runtimeCaseGroupsWithVariables_permutationEquivalent_of_perm schema leftParentType
          runtimeType runtimeType leftInherited hleftPerm leftValues leftValues
          (fun _name _value hvalue => by rw [hvalue]; rfl) PUnit.unit hleftInherited
          (List.contains_iff_mem.mpr hleftRuntime)
      have hrightBridge :
          FieldGroups.RuntimeGroupsPermutationEquivalent
            (rightGroups.map CollectedFieldGroup.toExecutableGroup)
            (collectFields schema rightValues runtimeType (.object runtimeType PUnit.unit)
              rightExecution) :=
        runtimeCaseGroupsWithVariables_permutationEquivalent_of_perm schema rightParentType
          runtimeType runtimeType rightInherited hrightPerm rightValues rightValues
          (fun _name _value hvalue => by rw [hvalue]; rfl) PUnit.unit hrightInherited
          (List.contains_iff_mem.mpr hrightRuntime)
      dsimp only [runtimeCase]
      rw [CaseForestRuntimeCase.summarize_eq_resolved,
        CaseForestRuntimeCase.summarize_eq_resolved]
      refine summarizeFieldGroups_le_of_keyMatch schema model leftValues rightValues
        leftGroups rightGroups leftValues rightValues sizedFields runtimeType
        (staticResponseNamesNodup _ _ hleftBridge)
        (staticResponseNamesNodup _ _ hrightBridge) ?_
      intro g hg
      have hgConditions := CaseForestRuntimeCase.fieldGroups_conditions leftParentType
        leftInherited (.ofConditionTree leftTree) leftTree.condition.possibleTypes
        runtimeType leftValues hleftInherited hleftScope g hg
      have hgShape := CaseForestRuntimeCase.fieldGroups_shape leftParentType leftInherited
        (.ofConditionTree leftTree) leftTree.condition.possibleTypes runtimeType leftValues
        g hg
      have hgMapped :
          (g.responseName, g.toExecutableGroup.2)
            ∈ leftGroups.map CollectedFieldGroup.toExecutableGroup :=
        List.mem_map.mpr ⟨g, hg, rfl⟩
      rcases QueryInclusion.runtimeGroupsPermutationEquivalent_matchingGroup hleftBridge
          hgMapped with
        ⟨leftFields, hleftFields, hleftFieldsPerm⟩
      have hleftRepresentative : executableFieldOf g.representativeField ∈ leftFields :=
        hleftFieldsPerm.subset (executableRepresentative_mem g)
      have hleftSemantics :=
        QueryInclusion.executableGroupsSemanticsReady_collectFields schema leftValues
          runtimeType PUnit.unit leftExecution hleftReady.object hleftReady.ready
          hleftReady.source g.responseName leftFields hleftFields
      rcases hleftSemantics.2.1 _ hleftRepresentative with ⟨definition, hlookup, _⟩
      have hleftValid := collectFields_executableGroupsValid schema leftValues runtimeType
        PUnit.unit leftExecution hschema hleftReady.object hleftReady.ready
        hleftReady.source hleftReady.argumentsNodup g.responseName leftFields hleftFields
      let step : ResponsePath.PathStep := {
          parentObject := runtimeType
          responseName := g.responseName
          field := {
            fieldName := g.representativeField.fieldName
            arguments := g.representativeField.arguments
            outputType := definition.outputType
          }
        }
      have hstepMatch :
          ResponsePath.executableFieldMatchesPathStep schema
            (executableFieldOf g.representativeField) step :=
        ⟨rfl, argumentsEquivalent_refl _, definition, hlookup, rfl⟩
      have hleftStep :
          ResponsePath.collectedFieldsSelectPath schema leftValues
            (collectFields schema leftValues runtimeType (.object runtimeType PUnit.unit)
              leftExecution)
            [step] :=
        ⟨leftFields, hleftFields, _, hleftRepresentative, hstepMatch⟩
      rcases hpaths step [] rfl hleftStep with
        ⟨rightFields, hrightFields, rightWitness, hrightWitness, hrightMatch⟩
      rcases hrightMatch with ⟨hrightWitnessName, hrightWitnessArguments, _⟩
      rcases QueryInclusion.runtimeGroupsPermutationEquivalent_matchingGroup
          (QueryInclusion.runtimeGroupsPermutationEquivalent_symm hrightBridge)
          hrightFields with
        ⟨hFields, hhMapped, hrightFieldsPerm⟩
      rcases List.mem_map.mp hhMapped with ⟨h, hh, hhExecutable⟩
      have hhName : h.responseName = g.responseName := congrArg Prod.fst hhExecutable
      have hhFields : h.toExecutableGroup.2 = hFields := congrArg Prod.snd hhExecutable
      have hrightRepresentative : executableFieldOf h.representativeField ∈ rightFields :=
        hrightFieldsPerm.symm.subset (hhFields ▸ executableRepresentative_mem h)
      have hrightValid := collectFields_executableGroupsValid schema rightValues
        runtimeType PUnit.unit rightExecution hschema hrightReady.object hrightReady.ready
        hrightReady.source hrightReady.argumentsNodup _ rightFields hrightFields
      have hcompatible := hrightValid.mergeCompatible rightWitness
        (executableFieldOf h.representativeField) hrightWitness hrightRepresentative
      have hname : g.representativeField.fieldName = h.representativeField.fieldName :=
        hrightWitnessName.symm.trans hcompatible.1
      have harguments :
          Argument.argumentsEquivalent g.representativeField.arguments
            h.representativeField.arguments :=
        QueryInclusion.argumentsEquivalent_trans
          (FieldMerge.argumentsEquivalent_symm hrightWitnessArguments) hcompatible.2
      have hrightNodup : (h.representativeField.arguments.map Argument.name).Nodup :=
        hrightValid.argumentsNodup _ hrightRepresentative
      have hhConditions := CaseForestRuntimeCase.fieldGroups_conditions rightParentType
        rightInherited (.ofConditionTree rightTree) rightTree.condition.possibleTypes
        runtimeType rightValues hrightInherited hrightScope h hh
      have hhShape := CaseForestRuntimeCase.fieldGroups_shape rightParentType
        rightInherited (.ofConditionTree rightTree) rightTree.condition.possibleTypes
        runtimeType rightValues h hh
      have hhLookup :
          schema.lookupField runtimeType h.representativeField.fieldName = some definition := by
        rw [← hname]
        exact hlookup
      have hleftVariables := collectFields_group_variablesWithin schema leftValues
        runtimeType (.object runtimeType PUnit.unit) leftExecution hleftFields
      have hrightVariables := collectFields_group_variablesWithin schema rightValues
        runtimeType (.object runtimeType PUnit.unit) rightExecution hrightFields
      have hlookups :
          ∀ name,
            name ∈ Validation.argumentsVariables h.representativeField.arguments
            -> Option.Rel
                (fun leftValue rightValue =>
                  InputValue.equivalent leftValue.toInputValue rightValue.toInputValue)
                (lookupVariableValue? leftValues name)
                (lookupVariableValue? rightValues name) := by
        intro name hname'
        exact hagree name
          (hleftVariables.1 _ hleftRepresentative name
            (Or.inl ((Validation.argumentsVariables_mem_iff_of_equivalent name
              harguments).2 hname')))
          (hrightVariables.1 _ hrightRepresentative name (Or.inl hname'))
      have houtput :
          definition.outputType.namedType ∈ childParentTypes schema h := by
        have hmember := CollectedFieldGroup.representativeOutputType_mem_fieldOutputTypes
          schema rightValues runtimeType h definition hhConditions.2 hhLookup
        unfold childParentTypes
        simp only [List.mem_eraseDups, List.mem_map]
        exact ⟨definition.outputType, hmember, rfl⟩
      have hchildDepth :
          Termination.selectionSetResponseDepth g.mergedSelectionSet < depth := by
        have hlt := runtimeFieldGroup_mergedSelectionSet_depth_lt schema leftParentType
          leftInherited leftValues leftSelectionSet leftParentType leftInherited
          runtimeType leftValues g hg
        omega
      have hstep :
          ∀ childParentType,
            childParentType ∈ childParentTypes schema g
            -> ∀ childRuntimeType,
                childRuntimeType ∈ schema.getPossibleTypes childParentType
                -> childRuntimeType ∈ schema.getPossibleTypes definition.outputType.namedType
                -> ∀ childSizedFields,
                    childRuntimeCase schema model leftValues g childParentType
                        childRuntimeType childSizedFields childRuntimeType
                      ≤ childRuntimeCase schema model rightValues h
                        definition.outputType.namedType childRuntimeType childSizedFields
                        childRuntimeType := by
        intro childParentType _hchildParentType childRuntimeType hchildRuntime hchildOutput
          childSizedFields
        have hinclude :
            schema.typeIncludesObjectBool definition.outputType.namedType childRuntimeType
              = true :=
          List.contains_iff_mem.mpr hchildOutput
        have hleftChild := hleftValid.childrenValid _ definition childRuntimeType
          hleftRepresentative hlookup hinclude
        have hrightChild := hrightValid.childrenValid _ definition childRuntimeType
          hrightRepresentative hhLookup hinclude
        exact ih leftValues rightValues childParentType definition.outputType.namedType
          g.childInheritedBooleanCondition h.childInheritedBooleanCondition
          g.mergedSelectionSet (mergedFieldSelectionSet leftFields)
          h.mergedSelectionSet (mergedFieldSelectionSet rightFields) childRuntimeType
          hchildDepth
          (collectedFieldGroup_mergedSelectionSet_perm g leftFields hgShape.2
            hleftFieldsPerm)
          (collectedFieldGroup_mergedSelectionSet_perm h rightFields hhShape.2
            (by rw [hhFields]; exact hrightFieldsPerm.symm))
          (ConditionTree.childInheritedBooleanCondition_allows leftValues _ _
            hgConditions.1 (Bool.and_eq_true_iff.mp hgConditions.2).2)
          (ConditionTree.childInheritedBooleanCondition_allows rightValues _ _
            hhConditions.1 (Bool.and_eq_true_iff.mp hhConditions.2).2)
          hchildRuntime hchildOutput
          ⟨hleftChild.1, hleftChild.2.1, hleftChild.2.2,
            selectionSetArgumentsNodup_mergedFieldSelectionSet leftFields
              hleftValid.childArgumentsNodup⟩
          ⟨hrightChild.1, hrightChild.2.1, hrightChild.2.2,
            selectionSetArgumentsNodup_mergedFieldSelectionSet rightFields
              hrightValid.childArgumentsNodup⟩
          (by
            intro childStep childRest hchildStep hleftChildPath
            have hparent := hpaths step (childStep :: childRest) rfl
              ⟨leftFields, hleftFields, ⟨_, hleftRepresentative, hstepMatch⟩,
                (by
                  change childStep.parentObject
                    ∈ schema.getPossibleTypes definition.outputType.namedType
                  rw [hchildStep]
                  exact hchildOutput),
                (by
                  rw [hchildStep,
                    NormalForm.collectSubfields_eq_collectFields_mergedFieldSelectionSet]
                  exact hleftChildPath)⟩
            rcases hparent with ⟨rightFields', hrightFields', _, _, hrightChildPath⟩
            have hsame : rightFields' = rightFields :=
              congrArg Prod.snd
                (FieldGroups.pair_eq_of_map_fst_nodup
                  (collectFields_keysNodup schema rightValues runtimeType
                    (.object runtimeType PUnit.unit) rightExecution)
                  hrightFields' hrightFields rfl)
            subst hsame
            rw [hchildStep,
              NormalForm.collectSubfields_eq_collectFields_mergedFieldSelectionSet]
              at hrightChildPath
            exact hrightChildPath)
          (fun name hleftName hrightName =>
            hagree name (hleftVariables.2 name hleftName)
              (hrightVariables.2 name hrightName))
          childSizedFields
      refine ⟨h, hh, hhName, ?_⟩
      have hgContains : g.condition.possibleTypes.contains runtimeType = true :=
        (Bool.and_eq_true_iff.mp hgConditions.2).1
      have hhContains : h.condition.possibleTypes.contains runtimeType = true :=
        (Bool.and_eq_true_iff.mp hhConditions.2).1
      change groupCost schema model leftValues g _ sizedFields runtimeType
        ≤ groupCost schema model rightValues h _ sizedFields runtimeType
      unfold groupCost
      simp only [hgContains, hhContains, ↓reduceIte]
      have hcost := fieldUseCostAtParentTypeWithVariables_eq_of_coercionEquivalent schema
        model leftValues rightValues runtimeType
        (CaseForest.summarizeChildTypes (algebra schema model leftValues) schema g
          (childParentTypes schema g) leftValues leftValues)
        sizedFields g.representativeField.fieldName
        (left := g.representativeField.arguments) (right := h.representativeField.arguments)
        (fun coercedDefinition _ =>
          ArgumentCoercionResult.equivalent_trans
            (coerceArgumentValues_equivalent_of_equivalent_rightNodup schema leftValues
              coercedDefinition.arguments hrightNodup harguments)
            (coerceArgumentValues_equivalent_of_lookup_agreement schema
              coercedDefinition.arguments h.representativeField.arguments hlookups))
      rw [hcost, hname]
      apply fieldUseCostAtParentTypeWithVariables_mono_on
      intro childDefinition hchildDefinition childSizedFields childRuntimeType hchildRuntime
      have hsame : childDefinition = definition :=
        Option.some.inj (hchildDefinition.symm.trans hhLookup)
      rw [hsame] at hchildRuntime
      exact summarizeChildTypes_le schema model leftValues rightValues g h
        definition.outputType.namedType houtput hstep childSizedFields childRuntimeType
        hchildRuntime

end RuntimeCaseComparison

-----------------------------------------------------------------------------------------
-- Root paths from query inclusion
-----------------------------------------------------------------------------------------

section RootPaths

open Execution

/-- Path selection reads condition variables only through whether they are `true`. -/
theorem collectedFieldsSelectPath_of_booleanAgreement (schema : Schema)
    (left right : VariableValues)
    : ∀ (path : List ResponsePath.PathStep) (parentType objectType : Name)
        (selectionSet : List Selection),
        (∀ name,
          name ∈ SelectionConditions.selectionSetBooleanVariables selectionSet
          -> (inputValueBoolean? left (.variable name) == some true)
              = (inputValueBoolean? right (.variable name) == some true))
        -> ResponsePath.collectedFieldsSelectPath schema left
            (collectFields schema left parentType (.object objectType PUnit.unit)
              selectionSet)
            path
        -> ResponsePath.collectedFieldsSelectPath schema right
            (collectFields schema right parentType (.object objectType PUnit.unit)
              selectionSet)
            path
  | [], _parentType, _objectType, _selectionSet, _hagree, hpath => hpath.elim
  | [step], parentType, objectType, selectionSet, hagree, hpath => by
      rw [← QueryInclusion.collectFields_eq_of_boolean_agreement schema left right
        parentType (.object objectType PUnit.unit) selectionSet hagree]
      exact hpath
  | step :: next :: rest, parentType, objectType, selectionSet, hagree, hpath => by
      rcases hpath with ⟨fields, hfields, hmatch, hinclude, hchild⟩
      have hgroups := QueryInclusion.collectFields_eq_of_boolean_agreement schema left right
        parentType (.object objectType PUnit.unit) selectionSet hagree
      refine ⟨fields, hgroups ▸ hfields, hmatch, hinclude, ?_⟩
      rw [NormalForm.collectSubfields_eq_collectFields_mergedFieldSelectionSet] at hchild ⊢
      exact collectedFieldsSelectPath_of_booleanAgreement schema left right (next :: rest)
        next.parentObject next.parentObject (mergedFieldSelectionSet fields)
        (fun name hname =>
          hagree name
            (QueryInclusion.mergedSelectionSet_variables_within_of_group_mem schema left
              parentType objectType selectionSet (step.responseName, fields)
              (by
                rw [QueryInclusion.collectRuntimeFieldGroups_eq_collectFields_object]
                exact hfields)
              name
              (by
                rw [QueryInclusion.executableFieldsMergedSelectionSet_eq_mergedFieldSelectionSet]
                exact hname)))
        hchild

/-- The Boolean case assigning `values name` to each listed variable. -/
def booleanCase (values : Name -> Bool) (variables : List Name) : BoolCase :=
  variables.map fun name => (name, values name)

theorem inputValueBoolean?_booleanCase (values : Name -> Bool)
    : ∀ (variables : List Name) (name : Name),
        name ∈ variables
        -> inputValueBoolean? (boolCaseVariableValues (booleanCase values variables))
              (.variable name)
            = some (values name)
  | [], _name, hmem => by cases hmem
  | candidate :: rest, name, hmem => by
      by_cases heq : candidate = name
      · subst heq
        simp [booleanCase, boolCaseVariableValues, inputValueBoolean?,
          lookupVariableValue?, ConstInputValue.toInputValue, InputValue.staticBoolean?]
      · have hrest : name ∈ rest := by
          rcases List.mem_cons.mp hmem with heqName | hrest
          · exact absurd heqName.symm heq
          · exact hrest
        have hstep := inputValueBoolean?_booleanCase values rest name hrest
        simpa [booleanCase, boolCaseVariableValues, inputValueBoolean?,
          lookupVariableValue?, heq] using hstep

private theorem optionRel_equivalent_symm {left right : Option CoercedInputValue}
    (hrelated
      : Option.Rel
          (fun leftValue rightValue =>
            InputValue.equivalent leftValue.toInputValue rightValue.toInputValue)
          left right)
    : Option.Rel
        (fun leftValue rightValue =>
          InputValue.equivalent leftValue.toInputValue rightValue.toInputValue)
        right left := by
  cases hrelated with
  | none => exact .none
  | some hvalue => exact .some (FieldMerge.inputValue_equivalent_symm hvalue)

private theorem variableDefinition_of_find {definitions : List VariableDefinition}
    {name : Name} {definition : VariableDefinition}
    (hfind : Validation.getVariableDefinition? definitions name = some definition)
    : definition ∈ definitions ∧ definition.name = name := by
  unfold Validation.getVariableDefinition? at hfind
  exact ⟨List.mem_of_find?_eq_some hfind, by simpa using List.find?_some hfind⟩

/-- Variables used by two valid operations with compatible shared definitions have
equivalent coerced values on both sides. -/
theorem applyVariableDefaults_variablesAgree {schema : Schema}
    {operation larger : Operation}
    (hvalid : Validation.operationDefinitionValid schema operation)
    (hlargerValid : Validation.operationDefinitionValid schema larger)
    (hshared
      : QueryInclusion.sharedVariableDefinitionsSyntacticallyCompatible
          larger.variableDefinitions
          operation.variableDefinitions)
    (variableValues : VariableValues)
    : VariablesAgree (applyVariableDefaults operation variableValues)
        (applyVariableDefaults larger variableValues)
        operation.selectionSet larger.selectionSet := by
  intro name hleftName hrightName
  rcases Validation.selectionSetValid_variable_defined _
      (Validation.operationDefinitionValid_selectionSetValid hvalid) hleftName with
    ⟨leftDefinition, hleftDefinition⟩
  rcases Validation.selectionSetValid_variable_defined _
      (Validation.operationDefinitionValid_selectionSetValid hlargerValid) hrightName with
    ⟨rightDefinition, hrightDefinition⟩
  rcases variableDefinition_of_find hleftDefinition with ⟨hleftMem, hleftNameEq⟩
  rcases variableDefinition_of_find hrightDefinition with ⟨hrightMem, hrightNameEq⟩
  have hrelated := QueryInclusion.applyVariableDefaults_shared_lookup_equivalent hshared
    (Validation.operationDefinitionValid_variableDefinitionsValid hlargerValid).1
    (Validation.operationDefinitionValid_variableDefinitionsValid hvalid).1
    hrightMem hleftMem (hrightNameEq.trans hleftNameEq.symm) variableValues
  rw [hrightNameEq, hleftNameEq] at hrelated
  exact optionRel_equivalent_symm hrelated

/-- Query inclusion makes every root path of the smaller operation, selected under its own
coerced variable values, a root path of the larger operation under its own values. -/
theorem selectsPathsWithin_of_includes {schema : Schema} {operation larger : Operation}
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hvalid : Validation.operationDefinitionValid schema operation)
    (hlargerValid : Validation.operationDefinitionValid schema larger)
    (hincludes : QueryInclusion.includes schema larger operation)
    (variableValues : VariableValues)
    : SelectsPathsWithin schema schema.queryType
        (applyVariableDefaults operation variableValues) operation.selectionSet
        (applyVariableDefaults larger variableValues) larger.selectionSet := by
  let leftValues := applyVariableDefaults operation variableValues
  let rightValues := applyVariableDefaults larger variableValues
  have hleftRoot : operation.rootType schema = schema.queryType :=
    Validation.operationDefinitionValid_rootType_eq hvalid
  have hrightRoot : larger.rootType schema = schema.queryType :=
    Validation.operationDefinitionValid_rootType_eq hlargerValid
  have hquerySelf : schema.queryType ∈ schema.getPossibleTypes schema.queryType := by
    rw [QueryInclusion.getPossibleTypes_eq_singleton_of_object schema hschema.2.1]
    simp
  have hagree := applyVariableDefaults_variablesAgree hvalid hlargerValid hincludes.1
    variableValues
  have hshared :
      ∀ name,
        name ∈ SelectionConditions.selectionSetBooleanVariables operation.selectionSet
        -> name ∈ SelectionConditions.selectionSetBooleanVariables larger.selectionSet
        -> inputValueBoolean? leftValues (.variable name)
            = inputValueBoolean? rightValues (.variable name) := by
    intro name hleftName hrightName
    exact QueryInclusion.inputValueBoolean?_eq_of_lookup_equivalent
      (hagree name
        (QueryInclusion.modeledConditionVariable_mem_selectionVariables _ name hleftName)
        (QueryInclusion.modeledConditionVariable_mem_selectionVariables _ name hrightName))
  intro step rest hstep hleftPath
  let variables :=
    QueryInclusion.comparisonConditionVariables larger.selectionSet operation.selectionSet
  let values : Name -> Bool := fun name =>
    if name ∈ SelectionConditions.selectionSetBooleanVariables operation.selectionSet then
      inputValueBoolean? leftValues (.variable name) == some true
    else
      inputValueBoolean? rightValues (.variable name) == some true
  let assignment := booleanCase values variables
  have hcomplete : boolVarsComplete variables (boolCaseVariableValues assignment) :=
    fun name hname => ⟨values name, inputValueBoolean?_booleanCase values variables name hname⟩
  have hleftAgree :
      ∀ name,
        name ∈ SelectionConditions.selectionSetBooleanVariables operation.selectionSet
        -> (inputValueBoolean? leftValues (.variable name) == some true)
            = (inputValueBoolean? (boolCaseVariableValues assignment) (.variable name)
                == some true) := by
    intro name hname
    rw [inputValueBoolean?_booleanCase values variables name
      (by
        simp [variables, QueryInclusion.comparisonConditionVariables, List.mem_eraseDups,
          hname])]
    simp [values, hname]
  have hrightAgree
      : ∀ name,
          name ∈ SelectionConditions.selectionSetBooleanVariables larger.selectionSet
          -> (inputValueBoolean? (boolCaseVariableValues assignment) (.variable name)
                == some true)
              = (inputValueBoolean? rightValues (.variable name) == some true) := by
    intro name hname
    rw [inputValueBoolean?_booleanCase values variables name
      (by
        simp [variables, QueryInclusion.comparisonConditionVariables, List.mem_eraseDups,
          hname])]
    by_cases hleftName : name ∈ SelectionConditions.selectionSetBooleanVariables
        operation.selectionSet
    · simp only [values, hleftName, ↓reduceIte]
      rw [hshared name hleftName hname]
      cases inputValueBoolean? rightValues (.variable name) with
      | none => rfl
      | some value => cases value <;> rfl
    · simp [values, hleftName]
  have hleftAssigned := collectedFieldsSelectPath_of_booleanAgreement schema leftValues
    (boolCaseVariableValues assignment) (step :: rest) schema.queryType schema.queryType
    operation.selectionSet hleftAgree hleftPath
  have hoperation : ResponsePath.operationSelectsPath schema operation assignment
      (step :: rest) := by
    refine ⟨?_, ?_⟩
    · change step.parentObject ∈ schema.getPossibleTypes (operation.rootType schema)
      rw [hleftRoot, hstep]
      exact hquerySelf
    · change ResponsePath.collectedFieldsSelectPath schema (boolCaseVariableValues assignment)
        (collectFields schema (boolCaseVariableValues assignment)
          (operation.rootType schema) (.object step.parentObject PUnit.unit)
          operation.selectionSet)
        (step :: rest)
      rw [hleftRoot, hstep]
      exact hleftAssigned
  have hlarger := (hincludes.2 assignment hcomplete (step :: rest) hoperation).2
  change ResponsePath.collectedFieldsSelectPath schema (boolCaseVariableValues assignment)
      (collectFields schema (boolCaseVariableValues assignment)
        (larger.rootType schema) (.object step.parentObject PUnit.unit)
        larger.selectionSet)
      (step :: rest) at hlarger
  rw [hrightRoot, hstep] at hlarger
  exact collectedFieldsSelectPath_of_booleanAgreement schema
    (boolCaseVariableValues assignment) rightValues (step :: rest) schema.queryType
    schema.queryType larger.selectionSet hrightAgree hlarger

end RootPaths

end Monotonicity

namespace ExactCases

open Execution
open GraphQL.ConditionTree
open GraphQL.TreeSummary.ExactCases
open Monotonicity

/-- Witness for `EstimateMonotoneUnderInclusion`, with no normal-form premise. The two
operations' estimates are summaries of their root selection sets at the query type. Each
summary is bounded by its runtime case there, the smaller operation's runtime case is
bounded by the larger one's along included response paths, and the larger runtime case is
bounded by the larger summary. -/
theorem estimateMonotoneUnderInclusion (schema : Schema) (model : CostModel)
    : EstimateMonotoneUnderInclusion schema model := by
  intro hschema variableValues operation larger hvalid hlargerValid hincludes
    hlargerCoerces
  let leftValues := applyVariableDefaults operation variableValues
  let rightValues := applyVariableDefaults larger variableValues
  have hleftRoot : operation.rootType schema = schema.queryType :=
    Validation.operationDefinitionValid_rootType_eq hvalid
  have hrightRoot : larger.rootType schema = schema.queryType :=
    Validation.operationDefinitionValid_rootType_eq hlargerValid
  have hqueryObject : schema.objectType schema.queryType := hschema.2.1
  have hquerySelf : schema.queryType ∈ schema.getPossibleTypes schema.queryType := by
    rw [QueryInclusion.getPossibleTypes_eq_singleton_of_object schema hqueryObject]
    simp
  have hleftReady : SideReady schema schema.queryType operation.selectionSet := by
    have hready :=
      NormalForm.CompleteNormalization.operation_selectionSetSemanticsReady_of_valid
        hschema hvalid
    have hsource := QueryInclusion.operation_runtimeMergeSource_of_valid hschema hvalid
    rw [hleftRoot] at hready hsource
    exact ⟨hqueryObject, hready, hsource,
      Execution.selectionSetArgumentsNodup_of_selectionSetValid
        (Validation.operationDefinitionValid_selectionSetValid hvalid)⟩
  have hrightReady : SideReady schema schema.queryType larger.selectionSet := by
    have hready :=
      NormalForm.CompleteNormalization.operation_selectionSetSemanticsReady_of_valid
        hschema hlargerValid
    have hsource := QueryInclusion.operation_runtimeMergeSource_of_valid hschema
      hlargerValid
    rw [hrightRoot] at hready hsource
    exact ⟨hqueryObject, hready, hsource,
      Execution.selectionSetArgumentsNodup_of_selectionSetValid
        (Validation.operationDefinitionValid_selectionSetValid hlargerValid)⟩
  have hcase := runtimeCase_le schema model hschema
    (Termination.selectionSetResponseDepth operation.selectionSet + 1) leftValues
    rightValues schema.queryType schema.queryType [] [] operation.selectionSet
    operation.selectionSet larger.selectionSet larger.selectionSet schema.queryType
    (Nat.lt_succ_self _) (List.Perm.refl _) (List.Perm.refl _) rfl rfl hquerySelf
    hquerySelf hleftReady hrightReady
    (selectsPathsWithin_of_includes hschema hvalid hlargerValid hincludes variableValues)
    (applyVariableDefaults_variablesAgree hvalid hlargerValid hincludes.1 variableValues) []
  let leftTree := ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
    schema.queryType [] leftValues operation.selectionSet
  let rightTree := ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
    schema.queryType [] rightValues larger.selectionSet
  have hleftScope : schema.queryType ∈ leftTree.condition.possibleTypes := by
    change schema.queryType
      ∈ (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
          schema.queryType [] leftValues operation.selectionSet).condition.possibleTypes
    rw [ofSelectionSetInScopeWithKnownFalsePruning_possibleTypes]
    exact hquerySelf
  have hrightScope : schema.queryType ∈ rightTree.condition.possibleTypes := by
    change schema.queryType
      ∈ (ConditionTree.ofSelectionSetInScopeWithKnownFalsePruning schema
          schema.queryType [] rightValues larger.selectionSet).condition.possibleTypes
    rw [ofSelectionSetInScopeWithKnownFalsePruning_possibleTypes]
    exact hquerySelf
  have hleftFull := CaseForest.summarize_le_runtime schema model leftValues
    schema.queryType [] (.ofConditionTree leftTree) leftTree.condition.possibleTypes
    leftValues leftValues [] schema.queryType hleftScope
  have hrightFull := CaseForestRuntimeCase.summarize_le (algebra schema model rightValues)
    (algebraLawful schema model rightValues) schema schema.queryType []
    (.ofConditionTree rightTree) rightTree.condition.possibleTypes schema.queryType
    rightValues rightValues hrightScope [] schema.queryType
  have hselection := bound_le_trans hleftFull (bound_le_trans hcase hrightFull)
  have hleftSummary :
      (TreeSummary.ExactCases.summarizeOperationWithVariables (algebra schema model) schema
          leftValues operation) [] schema.queryType
        = (CaseForest.summarize (algebra schema model leftValues) schema []
            (.ofConditionTree leftTree) leftTree.condition.possibleTypes leftValues
            leftValues) [] schema.queryType := by
    simp only [TreeSummary.ExactCases.summarizeOperationWithVariables,
      CaseForest.summarizeSelectionSet, CaseForest.summarizeConditionTree]
    rw [hleftRoot]
  have hrightSummary :
      (TreeSummary.ExactCases.summarizeOperationWithVariables (algebra schema model) schema
          rightValues larger) [] schema.queryType
        = (CaseForest.summarize (algebra schema model rightValues) schema []
            (.ofConditionTree rightTree) rightTree.condition.possibleTypes rightValues
            rightValues) [] schema.queryType := by
    simp only [TreeSummary.ExactCases.summarizeOperationWithVariables,
      CaseForest.summarizeSelectionSet, CaseForest.summarizeConditionTree]
    rw [hrightRoot]
  have hlargerCoerce : coerceVariableValues larger variableValues = some rightValues :=
    coerceVariableValues_eq_some_of_isSome hlargerCoerces
  unfold estimateOperationWithVariables
  rw [hlargerCoerce]
  cases hcoerce : coerceVariableValues operation variableValues with
  | none =>
      -- A request error estimates to zero, below every estimate.
      exact ⟨Int.le_max_left _ _, Nat.zero_le _⟩
  | some coercedValues =>
      obtain rfl := coerceVariableValues_eq_some hcoerce
      simp only []
      rw [hleftSummary, hrightSummary]
      refine ⟨?_, hselection.2⟩
      have htype := hselection.1
      simp only [Int.ofNat_eq_natCast]
      omega

end ExactCases

end StaticCost
end TreeSummary
end GraphQL
