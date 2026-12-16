import GraphQL.Theories.TreeSummary.StaticCost
import Proofs.GraphQL.Theories.TreeSummary.ExactCases.Soundness
import Proofs.GraphQL.Theories.TreeSummary.ExactCasesOptimality
import Proofs.GraphQL.Theories.TreeSummary.Syntactic.Soundness

/-! Static-cost algebra laws, local optimality, and execution soundness.

`StaticCost.Internal.evaluateAnnotatedResponse` is the concrete cost fold. The generic
exact-case tree-summary theorem reduces execution soundness to the local soundness
proof below. The optimality section independently proves feasible pointwise least bounds
for the same modeled local field transfers.
-/

namespace GraphQL
namespace TreeSummary
namespace StaticCost

open GraphQL.TreeSummary.ExactCases
open GraphQL.AnnotatedExecution
open TreeSummary.Optimality
open Internal

private theorem cost_le_refl (cost : Bound) : cost ≤ cost :=
  ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem cost_le_trans {left middle right : Bound}
    (hleft : left ≤ middle) (hright : middle ≤ right)
    : left ≤ right :=
  ⟨Nat.le_trans hleft.1 hright.1, Nat.le_trans hleft.2 hright.2⟩

private theorem cost_add_le_add {left lower right upper : Bound}
    (hleft : left ≤ lower) (hright : right ≤ upper)
    : Bound.add left right ≤ Bound.add lower upper :=
  ⟨Nat.add_le_add hleft.1 hright.1, Nat.add_le_add hleft.2 hright.2⟩

private theorem cost_zero_le (cost : Bound) : Bound.zero ≤ cost :=
  ⟨Nat.zero_le _, Nat.zero_le _⟩

private theorem estimate_le_refl (cost : Cost) : cost ≤ cost :=
  ⟨Int.le_refl _, Nat.le_refl _⟩

-- A variable request error returns null data, which has no actual cost.
theorem actualCost_requestError (schema : Schema) (model : CostModel)
    : actualCost schema model { data := .null, errors := 1 } = Cost.zero := by
  simp [actualCost, Internal.responseRootCost, Internal.evaluateAnnotatedResponse,
    TreeSummary.foldAnnotatedResponse, foldAnnotatedResponseValue, concreteAlgebra,
    Internal.ResponseObservation.empty, Cost.add, Cost.zero]

private theorem cost_add_zero (cost : Bound) : Bound.add cost Bound.zero = cost := by
  cases cost
  simp [Bound.add, Bound.zero]

private theorem cost_le_max_left (left right : Bound) : left ≤ Bound.max left right :=
  ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩

private theorem cost_le_max_right (left right : Bound) : right ≤ Bound.max left right :=
  ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩

private theorem cost_max_le {left right upper : Bound}
    (hleft : left ≤ upper) (hright : right ≤ upper)
    : Bound.max left right ≤ upper :=
  ⟨Nat.max_le.mpr ⟨hleft.1, hright.1⟩, Nat.max_le.mpr ⟨hleft.2, hright.2⟩⟩

private theorem cost_max_mono {leftLower leftUpper rightLower rightUpper : Bound}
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

private theorem nat_add_max_left (left right other : Nat)
    : max left right + other = max (left + other) (right + other) := by
  by_cases hle : left ≤ right
  · rw [Nat.max_eq_right hle,
      Nat.max_eq_right (Nat.add_le_add_right hle other)]
  · have hge : right ≤ left := Nat.le_of_not_ge hle
    rw [Nat.max_eq_left hge,
      Nat.max_eq_left (Nat.add_le_add_right hge other)]

private theorem nat_add_max_right (other left right : Nat)
    : other + max left right = max (other + left) (other + right) := by
  by_cases hle : left ≤ right
  · rw [Nat.max_eq_right hle,
      Nat.max_eq_right (Nat.add_le_add_left hle other)]
  · have hge : right ≤ left := Nat.le_of_not_ge hle
    rw [Nat.max_eq_left hge,
      Nat.max_eq_left (Nat.add_le_add_left hge other)]

private theorem nat_max_interchange
    (leftAccumulator rightAccumulator leftValue rightValue : Nat)
    : max (max leftAccumulator rightAccumulator) (max leftValue rightValue)
      = max (max leftAccumulator leftValue) (max rightAccumulator rightValue) := by
  rw [Nat.max_assoc, Nat.max_left_comm rightAccumulator leftValue rightValue,
    ← Nat.max_assoc]

private theorem cost_add_max_left (left right other : Bound)
    : Bound.add (Bound.max left right) other
      = Bound.max (Bound.add left other) (Bound.add right other) := by
  rcases left with ⟨leftType, leftField⟩
  rcases right with ⟨rightType, rightField⟩
  rcases other with ⟨otherType, otherField⟩
  change
    Bound.mk (max leftType rightType + otherType)
        (max leftField rightField + otherField)
      = Bound.mk (max (leftType + otherType) (rightType + otherType))
          (max (leftField + otherField) (rightField + otherField))
  rw [nat_add_max_left, nat_add_max_left]

private theorem cost_add_max_right (other left right : Bound)
    : Bound.add other (Bound.max left right)
      = Bound.max (Bound.add other left) (Bound.add other right) := by
  rcases left with ⟨leftType, leftField⟩
  rcases right with ⟨rightType, rightField⟩
  rcases other with ⟨otherType, otherField⟩
  change
    Bound.mk (otherType + max leftType rightType)
        (otherField + max leftField rightField)
      = Bound.mk (max (otherType + leftType) (otherType + rightType))
          (max (otherField + leftField) (otherField + rightField))
  rw [nat_add_max_right, nat_add_max_right]

private theorem cost_max_interchange
    (leftAccumulator rightAccumulator leftValue rightValue : Bound)
    : Bound.max (Bound.max leftAccumulator rightAccumulator)
        (Bound.max leftValue rightValue)
      = Bound.max (Bound.max leftAccumulator leftValue)
          (Bound.max rightAccumulator rightValue) := by
  rcases leftAccumulator with ⟨leftAccumulatorType, leftAccumulatorField⟩
  rcases rightAccumulator with ⟨rightAccumulatorType, rightAccumulatorField⟩
  rcases leftValue with ⟨leftValueType, leftValueField⟩
  rcases rightValue with ⟨rightValueType, rightValueField⟩
  change
    Bound.mk
        (max (max leftAccumulatorType rightAccumulatorType)
          (max leftValueType rightValueType))
        (max (max leftAccumulatorField rightAccumulatorField)
          (max leftValueField rightValueField))
      = Bound.mk
          (max (max leftAccumulatorType leftValueType)
            (max rightAccumulatorType rightValueType))
          (max (max leftAccumulatorField leftValueField)
            (max rightAccumulatorField rightValueField))
  rw [nat_max_interchange leftAccumulatorType rightAccumulatorType leftValueType
      rightValueType,
    nat_max_interchange leftAccumulatorField rightAccumulatorField leftValueField
      rightValueField]

private theorem foldl_project_max_pair
    {alpha : Type} (combined left right : alpha -> Bound)
    (values : List alpha) (leftAccumulator rightAccumulator : Bound)
    (hcombined
      : ∀ value, value ∈ values -> combined value = Bound.max (left value) (right value))
    : values.foldl (fun maximum value => Bound.max maximum (combined value))
        (Bound.max leftAccumulator rightAccumulator)
      = Bound.max
          (values.foldl (fun maximum value => Bound.max maximum (left value))
            leftAccumulator)
          (values.foldl (fun maximum value => Bound.max maximum (right value))
            rightAccumulator) := by
  induction values generalizing leftAccumulator rightAccumulator with
  | nil => rfl
  | cons first rest ih =>
      simp only [List.foldl_cons]
      rw [hcombined first (by simp), cost_max_interchange]
      exact ih _ _
        (by
          intro value hvalue
          exact hcombined value (by simp [hvalue]))

private theorem actualCost_le_refl (cost : Cost) : cost ≤ cost :=
  ⟨Int.le_refl _, Nat.le_refl _⟩

private theorem actualCost_le_trans {left middle right : Cost}
    (hleft : left ≤ middle) (hright : middle ≤ right)
    : left ≤ right :=
  ⟨Int.le_trans hleft.1 hright.1, Nat.le_trans hleft.2 hright.2⟩

private theorem actualCost_add_le_add {left lower right upper : Cost}
    (hleft : left ≤ lower) (hright : right ≤ upper)
    : Cost.add left right ≤ Cost.add lower upper :=
  ⟨Int.add_le_add hleft.1 hright.1, Nat.add_le_add hleft.2 hright.2⟩

private theorem actualCost_zero_add (cost : Cost) : Cost.add Cost.zero cost = cost := by
  cases cost
  simp [Cost.add, Cost.zero]

private theorem actualCost_add_zero (cost : Cost) : Cost.add cost Cost.zero = cost := by
  cases cost
  simp [Cost.add, Cost.zero]

private theorem bound_toCost_le_toCost {lower upper : Bound} (hle : lower ≤ upper)
    : lower.toCost ≤ upper.toCost :=
  ⟨Int.ofNat_le.mpr hle.1, hle.2⟩

private theorem bound_toCost_add (left right : Bound)
    : (Bound.add left right).toCost = Cost.add left.toCost right.toCost := by
  cases left
  cases right
  simp [Bound.add, Bound.toCost, Cost.add]

-----------------------------------------------------------------------------------------
-- Semantic argument invariance
-----------------------------------------------------------------------------------------

mutual
  private theorem inputValue_eq_of_structuralEquivalent
      (left right : InputValue)
      (hequivalent : InputValue.structuralEquivalent left right)
      : left = right := by
    cases left <;> cases right <;>
      simp only [InputValue.structuralEquivalent] at hequivalent
    all_goals try { contradiction }
    all_goals try { simp_all }
    case list.list left right =>
      exact congrArg InputValue.list
        (inputValues_eq_of_structuralEquivalent left right hequivalent)
    case object.object left right =>
      exact congrArg InputValue.object
        (inputObjectFields_eq_of_structuralEquivalent left right hequivalent)

  private theorem inputValues_eq_of_structuralEquivalent
      (left right : List InputValue)
      (hequivalent : InputValue.structuralValuesEquivalent left right)
      : left = right := by
    cases left with
    | nil =>
        cases right <;>
          simp_all [InputValue.structuralValuesEquivalent]
    | cons leftValue leftRest =>
        cases right with
        | nil => simp_all [InputValue.structuralValuesEquivalent]
        | cons rightValue rightRest =>
            simp only [InputValue.structuralValuesEquivalent] at hequivalent
            rw [inputValue_eq_of_structuralEquivalent leftValue rightValue
                hequivalent.1,
              inputValues_eq_of_structuralEquivalent leftRest rightRest
                hequivalent.2]

  private theorem inputObjectFields_eq_of_structuralEquivalent
      (left right : List (Name × InputValue))
      (hequivalent : InputValue.structuralObjectFieldsEquivalent left right)
      : left = right := by
    cases left with
    | nil =>
        cases right <;>
          simp_all [InputValue.structuralObjectFieldsEquivalent]
    | cons leftField leftRest =>
        cases right with
        | nil => simp_all [InputValue.structuralObjectFieldsEquivalent]
        | cons rightField rightRest =>
            rcases leftField with ⟨leftName, leftValue⟩
            rcases rightField with ⟨rightName, rightValue⟩
            simp only [InputValue.structuralObjectFieldsEquivalent] at hequivalent
            rw [hequivalent.1,
              inputValue_eq_of_structuralEquivalent leftValue rightValue
                hequivalent.2.1,
              inputObjectFields_eq_of_structuralEquivalent leftRest rightRest
                hequivalent.2.2]
end

private theorem inputValue_canonical_eq_of_equivalent
    {left right : InputValue} (hequivalent : left.equivalent right)
    : left.canonical = right.canonical :=
  inputValue_eq_of_structuralEquivalent left.canonical right.canonical hequivalent

private theorem insertInputObjectFieldSorted_perm (field : Name × InputValue)
    : ∀ fields, (InputValue.insertObjectFieldSorted field fields).Perm (field :: fields)
  | [] => List.Perm.refl _
  | candidate :: rest => by
      by_cases hle : field.1 ≤ candidate.1
      · simp [InputValue.insertObjectFieldSorted, hle]
      · rw [InputValue.insertObjectFieldSorted]
        simp only [hle, ite_false]
        exact
          ((insertInputObjectFieldSorted_perm field rest).cons candidate).trans
            (List.Perm.swap field candidate rest)

private theorem sortInputObjectFieldsByName_perm
    : ∀ fields, (InputValue.sortObjectFieldsByName fields).Perm fields
  | [] => List.Perm.refl _
  | field :: rest =>
      (insertInputObjectFieldSorted_perm field
        (InputValue.sortObjectFieldsByName rest)).trans
        ((sortInputObjectFieldsByName_perm rest).cons field)

private theorem resolvedInputObjectFieldsCost_eq_of_perm
    (schema : Schema) (model : CostModel) (inputObject : InputObjectType)
    {left right : List (Name × InputValue)} (hperm : left.Perm right)
    : resolvedInputObjectFieldsCost schema model inputObject left
      = resolvedInputObjectFieldsCost schema model inputObject right := by
  induction hperm with
  | nil => rfl
  | cons field hperm ih =>
      rcases field with ⟨fieldName, value⟩
      simp [resolvedInputObjectFieldsCost, ih]
  | swap left right rest =>
      rcases left with ⟨leftName, leftValue⟩
      rcases right with ⟨rightName, rightValue⟩
      simp [resolvedInputObjectFieldsCost, Int.add_assoc, Int.add_left_comm,
        Int.add_comm]
  | trans _ _ ihleft ihrigh => exact ihleft.trans ihrigh

mutual
  private theorem resolvedInputValueCost_canonical
      (schema : Schema) (model : CostModel) (includeOwnWeight : Bool)
      (coordinate : CostCoordinate) (definition : InputValueDefinition)
      : ∀ value,
          resolvedInputValueCost schema model includeOwnWeight coordinate definition
            value.canonical
          = resolvedInputValueCost schema model includeOwnWeight coordinate definition
              value
    | .null => by simp [InputValue.canonical, resolvedInputValueCost]
    | .int value => by simp [InputValue.canonical, resolvedInputValueCost]
    | .float value => by simp [InputValue.canonical, resolvedInputValueCost]
    | .string value => by simp [InputValue.canonical, resolvedInputValueCost]
    | .boolean value => by simp [InputValue.canonical, resolvedInputValueCost]
    | .enum value => by simp [InputValue.canonical, resolvedInputValueCost]
    | .variable name => by simp [InputValue.canonical, resolvedInputValueCost]
    | .list values => by
        simp only [InputValue.canonical, resolvedInputValueCost]
        rw [resolvedInputValuesCost_canonical schema model coordinate definition values]
    | .object fields => by
        simp only [InputValue.canonical, resolvedInputValueCost]
        cases hlookup : schema.lookupInputObject definition.inputType.namedType with
        | none => rfl
        | some inputObject =>
            simp only
            congr 1
            exact
              (resolvedInputObjectFieldsCost_eq_of_perm schema model inputObject
                (sortInputObjectFieldsByName_perm
                  (InputValue.canonicalObjectFields fields))).trans
                (resolvedInputObjectFieldsCost_canonical schema model inputObject fields)

  private theorem resolvedInputValuesCost_canonical
      (schema : Schema) (model : CostModel) (coordinate : CostCoordinate)
      (definition : InputValueDefinition)
      : ∀ values,
          resolvedInputValuesCost schema model coordinate definition
            (InputValue.canonicalValues values)
          = resolvedInputValuesCost schema model coordinate definition values
    | [] => rfl
    | value :: rest => by
        simp [InputValue.canonicalValues, resolvedInputValuesCost,
          resolvedInputValueCost_canonical schema model false coordinate definition value,
          resolvedInputValuesCost_canonical schema model coordinate definition rest]

  private theorem resolvedInputObjectFieldsCost_canonical
      (schema : Schema) (model : CostModel) (inputObject : InputObjectType)
      : ∀ fields,
          resolvedInputObjectFieldsCost schema model inputObject
            (InputValue.canonicalObjectFields fields)
          = resolvedInputObjectFieldsCost schema model inputObject fields
    | [] => rfl
    | (fieldName, value) :: rest => by
        simp only [InputValue.canonicalObjectFields, resolvedInputObjectFieldsCost]
        cases hlookup : Schema.lookupArgumentDefinition inputObject.inputFields fieldName with
        | none =>
            simp [resolvedInputObjectFieldsCost_canonical schema model inputObject rest]
        | some fieldDefinition =>
            simp [resolvedInputValueCost_canonical schema model true
                (.inputFieldDefinition inputObject.name fieldName) fieldDefinition value,
              resolvedInputObjectFieldsCost_canonical schema model inputObject rest]
end

private theorem inputValueCost_eq_of_equivalent
    (schema : Schema) (model : CostModel) (coordinate : CostCoordinate)
    (definition : InputValueDefinition) {left right : InputValue}
    (hequivalent : left.equivalent right)
    : inputValueCost schema model coordinate definition left
      = inputValueCost schema model coordinate definition right := by
  unfold inputValueCost
  calc
    resolvedInputValueCost schema model true coordinate definition left
        = resolvedInputValueCost schema model true coordinate definition left.canonical :=
      (resolvedInputValueCost_canonical schema model true coordinate definition left).symm
    _ = resolvedInputValueCost schema model true coordinate definition
          right.canonical := by
      rw [inputValue_canonical_eq_of_equivalent hequivalent]
    _ = resolvedInputValueCost schema model true coordinate definition right :=
      resolvedInputValueCost_canonical schema model true coordinate definition right

private theorem inferListSize_eq_of_equivalent {left right : InputValue}
    (hequivalent : left.equivalent right)
    : inferListSize? left = inferListSize? right := by
  have hcanonical := inputValue_canonical_eq_of_equivalent hequivalent
  cases left <;> cases right <;>
    simp [InputValue.canonical] at hcanonical ⊢
  all_goals subst_vars <;> rfl

private def listsRelatedAsSets (relation : alpha -> alpha -> Prop)
    (left right : List alpha)
    : Prop :=
  (∀ value, value ∈ left -> ∃ other, other ∈ right ∧ relation value other)
  ∧ (∀ value, value ∈ right -> ∃ other, other ∈ left ∧ relation other value)

private theorem listFilterMap_mem_iff_of_related
    {alpha beta : Type} (relation : alpha -> alpha -> Prop)
    (project : alpha -> Option beta)
    (hproject : ∀ {left right}, relation left right -> project left = project right)
    {left right : List alpha} (hrelated : listsRelatedAsSets relation left right)
    (result : beta)
    : result ∈ left.filterMap project ↔ result ∈ right.filterMap project := by
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨value, hvalue, hvalueProject⟩
    rcases hrelated.1 value hvalue with ⟨other, hother, hrelation⟩
    exact ⟨other, hother, (hproject hrelation).symm.trans hvalueProject⟩
  · rintro ⟨value, hvalue, hvalueProject⟩
    rcases hrelated.2 value hvalue with ⟨other, hother, hrelation⟩
    exact ⟨other, hother, (hproject hrelation).trans hvalueProject⟩

private theorem listMap_mem_iff_of_related
    {alpha beta : Type} (relation : alpha -> alpha -> Prop)
    (project : alpha -> beta)
    (hproject : ∀ {left right}, relation left right -> project left = project right)
    {left right : List alpha} (hrelated : listsRelatedAsSets relation left right)
    (result : beta)
    : result ∈ left.map project ↔ result ∈ right.map project := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨value, hvalue, hvalueProject⟩
    rcases hrelated.1 value hvalue with ⟨other, hother, hrelation⟩
    exact ⟨other, hother, (hproject hrelation).symm.trans hvalueProject⟩
  · rintro ⟨value, hvalue, hvalueProject⟩
    rcases hrelated.2 value hvalue with ⟨other, hother, hrelation⟩
    exact ⟨other, hother, (hproject hrelation).trans hvalueProject⟩

private theorem listMax_eq_of_mem_iff
    {alpha : Type} [Max alpha] [LE alpha] [Std.IsLinearOrder alpha]
    [Std.LawfulOrderMax alpha]
    {left right : List alpha} (hmem : ∀ value, value ∈ left ↔ value ∈ right)
    : left.max? = right.max? := by
  cases hleft : left.max? with
  | none =>
      have hleftNil := List.max?_eq_none_iff.mp hleft
      have hrightNil : right = [] := by
        cases right with
        | nil => rfl
        | cons value rest =>
            have : value ∈ left := (hmem value).mpr (by simp)
            simp [hleftNil] at this
      simp [hrightNil]
  | some maximum =>
      rw [List.max?_eq_some_iff] at hleft
      symm
      apply List.max?_eq_some_iff.mpr
      exact ⟨(hmem maximum).mp hleft.1,
        fun value hvalue => hleft.2 value ((hmem value).mpr hvalue)⟩

private theorem slicingArgumentSize_eq_of_argumentValues
    {left right : List Argument}
    (hvalues
      : ∀ argumentName,
          listsRelatedAsSets InputValue.equivalent
            (argumentValues left argumentName) (argumentValues right argumentName))
    (argumentName : Name)
    : slicingArgumentSize? left argumentName
      = slicingArgumentSize? right argumentName := by
  unfold slicingArgumentSize?
  apply listMax_eq_of_mem_iff
  exact listFilterMap_mem_iff_of_related InputValue.equivalent inferListSize?
    inferListSize_eq_of_equivalent (hvalues argumentName)

private theorem expectedSize_eq_of_argumentValues
    (listSize : ListSize)
    {left right : List Argument}
    (hvalues
      : ∀ argumentName,
          listsRelatedAsSets InputValue.equivalent
            (argumentValues left argumentName) (argumentValues right argumentName))
    : Internal.expectedSize? listSize left = Internal.expectedSize? listSize right := by
  have hslicing :
      listSize.slicingArguments.filterMap
          (slicingArgumentSize? left)
        = listSize.slicingArguments.filterMap
          (slicingArgumentSize? right) := by
    apply congrArg
      (fun project : Name -> Option Nat =>
        listSize.slicingArguments.filterMap project)
    funext argumentName
    exact slicingArgumentSize_eq_of_argumentValues hvalues argumentName
  unfold Internal.expectedSize?
  rw [hslicing]

private theorem argumentsCost_eq_of_argumentValues
    (schema : Schema) (model : CostModel)
    (field : FieldCoordinate)
    (definitions : List InputValueDefinition) {left right : List Argument}
    (hvalues
      : ∀ argumentName,
          listsRelatedAsSets InputValue.equivalent
            (argumentValues left argumentName) (argumentValues right argumentName))
    : argumentsCost schema model field definitions left
      = argumentsCost schema model field definitions right := by
  unfold argumentsCost
  apply congrArg
    (fun step : Int -> InputValueDefinition -> Int => definitions.foldl step 0)
  funext cost definition
  have hmaximum :
      ((argumentValues left definition.name).map
            fun value =>
              inputValueCost schema model
                (.argumentDefinition field definition.name) definition value).max?
        = ((argumentValues right definition.name).map
            fun value =>
              inputValueCost schema model
                (.argumentDefinition field definition.name) definition value).max? := by
    apply listMax_eq_of_mem_iff
    exact listMap_mem_iff_of_related InputValue.equivalent
      (fun value =>
        inputValueCost schema model
          (.argumentDefinition field definition.name) definition value)
      (inputValueCost_eq_of_equivalent schema model
        (.argumentDefinition field definition.name) definition)
      (hvalues definition.name)
  dsimp only
  rw [hmaximum]

private theorem argumentValues_related_of_argumentsEquivalent
    {left right : List Argument}
    (hequivalent : Argument.argumentsEquivalent left right)
    (argumentName : Name)
    : listsRelatedAsSets InputValue.equivalent
        (argumentValues left argumentName) (argumentValues right argumentName) := by
  constructor
  · intro value hvalue
    rcases List.mem_filterMap.mp hvalue with ⟨leftArgument, hleft, hproject⟩
    rcases hequivalent.1 leftArgument hleft with
      ⟨rightArgument, hright, hargument⟩
    rcases leftArgument with ⟨leftName, leftValue⟩
    rcases rightArgument with ⟨rightName, rightValue⟩
    rcases hargument with ⟨hname, hequivalentValue⟩
    change leftName = rightName at hname
    subst rightName
    change leftValue.equivalent rightValue at hequivalentValue
    by_cases hselected : leftName == argumentName
    · simp [hselected] at hproject
      subst value
      exact ⟨rightValue,
        List.mem_filterMap.mpr ⟨{ name := leftName, value := rightValue }, hright, by
          simp [hselected]⟩,
        hequivalentValue⟩
    · simp [hselected] at hproject
  · intro value hvalue
    rcases List.mem_filterMap.mp hvalue with ⟨rightArgument, hright, hproject⟩
    rcases hequivalent.2 rightArgument hright with
      ⟨leftArgument, hleft, hargument⟩
    rcases leftArgument with ⟨leftName, leftValue⟩
    rcases rightArgument with ⟨rightName, rightValue⟩
    rcases hargument with ⟨hname, hequivalentValue⟩
    change leftName = rightName at hname
    subst rightName
    change leftValue.equivalent rightValue at hequivalentValue
    by_cases hselected : leftName == argumentName
    · simp [hselected] at hproject
      subst value
      exact ⟨leftValue,
        List.mem_filterMap.mpr ⟨{ name := leftName, value := leftValue }, hleft, by
          simp [hselected]⟩,
        hequivalentValue⟩
    · simp [hselected] at hproject

private theorem expectedSize_eq_of_argumentsEquivalent
    (listSize : ListSize)
    {left right : List Argument}
    (hequivalent : Argument.argumentsEquivalent left right)
    : Internal.expectedSize? listSize left = Internal.expectedSize? listSize right := by
  apply expectedSize_eq_of_argumentValues
  exact argumentValues_related_of_argumentsEquivalent hequivalent

private theorem argumentsCost_eq_of_argumentsEquivalent
    (schema : Schema) (model : CostModel)
    (field : FieldCoordinate)
    (definitions : List InputValueDefinition) {left right : List Argument}
    (hequivalent : Argument.argumentsEquivalent left right)
    : argumentsCost schema model field definitions left
      = argumentsCost schema model field definitions right := by
  apply argumentsCost_eq_of_argumentValues
  exact argumentValues_related_of_argumentsEquivalent hequivalent

private theorem expectedListSize_eq_of_argumentsEquivalent
    (model : CostModel) (coordinate : FieldCoordinate)
    {left right : List Argument}
    (hequivalent : Argument.argumentsEquivalent left right)
    : expectedListSize? model coordinate left
      = expectedListSize? model coordinate right := by
  unfold expectedListSize?
  cases hlistSize : model.listSize coordinate with
  | none => rfl
  | some listSize =>
      simp only [Option.bind_some]
      exact expectedSize_eq_of_argumentsEquivalent listSize hequivalent

private theorem fieldCallWeight_eq_of_argumentsEquivalent
    (schema : Schema) (model : CostModel)
    (coordinate : FieldCoordinate)
    (definition : FieldDefinition) {left right : List Argument}
    (hequivalent : Argument.argumentsEquivalent left right)
    : fieldCallWeight schema model coordinate definition left
      = fieldCallWeight schema model coordinate definition right := by
  unfold fieldCallWeight
  rw [argumentsCost_eq_of_argumentsEquivalent schema model coordinate
    definition.arguments hequivalent]

private theorem fieldUseCostAtParentType_eq_of_argumentsEquivalent
    (schema : Schema) (model : CostModel)
    (parentType : Name)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) {left right : List Argument}
    (hequivalent : Argument.argumentsEquivalent left right)
    : fieldUseCostAtParentType schema model parentType childSummary
        inheritedSizedFields fieldName left
      = fieldUseCostAtParentType schema model parentType childSummary
          inheritedSizedFields fieldName right := by
  unfold fieldUseCostAtParentType
  cases hlookup : schema.lookupField parentType fieldName with
  | none => rfl
  | some definition =>
      simp only
      have hexpected := expectedListSize_eq_of_argumentsEquivalent model
        (fieldCoordinate parentType fieldName) hequivalent
      have hweight := fieldCallWeight_eq_of_argumentsEquivalent schema model
        (fieldCoordinate parentType fieldName) definition hequivalent
      rw [hexpected]
      unfold fieldCallCost
      rw [hweight]

/-- Field-use costs agree when the two argument coercions are equivalent, even under
different variable values and argument syntax. -/
theorem fieldUseCostAtParentTypeWithVariables_eq_of_coercionEquivalent
    (schema : Schema) (model : CostModel)
    (leftValues rightValues : Execution.VariableValues) (parentType : Name)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) {left right : List Argument}
    (hcoercion
      : ∀ definition,
          schema.lookupField parentType fieldName = some definition
          -> Execution.ArgumentCoercionResult.equivalent
              (Execution.coerceArgumentValues schema leftValues definition.arguments left)
              (Execution.coerceArgumentValues schema rightValues definition.arguments
                right))
    : fieldUseCostAtParentTypeWithVariables schema model leftValues parentType
        childSummary inheritedSizedFields fieldName left
      = fieldUseCostAtParentTypeWithVariables schema model rightValues parentType
          childSummary inheritedSizedFields fieldName right := by
  unfold fieldUseCostAtParentTypeWithVariables
  cases hlookup : schema.lookupField parentType fieldName with
  | none => rfl
  | some definition =>
      have hcoercion := hcoercion definition hlookup
      have harguments
          : Argument.argumentsEquivalent
              (argumentCoercionResultArguments
                (Execution.coerceArgumentValues schema leftValues definition.arguments
                  left))
              (argumentCoercionResultArguments
                (Execution.coerceArgumentValues schema rightValues definition.arguments
                  right)) := by
        cases hleft
              : Execution.coerceArgumentValues schema leftValues
                  definition.arguments left with
        | error =>
            cases hright'
                  : Execution.coerceArgumentValues schema rightValues
                      definition.arguments right with
            | error =>
                simp [argumentCoercionResultArguments, Argument.argumentsEquivalent]
            | success rightArguments =>
                simp [hleft, hright', Execution.ArgumentCoercionResult.equivalent]
                  at hcoercion
        | success leftArguments =>
            cases hright'
                  : Execution.coerceArgumentValues schema rightValues
                      definition.arguments right with
            | error =>
                simp [hleft, hright', Execution.ArgumentCoercionResult.equivalent]
                  at hcoercion
            | success rightArguments =>
                have hcoerced : Execution.CoercedArgument.argumentsEquivalent
                    leftArguments rightArguments := by
                  simpa [hleft, hright', Execution.ArgumentCoercionResult.equivalent]
                    using hcoercion
                simp only [argumentCoercionResultArguments]
                constructor
                · intro argument hargument
                  rcases List.mem_map.mp hargument with
                    ⟨leftArgument, hleftMem, rfl⟩
                  rcases hcoerced.1 leftArgument hleftMem with
                    ⟨rightArgument, hrightMem, hequivalent⟩
                  exact ⟨rightArgument.toArgument,
                    List.mem_map.mpr ⟨rightArgument, hrightMem, rfl⟩, hequivalent⟩
                · intro argument hargument
                  rcases List.mem_map.mp hargument with
                    ⟨rightArgument, hrightMem, rfl⟩
                  rcases hcoerced.2 rightArgument hrightMem with
                    ⟨leftArgument, hleftMem, hequivalent⟩
                  exact ⟨leftArgument.toArgument,
                    List.mem_map.mpr ⟨leftArgument, hleftMem, rfl⟩, hequivalent⟩
      exact fieldUseCostAtParentType_eq_of_argumentsEquivalent schema model parentType
        childSummary inheritedSizedFields fieldName harguments

private theorem fieldUseCostAtParentTypeWithVariables_eq_of_argumentsEquivalent
    (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (parentType : Name)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) {left right : List Argument}
    (hright : (right.map Argument.name).Nodup)
    (hequivalent : Argument.argumentsEquivalent left right)
    : fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
        childSummary inheritedSizedFields fieldName left
      = fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
          childSummary inheritedSizedFields fieldName right :=
  fieldUseCostAtParentTypeWithVariables_eq_of_coercionEquivalent schema model
    variableValues variableValues parentType childSummary inheritedSizedFields fieldName
    fun definition _hlookup =>
      Execution.coerceArgumentValues_equivalent_of_equivalent_rightNodup schema
        variableValues definition.arguments hright hequivalent

-----------------------------------------------------------------------------------------
-- Concrete observations and their relation to per-type summaries
-----------------------------------------------------------------------------------------

/-- A concrete observation is within a per-type summary at every runtime type that all of
its directly folded fields share. A closed observation has no such fields, so it is
within the summary at every runtime type. -/
def ResponseObservationBound (concrete : ResponseObservation) (abstract : Summary)
    : Prop :=
  ∀ sizedFields runtimeType,
    (∀ parentType, parentType ∈ concrete.parentTypes -> parentType = runtimeType)
    -> concrete.admissible sizedFields
    -> concrete.cost sizedFields ≤ (abstract sizedFields runtimeType).toCost

theorem empty_bound
    : ResponseObservationBound .empty (fun _sizedFields _runtimeType => .zero) := by
  intro _sizedFields _runtimeType _hparents _hadmissible
  exact actualCost_le_refl .zero

theorem combine_bound
    {concreteLeft concreteRight : ResponseObservation}
    {abstractLeft abstractRight : Summary}
    (hleft : ResponseObservationBound concreteLeft abstractLeft)
    (hright : ResponseObservationBound concreteRight abstractRight)
    : ResponseObservationBound
        (concreteLeft.combine concreteRight)
        (fun sizedFields runtimeType =>
          Bound.add (abstractLeft sizedFields runtimeType)
            (abstractRight sizedFields runtimeType)) := by
  intro sizedFields runtimeType hparents hadmissible
  rw [bound_toCost_add]
  exact actualCost_add_le_add
    (hleft sizedFields runtimeType
      (fun parentType hparent =>
        hparents parentType (List.mem_append_left _ hparent))
      hadmissible.1)
    (hright sizedFields runtimeType
      (fun parentType hparent =>
        hparents parentType (List.mem_append_right _ hparent))
      hadmissible.2)

theorem concreteAlgebra_lawful (schema : Schema) (model : CostModel)
    : (concreteAlgebra schema model).Lawful := by
  constructor
  · intro left middle right
    cases left
    cases middle
    cases right
    simp [concreteAlgebra, ResponseObservation.combine, Cost.add, Int.add_assoc,
      Nat.add_assoc, and_assoc]
  · intro value
    cases value
    simp [concreteAlgebra, ResponseObservation.empty, ResponseObservation.combine,
      actualCost_zero_add]
  · intro value
    cases value
    simp [concreteAlgebra, ResponseObservation.empty, ResponseObservation.combine,
      actualCost_add_zero]

-- Folding one returned value closes every object it contains.
mutual
  private theorem foldAnnotatedResponseValue_parentTypes
      (schema : Schema) (model : CostModel) (value : AnnotatedResponseValue)
      : (foldAnnotatedResponseValue (concreteAlgebra schema model) value).parentTypes
        = [] := by
    cases value with
    | null =>
        simp [foldAnnotatedResponseValue, concreteAlgebra, ResponseObservation.empty]
    | scalar _value =>
        simp [foldAnnotatedResponseValue, concreteAlgebra, ResponseObservation.empty]
    | object _runtimeType _fields =>
        simp [foldAnnotatedResponseValue, concreteAlgebra, ResponseObservation.close]
    | list values =>
        simpa [foldAnnotatedResponseValue]
          using foldAnnotatedResponseValues_parentTypes schema model values

  private theorem foldAnnotatedResponseValues_parentTypes
      (schema : Schema) (model : CostModel) (values : List AnnotatedResponseValue)
      : (foldAnnotatedResponseValues (concreteAlgebra schema model) values).parentTypes
        = [] := by
    cases values with
    | nil =>
        simp [foldAnnotatedResponseValues, concreteAlgebra, ResponseObservation.empty]
    | cons value rest =>
        have hvalue := foldAnnotatedResponseValue_parentTypes schema model value
        have hrest := foldAnnotatedResponseValues_parentTypes schema model rest
        simp only [foldAnnotatedResponseValues]
        change (foldAnnotatedResponseValue (concreteAlgebra schema model)
                  value).parentTypes
                ++ (foldAnnotatedResponseValues (concreteAlgebra schema model)
                      rest).parentTypes
        = []
        rw [hvalue, hrest]
        rfl
end

private theorem foldAnnotatedResponseFields_parentTypes
    (schema : Schema) (model : CostModel) (fields : List AnnotatedResponseField)
    : (foldAnnotatedResponseFields (concreteAlgebra schema model) fields).parentTypes
      = fields.map fun field => field.provenance.parentType := by
  induction fields with
  | nil =>
      simp [foldAnnotatedResponseFields, concreteAlgebra, ResponseObservation.empty]
  | cons field rest ih =>
      cases field with
      | resolved responseName provenance value =>
          simp only [foldAnnotatedResponseFields]
          change [provenance.parentType]
              ++ (foldAnnotatedResponseFields (concreteAlgebra schema model)
                rest).parentTypes
            = _
          rw [ih]
          rfl

private theorem closed_bound_apply {concrete : ResponseObservation} {abstract : Summary}
    (hbound : ResponseObservationBound concrete abstract)
    (hclosed : concrete.parentTypes = [])
    (sizedFields : List SizedField) (runtimeType : Name)
    (hadmissible : concrete.admissible sizedFields)
    : concrete.cost sizedFields ≤ (abstract sizedFields runtimeType).toCost :=
  hbound sizedFields runtimeType
    (by
      intro parentType hparent
      simp [hclosed] at hparent)
    hadmissible

private theorem object_bound (schema : Schema) (model : CostModel)
    (runtimeType : Name) (fields : List AnnotatedResponseField) (abstract : Summary)
    (hparents : ∀ field, field ∈ fields -> field.provenance.parentType = runtimeType)
    (hfields
      : ResponseObservationBound
          (foldAnnotatedResponseFields (concreteAlgebra schema model) fields) abstract)
    : ResponseObservationBound
        ((foldAnnotatedResponseFields (concreteAlgebra schema model) fields).close)
        (fun sizedFields _parentType => abstract sizedFields runtimeType) := by
  intro sizedFields _parentType _hparents hadmissible
  apply hfields sizedFields runtimeType _ hadmissible
  intro parentType hparent
  rw [foldAnnotatedResponseFields_parentTypes] at hparent
  rcases List.mem_map.mp hparent with ⟨field, hfield, rfl⟩
  exact hparents field hfield

-----------------------------------------------------------------------------------------
-- Maxima over possible types
-----------------------------------------------------------------------------------------

private theorem int_foldl_max_ge_init {α : Type} (project : α -> Int)
    (values : List α) (initial : Int)
    : initial
      ≤ values.foldl (fun maximum value => max maximum (project value)) initial := by
  induction values generalizing initial with
  | nil => exact Int.le_refl _
  | cons first rest ih => exact Int.le_trans (Int.le_max_left _ _) (ih _)

private theorem int_foldl_max_ge_of_mem {α : Type} (project : α -> Int)
    (values : List α) (initial : Int) {value : α} (hvalue : value ∈ values)
    : project value
      ≤ values.foldl (fun maximum value => max maximum (project value)) initial := by
  induction values generalizing initial with
  | nil => simp at hvalue
  | cons first rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hvalue with heq | hrest
      · subst heq
        exact Int.le_trans (Int.le_max_right _ _) (int_foldl_max_ge_init project rest _)
      · exact ih _ hrest

private theorem int_foldl_max_le {α : Type} (project : α -> Int)
    (values : List α) (initial upper : Int)
    (hinitial : initial ≤ upper)
    (hproject : ∀ value, value ∈ values -> project value ≤ upper)
    : values.foldl (fun maximum value => max maximum (project value)) initial
      ≤ upper := by
  induction values generalizing initial with
  | nil => exact hinitial
  | cons first rest ih =>
      exact ih _ (Int.max_le.mpr ⟨hinitial, hproject first (by simp)⟩)
        (fun value hvalue => hproject value (by simp [hvalue]))

private theorem int_foldl_max_attains {α : Type} (project : α -> Int)
    (values : List α) (initial : Int)
    : values.foldl (fun maximum value => max maximum (project value)) initial = initial
      ∨ ∃ value,
          value ∈ values
          ∧ values.foldl (fun maximum value => max maximum (project value)) initial
            = project value := by
  induction values generalizing initial with
  | nil => exact Or.inl rfl
  | cons first rest ih =>
      rw [List.foldl_cons]
      rcases ih (max initial (project first)) with heq | ⟨value, hvalue, heq⟩
      · rw [heq]
        by_cases hle : initial ≤ project first
        · exact Or.inr ⟨first, by simp, Int.max_eq_right hle⟩
        · exact Or.inl (Int.max_eq_left (Int.le_of_lt (Int.lt_of_not_ge hle)))
      · exact Or.inr ⟨value, by simp [hvalue], heq⟩

private theorem nat_foldl_max_ge_init {α : Type} (project : α -> Nat)
    (values : List α) (initial : Nat)
    : initial
      ≤ values.foldl (fun maximum value => max maximum (project value)) initial := by
  induction values generalizing initial with
  | nil => exact Nat.le_refl _
  | cons first rest ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem nat_foldl_max_ge_of_mem {α : Type} (project : α -> Nat)
    (values : List α) (initial : Nat) {value : α} (hvalue : value ∈ values)
    : project value
      ≤ values.foldl (fun maximum value => max maximum (project value)) initial := by
  induction values generalizing initial with
  | nil => simp at hvalue
  | cons first rest ih =>
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hvalue with heq | hrest
      · subst heq
        exact Nat.le_trans (Nat.le_max_right _ _) (nat_foldl_max_ge_init project rest _)
      · exact ih _ hrest

private theorem nat_foldl_max_le {α : Type} (project : α -> Nat)
    (values : List α) (initial upper : Nat)
    (hinitial : initial ≤ upper)
    (hproject : ∀ value, value ∈ values -> project value ≤ upper)
    : values.foldl (fun maximum value => max maximum (project value)) initial
      ≤ upper := by
  induction values generalizing initial with
  | nil => exact hinitial
  | cons first rest ih =>
      exact ih _ (Nat.max_le.mpr ⟨hinitial, hproject first (by simp)⟩)
        (fun value hvalue => hproject value (by simp [hvalue]))

private theorem nat_foldl_max_attains {α : Type} (project : α -> Nat)
    (values : List α) (initial : Nat)
    : values.foldl (fun maximum value => max maximum (project value)) initial = initial
      ∨ ∃ value,
          value ∈ values
          ∧ values.foldl (fun maximum value => max maximum (project value)) initial
            = project value := by
  induction values generalizing initial with
  | nil => exact Or.inl rfl
  | cons first rest ih =>
      rw [List.foldl_cons]
      rcases ih (max initial (project first)) with heq | ⟨value, hvalue, heq⟩
      · rw [heq]
        by_cases hle : initial ≤ project first
        · exact Or.inr ⟨first, by simp, Nat.max_eq_right hle⟩
        · exact Or.inl (Nat.max_eq_left (Nat.le_of_not_ge hle))
      · exact Or.inr ⟨value, by simp [hvalue], heq⟩

-- The type and field components of `returnedValueBound` are two independent maxima.
private def returnedTypeCost (schema : Schema) (model : CostModel) (outputType : TypeRef)
    (childCost : Name -> Bound)
    : Int :=
  (schema.getPossibleTypes outputType.namedType).foldl
    (fun maximum runtimeType =>
      max maximum
        (objectTypeCost model runtimeType + Int.ofNat (childCost runtimeType).typeCost))
    (outputTypeCost schema model outputType)

private def returnedFieldCost (schema : Schema) (outputType : TypeRef)
    (childCost : Name -> Bound)
    : Nat :=
  (schema.getPossibleTypes outputType.namedType).foldl
    (fun maximum runtimeType => max maximum (childCost runtimeType).fieldCost)
    0

private theorem foldl_cost_projections {α : Type} (step : Cost -> α -> Cost)
    (typeStep : Int -> α -> Int) (fieldStep : Nat -> α -> Nat)
    (htype
      : ∀ accumulator value,
          (step accumulator value).typeCost = typeStep accumulator.typeCost value)
    (hfield
      : ∀ accumulator value,
          (step accumulator value).fieldCost = fieldStep accumulator.fieldCost value)
    (values : List α) (accumulator : Cost)
    : (values.foldl step accumulator).typeCost
        = values.foldl typeStep accumulator.typeCost
      ∧ (values.foldl step accumulator).fieldCost
        = values.foldl fieldStep accumulator.fieldCost := by
  induction values generalizing accumulator with
  | nil => exact ⟨rfl, rfl⟩
  | cons value rest ih =>
      simp only [List.foldl_cons]
      rw [← htype accumulator value, ← hfield accumulator value]
      exact ih (step accumulator value)

private theorem possibleTypesAndCost_eq (schema : Schema) (model : CostModel)
    (typeName : Name)
    : possibleTypesAndCost schema model typeName
      = (schema.getPossibleTypes typeName, namedTypeCost schema model typeName) := by
  unfold possibleTypesAndCost namedTypeCost Schema.getPossibleTypes
  cases hlookup : schema.lookupType typeName with
  | none => rfl
  | some typeDefinition =>
      cases typeDefinition <;> simp [objectTypeCost, defaultTypeCost]
      all_goals (cases model.cost (.typeDefinition typeName) <;> rfl)

-- The single-lookup returned-value bound is the fold over possible types seeded with the
-- declared output type's weight.
private theorem returnedValueBound_eq (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound)
    : returnedValueBound schema model outputType childCost
      = (schema.getPossibleTypes outputType.namedType).foldl
          (fun bound runtimeType =>
            let child := childCost runtimeType
            {
              typeCost :=
                max bound.typeCost
                  (objectTypeCost model runtimeType + Int.ofNat child.typeCost)
              fieldCost := max bound.fieldCost child.fieldCost
            })
          { typeCost := outputTypeCost schema model outputType, fieldCost := 0 } := by
  unfold returnedValueBound
  rw [possibleTypesAndCost_eq]
  rfl

private theorem returnedValueBound_typeCost (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound)
    : (returnedValueBound schema model outputType childCost).typeCost
      = returnedTypeCost schema model outputType childCost := by
  rw [returnedValueBound_eq]
  exact (foldl_cost_projections _ _
    (fun maximum runtimeType => max maximum (childCost runtimeType).fieldCost)
    (fun _accumulator _value => rfl) (fun _accumulator _value => rfl) _ _).1

private theorem returnedValueBound_fieldCost (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound)
    : (returnedValueBound schema model outputType childCost).fieldCost
      = returnedFieldCost schema outputType childCost := by
  rw [returnedValueBound_eq]
  exact (foldl_cost_projections _
    (fun maximum runtimeType =>
      max maximum
        (objectTypeCost model runtimeType
          + Int.ofNat (childCost runtimeType).typeCost))
    _ (fun _accumulator _value => rfl) (fun _accumulator _value => rfl) _ _).2

private theorem outputTypeCost_le_returnedTypeCost (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound)
    : outputTypeCost schema model outputType
      ≤ returnedTypeCost schema model outputType childCost :=
  int_foldl_max_ge_init _ _ _

private theorem objectCost_le_returnedTypeCost (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound) {runtimeType : Name}
    (hruntimeType : runtimeType ∈ schema.getPossibleTypes outputType.namedType)
    : objectTypeCost model runtimeType + Int.ofNat (childCost runtimeType).typeCost
      ≤ returnedTypeCost schema model outputType childCost :=
  int_foldl_max_ge_of_mem
    (fun runtimeType =>
      objectTypeCost model runtimeType + Int.ofNat (childCost runtimeType).typeCost)
    _ _ hruntimeType

private theorem childFieldCost_le_returnedFieldCost (schema : Schema)
    (outputType : TypeRef) (childCost : Name -> Bound) {runtimeType : Name}
    (hruntimeType : runtimeType ∈ schema.getPossibleTypes outputType.namedType)
    : (childCost runtimeType).fieldCost ≤ returnedFieldCost schema outputType childCost :=
  nat_foldl_max_ge_of_mem (fun runtimeType => (childCost runtimeType).fieldCost) _ _
    hruntimeType

private theorem returnedTypeCost_le (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound) (upper : Int)
    (houtput : outputTypeCost schema model outputType ≤ upper)
    (hobject
      : ∀ runtimeType,
          runtimeType ∈ schema.getPossibleTypes outputType.namedType
          -> objectTypeCost model runtimeType + Int.ofNat (childCost runtimeType).typeCost
              ≤ upper)
    : returnedTypeCost schema model outputType childCost ≤ upper :=
  int_foldl_max_le _ _ _ _ houtput hobject

private theorem returnedFieldCost_le (schema : Schema)
    (outputType : TypeRef) (childCost : Name -> Bound) (upper : Nat)
    (hobject
      : ∀ runtimeType,
          runtimeType ∈ schema.getPossibleTypes outputType.namedType
          -> (childCost runtimeType).fieldCost ≤ upper)
    : returnedFieldCost schema outputType childCost ≤ upper :=
  nat_foldl_max_le _ _ _ _ (Nat.zero_le _) hobject

-- The returned-value maxima read the child bound only at the output's possible types.
private theorem returnedCost_mono_on (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (lower upper : Name -> Bound)
    (hle
      : ∀ runtimeType,
          runtimeType ∈ schema.getPossibleTypes outputType.namedType
          -> lower runtimeType ≤ upper runtimeType)
    : returnedTypeCost schema model outputType lower
        ≤ returnedTypeCost schema model outputType upper
      ∧ returnedFieldCost schema outputType lower
        ≤ returnedFieldCost schema outputType upper := by
  constructor
  · apply returnedTypeCost_le _ _ _ _ _ (outputTypeCost_le_returnedTypeCost _ _ _ _)
    intro runtimeType hruntimeType
    exact Int.le_trans
      (Int.add_le_add_left (Int.ofNat_le.mpr (hle runtimeType hruntimeType).1) _)
      (objectCost_le_returnedTypeCost _ _ _ _ hruntimeType)
  · apply returnedFieldCost_le
    intro runtimeType hruntimeType
    exact Nat.le_trans (hle runtimeType hruntimeType).2
      (childFieldCost_le_returnedFieldCost _ _ _ hruntimeType)

private theorem returnedCost_mono (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (lower upper : Name -> Bound)
    (hle : ∀ runtimeType, lower runtimeType ≤ upper runtimeType)
    : returnedTypeCost schema model outputType lower
        ≤ returnedTypeCost schema model outputType upper
      ∧ returnedFieldCost schema outputType lower
        ≤ returnedFieldCost schema outputType upper :=
  returnedCost_mono_on schema model outputType lower upper
    (fun runtimeType _hruntimeType => hle runtimeType)

private theorem returnedCost_join_le (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (left right : Name -> Bound)
    : returnedTypeCost schema model outputType
          (fun runtimeType => Bound.max (left runtimeType) (right runtimeType))
        ≤ max (returnedTypeCost schema model outputType left)
            (returnedTypeCost schema model outputType right)
      ∧ returnedFieldCost schema outputType
          (fun runtimeType => Bound.max (left runtimeType) (right runtimeType))
        ≤ max (returnedFieldCost schema outputType left)
            (returnedFieldCost schema outputType right) := by
  constructor
  · apply returnedTypeCost_le
    · exact Int.le_trans (outputTypeCost_le_returnedTypeCost _ _ _ left)
        (Int.le_max_left _ _)
    · intro runtimeType hruntimeType
      have hleft := objectCost_le_returnedTypeCost schema model outputType left hruntimeType
      have hright :=
        objectCost_le_returnedTypeCost schema model outputType right hruntimeType
      change objectTypeCost model runtimeType
          + Int.ofNat (max (left runtimeType).typeCost (right runtimeType).typeCost)
        ≤ _
      by_cases hle : (left runtimeType).typeCost ≤ (right runtimeType).typeCost
      · rw [Nat.max_eq_right hle]
        exact Int.le_trans hright (Int.le_max_right _ _)
      · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)]
        exact Int.le_trans hleft (Int.le_max_left _ _)
  · apply returnedFieldCost_le
    intro runtimeType hruntimeType
    have hleft := childFieldCost_le_returnedFieldCost schema outputType left hruntimeType
    have hright := childFieldCost_le_returnedFieldCost schema outputType right hruntimeType
    change max (left runtimeType).fieldCost (right runtimeType).fieldCost ≤ _
    exact Nat.max_le.mpr
      ⟨Nat.le_trans hleft (Nat.le_max_left _ _), Nat.le_trans hright (Nat.le_max_right _ _)⟩

private theorem returnedCost_combine_le (schema : Schema) (model : CostModel)
    (hnonnegative : TypeCostsNonnegative schema model)
    (outputType : TypeRef) (left right : Name -> Bound)
    : returnedTypeCost schema model outputType
          (fun runtimeType => Bound.add (left runtimeType) (right runtimeType))
        ≤ returnedTypeCost schema model outputType left
          + returnedTypeCost schema model outputType right
      ∧ returnedFieldCost schema outputType
          (fun runtimeType => Bound.add (left runtimeType) (right runtimeType))
        ≤ returnedFieldCost schema outputType left
          + returnedFieldCost schema outputType right := by
  have houtput : 0 ≤ outputTypeCost schema model outputType :=
    (hnonnegative outputType.namedType).1
  have hleftOutput := outputTypeCost_le_returnedTypeCost schema model outputType left
  have hrightOutput := outputTypeCost_le_returnedTypeCost schema model outputType right
  constructor
  · apply returnedTypeCost_le
    · omega
    · intro runtimeType hruntimeType
      have hleft := objectCost_le_returnedTypeCost schema model outputType left hruntimeType
      have hright :=
        objectCost_le_returnedTypeCost schema model outputType right hruntimeType
      have hweight := (hnonnegative runtimeType).2
      change objectTypeCost model runtimeType
          + Int.ofNat ((left runtimeType).typeCost + (right runtimeType).typeCost)
        ≤ _
      have hcast : Int.ofNat ((left runtimeType).typeCost + (right runtimeType).typeCost)
          = Int.ofNat (left runtimeType).typeCost + Int.ofNat (right runtimeType).typeCost :=
        Int.natCast_add _ _
      rw [hcast]
      omega
  · apply returnedFieldCost_le
    intro runtimeType hruntimeType
    have hleft := childFieldCost_le_returnedFieldCost schema outputType left hruntimeType
    have hright := childFieldCost_le_returnedFieldCost schema outputType right hruntimeType
    change (left runtimeType).fieldCost + (right runtimeType).fieldCost ≤ _
    omega

private theorem returnedCost_attains (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound)
    : (returnedTypeCost schema model outputType childCost
          = outputTypeCost schema model outputType
        ∨ ∃ runtimeType,
            runtimeType ∈ schema.getPossibleTypes outputType.namedType
            ∧ returnedTypeCost schema model outputType childCost
              = objectTypeCost model runtimeType
                + Int.ofNat (childCost runtimeType).typeCost)
      ∧ (returnedFieldCost schema outputType childCost = 0
          ∨ ∃ runtimeType,
              runtimeType ∈ schema.getPossibleTypes outputType.namedType
              ∧ returnedFieldCost schema outputType childCost
                = (childCost runtimeType).fieldCost) :=
  ⟨int_foldl_max_attains _ _ _, nat_foldl_max_attains _ _ _⟩

-----------------------------------------------------------------------------------------
-- Field transfers
-----------------------------------------------------------------------------------------

private def transferBound (instanceCount callCost : Nat) (returned : Cost) : Bound :=
  {
    typeCost := (Int.ofNat instanceCount * returned.typeCost).toNat
    fieldCost := callCost + instanceCount * returned.fieldCost
  }

private theorem transferBound_mono (instanceCount callCost : Nat) {lower upper : Cost}
    (htype : lower.typeCost ≤ upper.typeCost) (hfield : lower.fieldCost ≤ upper.fieldCost)
    : transferBound instanceCount callCost lower
      ≤ transferBound instanceCount callCost upper :=
  ⟨
    Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_left htype (Int.natCast_nonneg _)),
    Nat.add_le_add_left (Nat.mul_le_mul_left _ hfield) _
  ⟩

private theorem transferBound_join_le (instanceCount callCost : Nat)
    {returned left right : Cost}
    (htype : returned.typeCost ≤ max left.typeCost right.typeCost)
    (hfield : returned.fieldCost ≤ max left.fieldCost right.fieldCost)
    : transferBound instanceCount callCost returned
      ≤ Bound.max (transferBound instanceCount callCost left)
          (transferBound instanceCount callCost right) := by
  constructor
  · change (Int.ofNat instanceCount * returned.typeCost).toNat
      ≤ max (Int.ofNat instanceCount * left.typeCost).toNat
          (Int.ofNat instanceCount * right.typeCost).toNat
    by_cases hle : left.typeCost ≤ right.typeCost
    · rw [Int.max_eq_right hle] at htype
      exact Nat.le_trans
        (Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_left htype (Int.natCast_nonneg _)))
        (Nat.le_max_right _ _)
    · rw [Int.max_eq_left (Int.le_of_lt (Int.lt_of_not_ge hle))] at htype
      exact Nat.le_trans
        (Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_left htype (Int.natCast_nonneg _)))
        (Nat.le_max_left _ _)
  · change callCost + instanceCount * returned.fieldCost
      ≤ max (callCost + instanceCount * left.fieldCost)
          (callCost + instanceCount * right.fieldCost)
    by_cases hle : left.fieldCost ≤ right.fieldCost
    · rw [Nat.max_eq_right hle] at hfield
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hfield) _)
        (Nat.le_max_right _ _)
    · rw [Nat.max_eq_left (Nat.le_of_not_ge hle)] at hfield
      exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hfield) _)
        (Nat.le_max_left _ _)

private theorem transferBound_combine_le (instanceCount callCost : Nat)
    {returned left right : Cost}
    (hleftType : 0 ≤ left.typeCost) (hrightType : 0 ≤ right.typeCost)
    (htype : returned.typeCost ≤ left.typeCost + right.typeCost)
    (hfield : returned.fieldCost ≤ left.fieldCost + right.fieldCost)
    : transferBound instanceCount callCost returned
      ≤ Bound.add (transferBound instanceCount callCost left)
          (transferBound instanceCount callCost right) := by
  have hcount : 0 ≤ Int.ofNat instanceCount := Int.natCast_nonneg _
  constructor
  · change (Int.ofNat instanceCount * returned.typeCost).toNat
      ≤ (Int.ofNat instanceCount * left.typeCost).toNat
        + (Int.ofNat instanceCount * right.typeCost).toNat
    have hscaled := Int.mul_le_mul_of_nonneg_left htype hcount
    rw [Int.mul_add] at hscaled
    rw [← Int.toNat_add (Int.mul_nonneg hcount hleftType)
      (Int.mul_nonneg hcount hrightType)]
    exact Int.toNat_le_toNat hscaled
  · change callCost + instanceCount * returned.fieldCost
      ≤ (callCost + instanceCount * left.fieldCost)
        + (callCost + instanceCount * right.fieldCost)
    have hscaled := Nat.mul_le_mul_left instanceCount hfield
    rw [Nat.mul_add] at hscaled
    omega

private theorem fieldUseCostAtParentTypeWithVariables_shape
    (schema : Schema) (model : CostModel) (variableValues : Execution.VariableValues)
    (parentType : Name) (inheritedSizedFields : List SizedField)
    (fieldName : Name) (arguments : List Argument)
    : (∀ childSummary,
        fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
          childSummary inheritedSizedFields fieldName arguments
        = .zero)
      ∨ ∃ (outputType : TypeRef) (childContext : List SizedField)
          (instanceCount callCost : Nat),
          ∀ childSummary,
            fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
              childSummary inheritedSizedFields fieldName arguments
            = transferBound instanceCount callCost
                (returnedValueBound schema model outputType
                  (childSummary childContext)) := by
  unfold fieldUseCostAtParentTypeWithVariables
  cases hlookup : schema.lookupField parentType fieldName with
  | none => exact Or.inl (fun _childSummary => rfl)
  | some definition =>
      let coordinate := fieldCoordinate parentType fieldName
      let coercedArguments :=
        argumentCoercionResultArguments
          (Execution.coerceArgumentValues schema variableValues definition.arguments
            arguments)
      let expectedSize := expectedListSize? model coordinate coercedArguments
      refine Or.inr ⟨definition.outputType, childSizedFields model coordinate expectedSize,
        staticInstanceCount model coordinate fieldName definition expectedSize
          inheritedSizedFields,
        fieldCallCost schema model coordinate definition coercedArguments,
        fun childSummary => ?_⟩
      simp only [fieldUseCostAtParentType, hlookup]
      rfl

private theorem groupCost_of_mem (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (childSummary : Summary) (inheritedSizedFields : List SizedField) {parentType : Name}
    (hparent : parentType ∈ group.condition.possibleTypes)
    : groupCost schema model variableValues group childSummary inheritedSizedFields
        parentType
      = fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
          childSummary inheritedSizedFields group.representativeField.fieldName
          group.representativeField.arguments := by
  simp [groupCost, hparent]

private theorem groupCost_of_not_mem (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (childSummary : Summary) (inheritedSizedFields : List SizedField) {parentType : Name}
    (hparent : parentType ∉ group.condition.possibleTypes)
    : groupCost schema model variableValues group childSummary inheritedSizedFields
        parentType
      = .zero := by
  simp [groupCost, hparent]

private theorem groupCost_cases (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (inheritedSizedFields : List SizedField) (parentType : Name)
    : (∀ childSummary,
        groupCost schema model variableValues group childSummary inheritedSizedFields
          parentType
        = .zero)
      ∨ ∃ (outputType : TypeRef) (childContext : List SizedField)
          (instanceCount callCost : Nat),
          ∀ childSummary,
            groupCost schema model variableValues group childSummary inheritedSizedFields
              parentType
            = transferBound instanceCount callCost
                (returnedValueBound schema model outputType
                  (childSummary childContext)) := by
  by_cases hparent : parentType ∈ group.condition.possibleTypes
  · rcases fieldUseCostAtParentTypeWithVariables_shape schema model variableValues
        parentType inheritedSizedFields group.representativeField.fieldName
        group.representativeField.arguments with hzero | ⟨outputType, childContext,
          instanceCount, callCost, htransfer⟩
    · exact Or.inl (fun childSummary => by
        rw [groupCost_of_mem schema model variableValues group childSummary
          inheritedSizedFields hparent]
        exact hzero childSummary)
    · exact Or.inr ⟨outputType, childContext, instanceCount, callCost,
        fun childSummary => by
          rw [groupCost_of_mem schema model variableValues group childSummary
            inheritedSizedFields hparent]
          exact htransfer childSummary⟩
  · exact Or.inl (fun childSummary =>
      groupCost_of_not_mem schema model variableValues group childSummary
        inheritedSizedFields hparent)

private theorem returnedValueBound_mono (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (lower upper : Name -> Bound)
    (hle : ∀ runtimeType, lower runtimeType ≤ upper runtimeType)
    (instanceCount callCost : Nat)
    : transferBound instanceCount callCost
        (returnedValueBound schema model outputType lower)
      ≤ transferBound instanceCount callCost
          (returnedValueBound schema model outputType upper) := by
  have hmono := returnedCost_mono schema model outputType lower upper hle
  apply transferBound_mono
  · rw [returnedValueBound_typeCost, returnedValueBound_typeCost]
    exact hmono.1
  · rw [returnedValueBound_fieldCost, returnedValueBound_fieldCost]
    exact hmono.2

private theorem groupCost_mono
    (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (lower upper : Summary) (hle : SummaryBound lower upper)
    (inheritedSizedFields : List SizedField) (parentType : Name)
    : groupCost schema model variableValues group lower inheritedSizedFields parentType
      ≤ groupCost schema model variableValues group upper inheritedSizedFields
          parentType := by
  rcases groupCost_cases schema model variableValues group inheritedSizedFields
      parentType with hzero | ⟨outputType, childContext, instanceCount, callCost,
        htransfer⟩
  · rw [hzero lower, hzero upper]
    exact cost_le_refl _
  · rw [htransfer lower, htransfer upper]
    exact returnedValueBound_mono schema model outputType (lower childContext)
      (upper childContext) (hle childContext) instanceCount callCost

/-- A request-aware field transfer reads its child summary only at the possible types of
the field's declared output type at that parent, so agreement there suffices. -/
theorem fieldUseCostAtParentTypeWithVariables_mono_on (schema : Schema)
    (model : CostModel) (variableValues : Execution.VariableValues) (parentType : Name)
    (lower upper : Summary) (inheritedSizedFields : List SizedField) (fieldName : Name)
    (arguments : List Argument)
    (hle
      : ∀ definition,
          schema.lookupField parentType fieldName = some definition
          -> ∀ sizedFields runtimeType,
              runtimeType ∈ schema.getPossibleTypes definition.outputType.namedType
              -> lower sizedFields runtimeType ≤ upper sizedFields runtimeType)
    : fieldUseCostAtParentTypeWithVariables schema model variableValues parentType lower
        inheritedSizedFields fieldName arguments
      ≤ fieldUseCostAtParentTypeWithVariables schema model variableValues parentType upper
          inheritedSizedFields fieldName arguments := by
  unfold fieldUseCostAtParentTypeWithVariables
  cases hlookup : schema.lookupField parentType fieldName with
  | none => exact cost_le_refl _
  | some definition =>
      simp only [fieldUseCostAtParentType, hlookup]
      let coordinate := fieldCoordinate parentType fieldName
      let coercedArguments :=
        argumentCoercionResultArguments
          (Execution.coerceArgumentValues schema variableValues definition.arguments
            arguments)
      let expectedSize := expectedListSize? model coordinate coercedArguments
      let childContext := childSizedFields model coordinate expectedSize
      have hmono := returnedCost_mono_on schema model definition.outputType
        (lower childContext) (upper childContext)
        (fun runtimeType hruntimeType =>
          hle definition hlookup childContext runtimeType hruntimeType)
      change
        transferBound
            (staticInstanceCount model coordinate fieldName definition expectedSize
              inheritedSizedFields)
            (fieldCallCost schema model coordinate definition coercedArguments)
            (returnedValueBound schema model definition.outputType (lower childContext))
          ≤ transferBound
            (staticInstanceCount model coordinate fieldName definition expectedSize
              inheritedSizedFields)
            (fieldCallCost schema model coordinate definition coercedArguments)
            (returnedValueBound schema model definition.outputType (upper childContext))
      apply transferBound_mono
      · rw [returnedValueBound_typeCost, returnedValueBound_typeCost]
        exact hmono.1
      · rw [returnedValueBound_fieldCost, returnedValueBound_fieldCost]
        exact hmono.2

private theorem groupCost_join_le
    (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (left right : Summary) (inheritedSizedFields : List SizedField) (parentType : Name)
    : groupCost schema model variableValues group
        (fun sizedFields runtimeType =>
          Bound.max (left sizedFields runtimeType) (right sizedFields runtimeType))
        inheritedSizedFields parentType
      ≤ Bound.max
          (groupCost schema model variableValues group left inheritedSizedFields
            parentType)
          (groupCost schema model variableValues group right inheritedSizedFields
            parentType) := by
  rcases groupCost_cases schema model variableValues group inheritedSizedFields
      parentType with hzero | ⟨outputType, childContext, instanceCount, callCost,
        htransfer⟩
  · rw [hzero, hzero left, hzero right]
    exact cost_zero_le _
  · rw [htransfer, htransfer left, htransfer right]
    have hjoin := returnedCost_join_le schema model outputType (left childContext)
      (right childContext)
    apply transferBound_join_le
    · rw [returnedValueBound_typeCost, returnedValueBound_typeCost,
        returnedValueBound_typeCost]
      exact hjoin.1
    · rw [returnedValueBound_fieldCost, returnedValueBound_fieldCost,
        returnedValueBound_fieldCost]
      exact hjoin.2

def algebraLawful (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : (algebra schema model variableValues).Lawful := by
  unfold algebra
  exact {
    le := SummaryBound
    le_refl := fun _ _ _ => cost_le_refl _
    le_trans :=
      fun _ _ _ hleft hright sizedFields runtimeType =>
        cost_le_trans (hleft sizedFields runtimeType) (hright sizedFields runtimeType)
    combine_assoc := by
      intro left middle right
      funext sizedFields runtimeType
      cases left sizedFields runtimeType
      cases middle sizedFields runtimeType
      cases right sizedFields runtimeType
      simp [Bound.add, Nat.add_assoc]
    combine_comm := by
      intro left right
      funext sizedFields runtimeType
      cases left sizedFields runtimeType
      cases right sizedFields runtimeType
      simp [Bound.add, Nat.add_comm]
    empty_combine := by
      intro value
      funext sizedFields runtimeType
      rcases hvalue : value sizedFields runtimeType with ⟨typeCost, fieldCost⟩
      simp [Bound.add, Bound.zero, hvalue]
    combine_empty := by
      intro value
      funext sizedFields runtimeType
      rcases hvalue : value sizedFields runtimeType with ⟨typeCost, fieldCost⟩
      simp [Bound.add, Bound.zero, hvalue]
    empty_le := fun _ _ _ => cost_zero_le _
    combine_mono := by
      intro left lower right upper hleft hright sizedFields runtimeType
      exact cost_add_le_add (hleft sizedFields runtimeType) (hright sizedFields runtimeType)
    le_join_left := fun _ _ _ _ => cost_le_max_left _ _
    le_join_right := fun _ _ _ _ => cost_le_max_right _ _
  }

-----------------------------------------------------------------------------------------
-- Optimality
-----------------------------------------------------------------------------------------

private inductive CostComponent where
  | typeCost
  | fieldCost

private def CostComponent.get : CostComponent -> Bound -> Nat
  | .typeCost, cost => cost.typeCost
  | .fieldCost, cost => cost.fieldCost

private def CostComponent.set : CostComponent -> Bound -> Nat -> Bound
  | .typeCost, cost, value => { cost with typeCost := value }
  | .fieldCost, cost, value => { cost with fieldCost := value }

@[simp]
private theorem CostComponent.get_set (component : CostComponent)
    (cost : Bound) (value : Nat)
    : component.get (component.set cost value) = value := by
  cases component <;> rfl

private theorem CostComponent.get_mono (component : CostComponent)
    {lower upper : Bound} (hle : lower ≤ upper)
    : component.get lower ≤ component.get upper := by
  cases component
  · exact hle.1
  · exact hle.2

private theorem CostComponent.le_set (component : CostComponent)
    {lower upper : Bound} {value : Nat}
    (hle : lower ≤ upper) (hcomponent : component.get lower ≤ value)
    : lower ≤ component.set upper value := by
  cases component
  · exact ⟨hcomponent, hle.2⟩
  · exact ⟨hle.1, hcomponent⟩

-- A pointwise least bound attains each component at each inherited context and runtime
-- type, although different components and entries may come from different outcomes.
private theorem summaryBestBound_component_attainsAt
    {outcomes : OutcomeSet Summary} {estimate : Summary}
    (hbest : BestBound SummaryBound SummaryBound outcomes estimate)
    (component : CostComponent)
    (sizedFields : List SizedField) (runtimeType : Name)
    : ∃ outcome,
        outcomes outcome
        ∧ component.get (outcome sizedFields runtimeType)
          = component.get (estimate sizedFields runtimeType) := by
  classical
  by_cases hattained : ∃ outcome, outcomes outcome
      ∧ component.get (outcome sizedFields runtimeType)
        = component.get (estimate sizedFields runtimeType)
  · exact hattained
  · cases hvalue : component.get (estimate sizedFields runtimeType) with
    | zero =>
        rcases hbest.feasible with ⟨outcome, houtcome⟩
        have hsound := hbest.sound outcome houtcome sizedFields runtimeType
        have hzero : component.get (outcome sizedFields runtimeType) = 0 := by
          apply Nat.eq_zero_of_le_zero
          simpa [hvalue] using component.get_mono hsound
        exact ⟨outcome, houtcome, hzero⟩
    | succ predecessor =>
        let candidate : Summary :=
          fun current currentType =>
            if current = sizedFields ∧ currentType = runtimeType then
              component.set (estimate current currentType) predecessor
            else
              estimate current currentType
        have hcandidate
            : candidate sizedFields runtimeType
              = component.set (estimate sizedFields runtimeType) predecessor := by
          simp [candidate]
        have hbound : ∀ outcome, outcomes outcome -> SummaryBound outcome candidate := by
          intro outcome houtcome current currentType
          have hsound := hbest.sound outcome houtcome current currentType
          by_cases hcurrent : current = sizedFields ∧ currentType = runtimeType
          · rcases hcurrent with ⟨hcurrentEq, htypeEq⟩
            subst current
            subst currentType
            have hne : component.get (outcome sizedFields runtimeType)
                ≠ Nat.succ predecessor := by
              intro heq
              exact hattained ⟨outcome, houtcome, heq.trans hvalue.symm⟩
            have hcomponent :
                component.get (outcome sizedFields runtimeType) ≤ predecessor :=
              Nat.le_of_lt_succ
                (Nat.lt_of_le_of_ne
                  (by simpa [hvalue] using component.get_mono hsound) hne)
            rw [hcandidate]
            exact component.le_set hsound hcomponent
          · have hother : candidate current currentType = estimate current currentType := by
              simp [candidate, hcurrent]
            rw [hother]
            exact hsound
        have hleast := hbest.least candidate hbound sizedFields runtimeType
        have himpossible := component.get_mono hleast
        rw [hcandidate, CostComponent.get_set, hvalue] at himpossible
        exact False.elim (Nat.not_succ_le_self predecessor himpossible)

private theorem transferBound_typeCost_mono (instanceCount callCost : Nat)
    {lower upper : Cost} (htype : lower.typeCost ≤ upper.typeCost)
    : (transferBound instanceCount callCost lower).typeCost
      ≤ (transferBound instanceCount callCost upper).typeCost :=
  Int.toNat_le_toNat (Int.mul_le_mul_of_nonneg_left htype (Int.natCast_nonneg _))

private theorem transferBound_fieldCost_mono (instanceCount callCost : Nat)
    {lower upper : Cost} (hfield : lower.fieldCost ≤ upper.fieldCost)
    : (transferBound instanceCount callCost lower).fieldCost
      ≤ (transferBound instanceCount callCost upper).fieldCost :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ hfield) _

-- The transfer of a pointwise least child bound is below every candidate that bounds the
-- transfers of feasible children. Each returned-value maximum is attained by one possible
-- type, whose child entry is in turn attained by one feasible child.
private theorem groupCost_best_le
    (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    {children : OutcomeSet Summary} {abstractChildren : Summary}
    (hchildren : BestBound SummaryBound SummaryBound children abstractChildren)
    (candidate : Summary)
    (hcandidate
      : ∀ child,
          children child
          -> ∀ sizedFields runtimeType,
              groupCost schema model variableValues group child sizedFields runtimeType
              ≤ candidate sizedFields runtimeType)
    (inheritedSizedFields : List SizedField) (parentType : Name)
    : groupCost schema model variableValues group abstractChildren inheritedSizedFields
        parentType
      ≤ candidate inheritedSizedFields parentType := by
  rcases groupCost_cases schema model variableValues group inheritedSizedFields
      parentType with hzero | ⟨outputType, childContext, instanceCount, callCost,
        htransfer⟩
  · rw [hzero]
    exact cost_zero_le _
  · have hlocal : ∀ child, children child ->
        transferBound instanceCount callCost
            (returnedValueBound schema model outputType (child childContext))
          ≤ candidate inheritedSizedFields parentType := by
      intro child hchild
      rw [← htransfer child]
      exact hcandidate child hchild inheritedSizedFields parentType
    rw [htransfer]
    rcases hchildren.feasible with ⟨someChild, hsomeChild⟩
    have hattains := returnedCost_attains schema model outputType
      (abstractChildren childContext)
    constructor
    · have hbetween : ∃ child, children child
          ∧ returnedTypeCost schema model outputType (abstractChildren childContext)
            ≤ returnedTypeCost schema model outputType (child childContext) := by
        rcases hattains.1 with houtput | ⟨runtimeType, hruntimeType, hobject⟩
        · refine ⟨someChild, hsomeChild, ?_⟩
          rw [houtput]
          exact outputTypeCost_le_returnedTypeCost _ _ _ _
        · rcases summaryBestBound_component_attainsAt hchildren .typeCost childContext
              runtimeType with ⟨child, hchild, hchildEq⟩
          change (child childContext runtimeType).typeCost
            = (abstractChildren childContext runtimeType).typeCost at hchildEq
          refine ⟨child, hchild, ?_⟩
          rw [hobject, ← hchildEq]
          exact objectCost_le_returnedTypeCost schema model outputType (child childContext)
            hruntimeType
      rcases hbetween with ⟨child, hchild, hle⟩
      have hmono := transferBound_typeCost_mono instanceCount callCost
        (lower := returnedValueBound schema model outputType (abstractChildren childContext))
        (upper := returnedValueBound schema model outputType (child childContext))
        (by
          rw [returnedValueBound_typeCost, returnedValueBound_typeCost]
          exact hle)
      exact Nat.le_trans hmono (hlocal child hchild).1
    · have hbetween : ∃ child, children child
          ∧ returnedFieldCost schema outputType (abstractChildren childContext)
            ≤ returnedFieldCost schema outputType (child childContext) := by
        rcases hattains.2 with hzeroField | ⟨runtimeType, hruntimeType, hobject⟩
        · exact ⟨someChild, hsomeChild, by rw [hzeroField]; exact Nat.zero_le _⟩
        · rcases summaryBestBound_component_attainsAt hchildren .fieldCost childContext
              runtimeType with ⟨child, hchild, hchildEq⟩
          change (child childContext runtimeType).fieldCost
            = (abstractChildren childContext runtimeType).fieldCost at hchildEq
          refine ⟨child, hchild, ?_⟩
          rw [hobject, ← hchildEq]
          exact childFieldCost_le_returnedFieldCost schema outputType (child childContext)
            hruntimeType
      rcases hbetween with ⟨child, hchild, hle⟩
      have hmono := transferBound_fieldCost_mono instanceCount callCost
        (lower := returnedValueBound schema model outputType (abstractChildren childContext))
        (upper := returnedValueBound schema model outputType (child childContext))
        (by
          rw [returnedValueBound_fieldCost, returnedValueBound_fieldCost]
          exact hle)
      exact Nat.le_trans hmono (hlocal child hchild).2

-----------------------------------------------------------------------------------------
-- Field soundness
-----------------------------------------------------------------------------------------

/-- A possible runtime type's object weight never exceeds the named type's own weight: an
abstract type's weight is the maximum over its possible types, and an object type is its
own only possible type. -/
theorem objectTypeCost_le_namedTypeCost (schema : Schema) (model : CostModel)
    {typeName runtimeType : Name}
    (hruntimeType : runtimeType ∈ schema.getPossibleTypes typeName)
    : objectTypeCost model runtimeType ≤ namedTypeCost schema model typeName := by
  have habstract
      : ∀ possibleTypes : List Name,
          runtimeType ∈ possibleTypes
          -> objectTypeCost model runtimeType
              ≤ ((possibleTypes.map (objectTypeCost model)).max?.getD 1) := by
    intro possibleTypes hmember
    have hmapped := List.mem_map_of_mem (f := objectTypeCost model) hmember
    cases hmax : (possibleTypes.map (objectTypeCost model)).max? with
    | none =>
        rw [List.max?_eq_none_iff] at hmax
        rw [hmax] at hmapped
        cases hmapped
    | some maximum => exact (List.max?_eq_some_iff.mp hmax).2 _ hmapped
  have hpossible := hruntimeType
  unfold Schema.getPossibleTypes at hpossible
  unfold namedTypeCost
  cases hlookup : schema.lookupType typeName with
  | none => simp [hlookup] at hpossible
  | some typeDefinition =>
      rw [hlookup] at hpossible
      cases typeDefinition with
      | object objectType =>
          have hname : objectType.name = typeName := by
            unfold Schema.lookupType at hlookup
            simpa [TypeDefinition.name] using List.find?_some hlookup
          simp only [List.mem_singleton] at hpossible
          subst hpossible
          rw [hname]
          unfold objectTypeCost
          cases model.cost (.typeDefinition typeName) <;> simp [defaultTypeCost]
      | interface _interfaceType => exact habstract _ hruntimeType
      | union _unionType => exact habstract _ hruntimeType
      | inputObject _inputObjectType => simp at hpossible
      | builtinScalar _scalar => simp at hpossible
      | customScalar _scalar => simp at hpossible
      | enum _enumType => simp at hpossible

/-- The returned-value bound never exceeds the declared output type's weight plus any
common bound on the child at the output's possible types. This is the separately
maximized charge of IBM's static rule. -/
theorem returnedValueBound_le_of_child_le (schema : Schema) (model : CostModel)
    (outputType : TypeRef) (childCost : Name -> Bound) (upper : Bound)
    (hchild
      : ∀ runtimeType,
          runtimeType ∈ schema.getPossibleTypes outputType.namedType
          -> childCost runtimeType ≤ upper)
    : (returnedValueBound schema model outputType childCost).typeCost
        ≤ outputTypeCost schema model outputType + Int.ofNat upper.typeCost
      ∧ (returnedValueBound schema model outputType childCost).fieldCost
        ≤ upper.fieldCost := by
  constructor
  · rw [returnedValueBound_typeCost]
    apply returnedTypeCost_le
    · exact Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
    · intro runtimeType hruntimeType
      exact Int.add_le_add
        (objectTypeCost_le_namedTypeCost schema model hruntimeType)
        (Int.ofNat_le.mpr (hchild runtimeType hruntimeType).1)
  · rw [returnedValueBound_fieldCost]
    exact returnedFieldCost_le _ _ _ _
      (fun runtimeType hruntimeType => (hchild runtimeType hruntimeType).2)

private theorem possibleType_of_included {schema : Schema} {typeName runtimeType : Name}
    (hincluded : schema.typeIncludesObjectBool typeName runtimeType = true)
    : runtimeType ∈ schema.getPossibleTypes typeName :=
  List.contains_iff_mem.mp (by simpa [Schema.typeIncludesObjectBool] using hincluded)

mutual
  private theorem foldChildSummaryForValue_typeCost_le
      (schema : Schema) (model : CostModel) (variableValues : Execution.VariableValues)
      (outputType : TypeRef) (childSummary : Summary)
      (sizedFields : List SizedField) (parentType : Name)
      (value : AnnotatedResponseValue)
      (hobjects : responseValueObjectTypesIncluded schema outputType.namedType value)
      : responseValueTypeCost schema model outputType value
          + Int.ofNat
              ((foldChildSummaryForValue (algebra schema model variableValues)
                  childSummary value)
                sizedFields parentType).typeCost
        ≤ Int.ofNat (actualInstanceCount value)
          * returnedTypeCost schema model outputType (childSummary sizedFields) := by
    cases value with
    | null =>
        simp [responseValueTypeCost, foldChildSummaryForValue, algebra,
          actualInstanceCount, Bound.zero]
    | scalar _value =>
        have hle := outputTypeCost_le_returnedTypeCost schema model outputType
          (childSummary sizedFields)
        simpa [responseValueTypeCost, foldChildSummaryForValue, algebra,
          actualInstanceCount, Bound.zero] using hle
    | object runtimeType _fields =>
        have hle := objectCost_le_returnedTypeCost schema model outputType
          (childSummary sizedFields) (possibleType_of_included hobjects)
        simpa [responseValueTypeCost, foldChildSummaryForValue, algebra,
          actualInstanceCount] using hle
    | list values =>
        exact foldChildSummaryForValues_typeCost_le schema model variableValues outputType
          childSummary sizedFields parentType values hobjects

  private theorem foldChildSummaryForValues_typeCost_le
      (schema : Schema) (model : CostModel) (variableValues : Execution.VariableValues)
      (outputType : TypeRef) (childSummary : Summary)
      (sizedFields : List SizedField) (parentType : Name)
      (values : List AnnotatedResponseValue)
      (hobjects : responseValuesObjectTypesIncluded schema outputType.namedType values)
      : responseValuesTypeCost schema model outputType values
          + Int.ofNat
              ((foldChildSummaryForValues (algebra schema model variableValues)
                  childSummary values)
                sizedFields parentType).typeCost
        ≤ Int.ofNat (actualInstanceCountList values)
          * returnedTypeCost schema model outputType (childSummary sizedFields) := by
    cases values with
    | nil =>
        simp [responseValuesTypeCost, foldChildSummaryForValues, algebra,
          actualInstanceCountList, Bound.zero]
    | cons value rest =>
        have hhead := foldChildSummaryForValue_typeCost_le schema model variableValues
          outputType childSummary sizedFields parentType value hobjects.1
        have htail := foldChildSummaryForValues_typeCost_le schema model variableValues
          outputType childSummary sizedFields parentType rest hobjects.2
        change responseValueTypeCost schema model outputType value
              + responseValuesTypeCost schema model outputType rest
            + Int.ofNat
              ((foldChildSummaryForValue (algebra schema model variableValues)
                  childSummary value sizedFields parentType).typeCost
                + (foldChildSummaryForValues (algebra schema model variableValues)
                  childSummary rest sizedFields parentType).typeCost)
          ≤ Int.ofNat (actualInstanceCount value + actualInstanceCountList rest)
            * returnedTypeCost schema model outputType (childSummary sizedFields)
        simp only [Int.ofNat_eq_natCast, Int.natCast_add, Int.add_mul] at hhead htail ⊢
        have hsum := Int.add_le_add hhead htail
        omega
end

mutual
  private theorem foldChildSummaryForValue_fieldCost_le
      (schema : Schema) (model : CostModel) (variableValues : Execution.VariableValues)
      (outputType : TypeRef) (childSummary : Summary)
      (sizedFields : List SizedField) (parentType : Name)
      (value : AnnotatedResponseValue)
      (hobjects : responseValueObjectTypesIncluded schema outputType.namedType value)
      : ((foldChildSummaryForValue (algebra schema model variableValues) childSummary
            value)
          sizedFields parentType).fieldCost
        ≤ actualInstanceCount value
          * returnedFieldCost schema outputType (childSummary sizedFields) := by
    cases value with
    | null =>
        simp [foldChildSummaryForValue, algebra, actualInstanceCount, Bound.zero]
    | scalar _value =>
        simp [foldChildSummaryForValue, algebra, actualInstanceCount, Bound.zero]
    | object runtimeType _fields =>
        have hle := childFieldCost_le_returnedFieldCost schema outputType
          (childSummary sizedFields) (possibleType_of_included hobjects)
        simpa [foldChildSummaryForValue, algebra, actualInstanceCount] using hle
    | list values =>
        exact foldChildSummaryForValues_fieldCost_le schema model variableValues outputType
          childSummary sizedFields parentType values hobjects

  private theorem foldChildSummaryForValues_fieldCost_le
      (schema : Schema) (model : CostModel) (variableValues : Execution.VariableValues)
      (outputType : TypeRef) (childSummary : Summary)
      (sizedFields : List SizedField) (parentType : Name)
      (values : List AnnotatedResponseValue)
      (hobjects : responseValuesObjectTypesIncluded schema outputType.namedType values)
      : ((foldChildSummaryForValues (algebra schema model variableValues) childSummary
            values)
          sizedFields parentType).fieldCost
        ≤ actualInstanceCountList values
          * returnedFieldCost schema outputType (childSummary sizedFields) := by
    cases values with
    | nil =>
        simp [foldChildSummaryForValues, algebra, actualInstanceCountList, Bound.zero]
    | cons value rest =>
        have hhead := foldChildSummaryForValue_fieldCost_le schema model variableValues
          outputType childSummary sizedFields parentType value hobjects.1
        have htail := foldChildSummaryForValues_fieldCost_le schema model variableValues
          outputType childSummary sizedFields parentType rest hobjects.2
        change (foldChildSummaryForValue (algebra schema model variableValues)
                childSummary value sizedFields parentType).fieldCost
              + (foldChildSummaryForValues (algebra schema model variableValues)
                childSummary rest sizedFields parentType).fieldCost
          ≤ (actualInstanceCount value + actualInstanceCountList rest)
            * returnedFieldCost schema outputType (childSummary sizedFields)
        rw [Nat.add_mul]
        exact Nat.add_le_add hhead htail
end

private theorem scaled_signed_le_staticBound
    {actualCount staticCount : Nat} (hcount : actualCount ≤ staticCount)
    (value : Int)
    : Int.ofNat actualCount * value
      ≤ Int.ofNat (Int.ofNat staticCount * value).toNat := by
  change Int.ofNat actualCount * value
    ≤ (↑(Int.ofNat staticCount * value).toNat : Int)
  rw [Int.ofNat_toNat]
  by_cases hvalue : 0 ≤ value
  · exact Int.le_trans
      (Int.mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr hcount) hvalue)
      (Int.le_max_left _ _)
  · exact Int.le_trans
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _)
        (Int.le_of_lt (Int.lt_of_not_ge hvalue)))
      (Int.le_max_right _ _)

-- One executed field is bounded by the transfer at its parent runtime type. Its returned
-- objects pay their own runtime weights and child costs, each at most the per-value
-- maximum over the output type's possible types.
private theorem responseFieldCost_le_fieldUseCostAtParentType
    (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (parentType : Name)
    (field : Execution.ExecutableField)
    (schemaDefinition : FieldDefinition) (value : AnnotatedResponseValue)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (hlookup : schema.lookupField parentType field.fieldName = some schemaDefinition)
    (hobjects
      : responseValueObjectTypesIncluded schema schemaDefinition.outputType.namedType
          value)
    (hchildren
      : ResponseObservationBound
          (foldAnnotatedResponseValue (concreteAlgebra schema model) value)
          (foldChildSummaryForValue (algebra schema model variableValues) childSummary
            value))
    (hadmissible
      : responseFieldAdmissible schema model
          (resolvedFieldProvenance schema variableValues parentType schemaDefinition
            field)
          value (foldAnnotatedResponseValue (concreteAlgebra schema model) value)
          inheritedSizedFields)
    : responseFieldCost schema model
        (resolvedFieldProvenance schema variableValues parentType schemaDefinition field)
        value (foldAnnotatedResponseValue (concreteAlgebra schema model) value)
        inheritedSizedFields
      ≤ (fieldUseCostAtParentType schema model parentType childSummary
          inheritedSizedFields field.fieldName
          (argumentCoercionResultArguments
            (Execution.coerceArgumentValues schema variableValues
              schemaDefinition.arguments field.arguments))).toCost := by
  simp only [resolvedFieldProvenance] at hadmissible ⊢
  let fieldName := field.fieldName
  let arguments :=
    argumentCoercionResultArguments
      (Execution.coerceArgumentValues schema variableValues schemaDefinition.arguments
        field.arguments)
  have hlookup' : schema.lookupField parentType fieldName = some schemaDefinition :=
    hlookup
  let coordinate := fieldCoordinate parentType fieldName
  let expectedSize := expectedListSize? model coordinate arguments
  let childContext := childSizedFields model coordinate expectedSize
  let callWeight := fieldCallWeight schema model coordinate schemaDefinition arguments
  let children := foldAnnotatedResponseValue (concreteAlgebra schema model) value
  let instanceCount :=
    staticInstanceCount model coordinate fieldName schemaDefinition expectedSize
      inheritedSizedFields
  have hadmissible' :
      actualInstanceCount value ≤ instanceCount
        ∧ children.admissible childContext := by
    simpa [responseFieldAdmissible, hlookup, hlookup', fieldName, arguments, coordinate,
      expectedSize, childContext, children, instanceCount]
      using hadmissible
  have hchild := closed_bound_apply hchildren
    (foldAnnotatedResponseValue_parentTypes schema model value) childContext parentType
    hadmissible'.2
  have htype := foldChildSummaryForValue_typeCost_le schema model variableValues
    schemaDefinition.outputType childSummary childContext parentType value hobjects
  have hfield := foldChildSummaryForValue_fieldCost_le schema model variableValues
    schemaDefinition.outputType childSummary childContext parentType value hobjects
  have htypeTotal :
      responseValueTypeCost schema model schemaDefinition.outputType value
          + (children.cost childContext).typeCost
        ≤ Int.ofNat (actualInstanceCount value)
          * returnedTypeCost schema model schemaDefinition.outputType
              (childSummary childContext) :=
    Int.le_trans (Int.add_le_add_left hchild.1 _) htype
  have hfieldTotal :
      callWeight.toNat + (children.cost childContext).fieldCost
        ≤ callWeight.toNat
          + instanceCount
            * returnedFieldCost schema schemaDefinition.outputType
                (childSummary childContext) :=
    Nat.add_le_add_left
      (Nat.le_trans (Nat.le_trans hchild.2 hfield)
        (Nat.mul_le_mul_right _ hadmissible'.1))
      _
  have hscaledType := scaled_signed_le_staticBound hadmissible'.1
    (returnedTypeCost schema model schemaDefinition.outputType (childSummary childContext))
  have htransfer :
      fieldUseCostAtParentType schema model parentType childSummary inheritedSizedFields
          fieldName arguments
        = transferBound instanceCount (fieldCallCost schema model coordinate
            schemaDefinition arguments)
            (returnedValueBound schema model schemaDefinition.outputType
              (childSummary childContext)) := by
    simp only [fieldUseCostAtParentType, hlookup']
    rfl
  have hconcrete :
      responseFieldCost schema model
          { parentType, fieldName, originalArguments := field.arguments,
            coercedArguments :=
              Execution.coerceArgumentValues schema variableValues
                schemaDefinition.arguments field.arguments }
          value children inheritedSizedFields
        = {
            typeCost :=
              responseValueTypeCost schema model schemaDefinition.outputType value
              + (children.cost childContext).typeCost
            fieldCost := callWeight.toNat + (children.cost childContext).fieldCost
          } := by
    cases value <;>
      simp [responseFieldCost, hlookup', responseValueTypeCost, children,
        foldAnnotatedResponseValue, concreteAlgebra, ResponseObservation.empty,
        Cost.zero, fieldName, arguments, coordinate, expectedSize, childContext,
        callWeight]
  change responseFieldCost schema model
      { parentType, fieldName, originalArguments := field.arguments,
        coercedArguments :=
          Execution.coerceArgumentValues schema variableValues
            schemaDefinition.arguments field.arguments }
      value children inheritedSizedFields
    ≤ (fieldUseCostAtParentType schema model parentType childSummary inheritedSizedFields
        fieldName arguments).toCost
  rw [hconcrete, htransfer]
  constructor
  · change responseValueTypeCost schema model schemaDefinition.outputType value
        + (children.cost childContext).typeCost
      ≤ Int.ofNat
          (Int.ofNat instanceCount
            * (returnedValueBound schema model schemaDefinition.outputType
                (childSummary childContext)).typeCost).toNat
    rw [returnedValueBound_typeCost]
    exact Int.le_trans htypeTotal hscaledType
  · change callWeight.toNat + (children.cost childContext).fieldCost
      ≤ fieldCallCost schema model coordinate schemaDefinition arguments
        + instanceCount
          * (returnedValueBound schema model schemaDefinition.outputType
              (childSummary childContext)).fieldCost
    rw [returnedValueBound_fieldCost]
    exact hfieldTotal

-----------------------------------------------------------------------------------------
-- Operation roots
-----------------------------------------------------------------------------------------

private theorem actualCost_le_staticBound
    (schema : Schema) (model : CostModel) (response : AnnotatedResponse)
    (selectionBound : Bound)
    (hroot
      : response.data = .null
        ∨ ∃ runtimeType fields, response.data = .object runtimeType fields)
    (hselection
      : (evaluateAnnotatedResponse schema model response).cost [] ≤ selectionBound.toCost)
    : actualCost schema model response
      ≤ {
        typeCost :=
          max 0
            (namedTypeCost schema model schema.queryType
              + Int.ofNat selectionBound.typeCost)
        fieldCost := selectionBound.fieldCost
      } := by
  rcases response with ⟨data, errors⟩
  rcases hroot with hnull | ⟨runtimeType, fields, hobject⟩
  · change data = .null at hnull
    subst data
    constructor
    · simpa [actualCost, responseRootCost, evaluateAnnotatedResponse, concreteAlgebra,
        TreeSummary.foldAnnotatedResponse, foldAnnotatedResponseValue,
        ResponseObservation.empty, Cost.add, Cost.zero]
        using (Int.le_max_left 0
                (namedTypeCost schema model schema.queryType
                  + Int.ofNat selectionBound.typeCost))
    · simp [actualCost, responseRootCost, evaluateAnnotatedResponse, concreteAlgebra,
        TreeSummary.foldAnnotatedResponse,
        foldAnnotatedResponseValue,
        ResponseObservation.empty, Cost.add, Cost.zero]
  · change data = .object runtimeType fields at hobject
    subst data
    constructor
    · exact Int.le_trans (Int.add_le_add_left hselection.1 _)
        (Int.le_max_right _ _)
    · simpa [actualCost, responseRootCost, Cost.add, Bound.toCost] using hselection.2

private theorem executeQueryAnnotatedWithFuel_rootShape
    (schema : Schema) (resolvers : Execution.Resolvers ObjectRef)
    (variableValues : Execution.VariableValues) (operation : Operation)
    (fuel : Nat) (source : Execution.ResolverValue ObjectRef)
    : let response :=
        executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source
      response.data = .null
      ∨ ∃ runtimeType fields, response.data = .object runtimeType fields := by
  simp only [executeQueryAnnotatedWithFuel]
  split
  · exact Or.inl rfl
  · split
    · split
      · exact Or.inl rfl
      · exact Or.inr ⟨_, _, rfl⟩
    · exact Or.inl rfl

private theorem operation_rootType (schema : Schema) (operation : Operation)
    : operation.rootType schema = schema.queryType := by
  unfold Operation.rootType OperationType.rootType
  split
  rfl

-- The root object is not closed: its fields stay at the query root type, where the
-- operation summary is read.
private theorem executeQueryAnnotatedWithFuel_rootParentTypes
    (schema : Schema) (model : CostModel) (resolvers : Execution.Resolvers ObjectRef)
    (variableValues : Execution.VariableValues) (operation : Operation)
    (fuel : Nat) (source : Execution.ResolverValue ObjectRef)
    : ∀ parentType,
        parentType
          ∈ (evaluateAnnotatedResponse schema model
              (executeQueryAnnotatedWithFuel schema resolvers variableValues operation
                fuel source)).parentTypes
        -> parentType = schema.queryType := by
  intro parentType hparent
  unfold evaluateAnnotatedResponse at hparent
  simp only [executeQueryAnnotatedWithFuel] at hparent
  split at hparent
  · simp [TreeSummary.foldAnnotatedResponse, foldAnnotatedResponseValue, concreteAlgebra,
      ResponseObservation.empty] at hparent
  split at hparent
  · split at hparent
    · simp [TreeSummary.foldAnnotatedResponse, foldAnnotatedResponseValue,
        concreteAlgebra, ResponseObservation.empty]
        at hparent
    · next fields errors hresult =>
        simp only [TreeSummary.foldAnnotatedResponse] at hparent
        rw [foldAnnotatedResponseFields_parentTypes] at hparent
        rcases List.mem_map.mp hparent with ⟨field, hfield, rfl⟩
        rw [← operation_rootType schema operation]
        exact executeQueryAnnotatedCollectedFields_parentTypes schema resolvers _ hresult
          field hfield
  · simp [TreeSummary.foldAnnotatedResponse, foldAnnotatedResponseValue, concreteAlgebra,
      ResponseObservation.empty] at hparent

private theorem fieldObservation_parentType (schema : Schema) (model : CostModel)
    (provenance : ResolvedFieldProvenance) (value : AnnotatedResponseValue)
    (children : ResponseObservation) (runtimeType : Name)
    (hparents
      : ∀ parentType,
          parentType
            ∈ ((concreteAlgebra schema model).field provenance value children).parentTypes
          -> parentType = runtimeType)
    : provenance.parentType = runtimeType :=
  hparents provenance.parentType (by simp [concreteAlgebra, responseFieldObservation])

namespace ExactCases

-- The static-cost transfer algebra computes feasible pointwise least bounds of its
-- local modeled field costs at every runtime type. Componentwise maxima need not be
-- realized by one case: leastness supplies separate witnesses per entry and component.
private def bestTransferLaws (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : TreeSummary.ExactCases.BestTransferLaws
        (outcomeSemantics schema model variableValues)
        (algebra schema model variableValues) SummaryBound := by
  unfold outcomeSemantics algebra
  exact {
    approximates := SummaryBound
    empty_best := by
      let emptySummary : Summary := fun _sizedFields _runtimeType => .zero
      refine ⟨⟨emptySummary, rfl⟩, ?_, ?_⟩
      · intro concrete hconcrete
        subst concrete
        intro sizedFields runtimeType
        exact cost_le_refl _
      · intro candidate hcandidate
        exact hcandidate emptySummary rfl
    combine_best := by
      intro left right abstractLeft abstractRight hleft hright
      refine ⟨?_, ?_, ?_⟩
      · rcases hleft.feasible with ⟨leftValue, hleftValue⟩
        rcases hright.feasible with ⟨rightValue, hrightValue⟩
        exact ⟨(fun sizedFields runtimeType =>
            Bound.add (leftValue sizedFields runtimeType)
              (rightValue sizedFields runtimeType)),
          ⟨leftValue, rightValue, hleftValue, hrightValue, rfl⟩⟩
      · intro concrete hconcrete sizedFields runtimeType
        rcases hconcrete with
          ⟨leftValue, rightValue, hleftValue, hrightValue, rfl⟩
        exact cost_add_le_add
          (hleft.sound leftValue hleftValue sizedFields runtimeType)
          (hright.sound rightValue hrightValue sizedFields runtimeType)
      · intro candidate hcandidate sizedFields runtimeType
        have componentBound (component : CostComponent) :
            component.get
                (Bound.add (abstractLeft sizedFields runtimeType)
                  (abstractRight sizedFields runtimeType))
              ≤ component.get (candidate sizedFields runtimeType) := by
          rcases summaryBestBound_component_attainsAt hleft
              component sizedFields runtimeType with
            ⟨leftValue, hleftValue, hleftEq⟩
          rcases summaryBestBound_component_attainsAt hright
              component sizedFields runtimeType with
            ⟨rightValue, hrightValue, hrightEq⟩
          have hbound := hcandidate
            (fun current currentType =>
              Bound.add (leftValue current currentType) (rightValue current currentType))
            ⟨leftValue, rightValue, hleftValue, hrightValue, rfl⟩ sizedFields runtimeType
          cases component
          · change (leftValue sizedFields runtimeType).typeCost
              = (abstractLeft sizedFields runtimeType).typeCost at hleftEq
            change (rightValue sizedFields runtimeType).typeCost
              = (abstractRight sizedFields runtimeType).typeCost at hrightEq
            simpa [CostComponent.get, Bound.add, hleftEq, hrightEq] using hbound.1
          · change (leftValue sizedFields runtimeType).fieldCost
              = (abstractLeft sizedFields runtimeType).fieldCost at hleftEq
            change (rightValue sizedFields runtimeType).fieldCost
              = (abstractRight sizedFields runtimeType).fieldCost at hrightEq
            simpa [CostComponent.get, Bound.add, hleftEq, hrightEq] using hbound.2
        exact ⟨componentBound .typeCost, componentBound .fieldCost⟩
    field_best := by
      intro group children abstractChildren hchildren
      refine ⟨?_, ?_, ?_⟩
      · rcases hchildren.feasible with ⟨child, hchild⟩
        exact ⟨(fun sizedFields runtimeType =>
            groupCost schema model variableValues group child sizedFields runtimeType),
          ⟨child, hchild, rfl⟩⟩
      · intro concrete hconcrete sizedFields runtimeType
        rcases hconcrete with ⟨child, hchild, rfl⟩
        exact groupCost_mono schema model variableValues group child abstractChildren
          (hchildren.sound child hchild) sizedFields runtimeType
      · intro candidate hcandidate sizedFields runtimeType
        exact groupCost_best_le schema model variableValues group hchildren candidate
          (fun child hchild current currentType =>
            hcandidate
              (fun fields fieldType =>
                groupCost schema model variableValues group child fields fieldType)
              ⟨child, hchild, rfl⟩ current currentType)
          sizedFields runtimeType
    join_best := by
      intro left right abstractLeft abstractRight hleft hright
      refine ⟨?_, ?_, ?_⟩
      · rcases hleft.feasible with ⟨concrete, hconcrete⟩
        exact ⟨concrete, Or.inl hconcrete⟩
      · intro concrete hconcrete sizedFields runtimeType
        cases hconcrete with
        | inl hleftConcrete =>
            exact cost_le_trans
              (hleft.sound concrete hleftConcrete sizedFields runtimeType)
              (cost_le_max_left _ _)
        | inr hrightConcrete =>
            exact cost_le_trans
              (hright.sound concrete hrightConcrete sizedFields runtimeType)
              (cost_le_max_right _ _)
      · intro candidate hcandidate sizedFields runtimeType
        exact cost_max_le
          (hleft.least candidate (fun concrete hconcrete =>
            hcandidate concrete (Or.inl hconcrete)) sizedFields runtimeType)
          (hright.least candidate (fun concrete hconcrete =>
            hcandidate concrete (Or.inr hconcrete)) sizedFields runtimeType)
  }

-- Public witness: the variable-aware exact static-cost summary is the pointwise least
-- bound of its local modeled field costs, recursively through every child selection
-- set.
theorem analysisWithVariablesOptimal (schema : Schema) (model : CostModel)
    (coercedVariableValues : Execution.VariableValues) (operation : Operation)
    : AnalysisWithVariablesOptimal schema model coercedVariableValues operation := by
  have hbest :=
    TreeSummary.ExactCases.summarizeOperationWithVariables_best
      (algebra schema model) (schema := schema) coercedVariableValues operation
      (bestTransferLaws schema model coercedVariableValues)
  change BestBound SummaryBound SummaryBound _ _ at hbest
  simpa [AnalysisWithVariablesOptimal] using hbest

theorem joinFactoringLaws (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : TreeSummary.ExactCases.JoinFactoringLaws (algebra schema model variableValues)
        (algebraLawful schema model variableValues) := by
  unfold algebra
  exact {
    join_le := by
      intro left right upper hleft hright sizedFields runtimeType
      exact cost_max_le (hleft sizedFields runtimeType) (hright sizedFields runtimeType)
    combine_join_le := by
      intro left right other sizedFields runtimeType
      change Bound.add
          (Bound.max (left sizedFields runtimeType) (right sizedFields runtimeType))
          (other sizedFields runtimeType)
        ≤ Bound.max
            (Bound.add (left sizedFields runtimeType) (other sizedFields runtimeType))
            (Bound.add (right sizedFields runtimeType) (other sizedFields runtimeType))
      rw [cost_add_max_left]
      exact cost_le_refl _
    field_join_le := by
      intro group left right sizedFields runtimeType
      exact groupCost_join_le schema model variableValues group left right sizedFields
        runtimeType
  }

def soundness (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : TreeSummary.ExactCases.SoundnessWithFactoring (concreteAlgebra schema model)
        (algebra schema model variableValues) schema variableValues :=
  {
    approximates := ResponseObservationBound
    concreteLawful := concreteAlgebra_lawful schema model
    abstractLawful := algebraLawful schema model variableValues
    joinFactoringLaws := joinFactoringLaws schema model variableValues
    empty_sound := empty_bound
    combine_sound := by
      intro concreteLeft abstractLeft concreteRight abstractRight hleft hright
      exact combine_bound hleft hright
    approximates_upward := by
      intro concreteValue abstractLower abstractUpper hlower hle sizedFields runtimeType
        hparents hadmissible
      exact actualCost_le_trans (hlower sizedFields runtimeType hparents hadmissible)
        (bound_toCost_le_toCost (hle sizedFields runtimeType))
    object_sound := by
      intro runtimeType fields abstractFields hparents hfields
      exact object_bound schema model runtimeType fields abstractFields hparents hfields
    field_sound := by
      intro group parentType field definition value abstractChildren hrepresentative
        hparent harguments hlookup _houtput _hdefinitions hobjects hchildren
      intro sizedFields runtimeType hparents hadmissible
      have hruntimeType := fieldObservation_parentType schema model _ _ _ runtimeType
        hparents
      simp only [resolvedFieldProvenance] at hruntimeType
      subst hruntimeType
      have hfield := responseFieldCost_le_fieldUseCostAtParentType schema model
        variableValues parentType field definition value abstractChildren sizedFields
        hlookup hobjects hchildren hadmissible
      have hgroup :
          groupCost schema model variableValues group abstractChildren sizedFields
              parentType
            = fieldUseCostAtParentTypeWithVariables schema model variableValues
                parentType abstractChildren sizedFields field.fieldName
                field.arguments := by
        rw [groupCost_of_mem schema model variableValues group abstractChildren
          sizedFields hparent, hrepresentative.1]
        exact fieldUseCostAtParentTypeWithVariables_eq_of_argumentsEquivalent schema model
          variableValues parentType abstractChildren sizedFields field.fieldName
          harguments hrepresentative.2
      change ((concreteAlgebra schema model).field
            (resolvedFieldProvenance schema variableValues parentType definition field)
            value (foldAnnotatedResponseValue (concreteAlgebra schema model) value)).cost
            sizedFields
          ≤ (groupCost schema model variableValues group abstractChildren sizedFields
              parentType).toCost
      rw [hgroup]
      simpa [concreteAlgebra, responseFieldObservation,
        fieldUseCostAtParentTypeWithVariables, hlookup]
        using hfield
  }

-- Proof-local explicit-fuel form of `AnalysisWithVariablesSound`.
def AnalysisWithVariablesSoundWithFuel
    (schema : Schema) (model : CostModel) (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> ∀ (ObjectRef : Type) (resolvers : Execution.Resolvers ObjectRef)
        (variableValues : Execution.VariableValues) (fuel : Nat)
        (source : Execution.ResolverValue ObjectRef),
      ResponseWithinEstimatedSizes schema model
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
      -> actualCost schema model
            (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
              source)
          ≤ estimateOperationWithVariables schema model variableValues operation

theorem analysisWithVariablesSoundWithFuel
    (schema : Schema) (model : CostModel) (operation : Operation)
    : AnalysisWithVariablesSoundWithFuel schema model operation := by
  intro hschema hoperation ObjectRef resolvers variableValues fuel source hadmissible
  cases hcoerce : Execution.coerceVariableValues operation variableValues with
  | none =>
      simp only [executeQueryAnnotatedWithFuel, hcoerce, actualCost_requestError,
        estimateOperationWithVariables]
      exact estimate_le_refl Cost.zero
  | some coercedVariableValues =>
      have hrefinement :=
        TreeSummary.ExactCases.operationWithVariablesSoundWithFuel
          (algebra schema model)
          (fun values => (soundness schema model values).toSoundness) operation
          hschema hoperation
          ObjectRef resolvers variableValues coercedVariableValues fuel source hcoerce
      have hcost := actualCost_le_staticBound schema model
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
        ((TreeSummary.ExactCases.summarizeOperationWithVariables
          (algebra schema model) schema coercedVariableValues operation) []
          schema.queryType)
        (executeQueryAnnotatedWithFuel_rootShape schema resolvers variableValues operation
          fuel source)
        (hrefinement [] schema.queryType
          (executeQueryAnnotatedWithFuel_rootParentTypes schema model resolvers
            variableValues operation fuel source)
          hadmissible)
      simpa [ResponseWithinEstimatedSizes, actualCost, Internal.evaluateAnnotatedResponse,
        estimateOperationWithVariables, hcoerce]
        using hcost

theorem analysisWithVariablesSound
    (schema : Schema) (model : CostModel) (operation : Operation)
    : AnalysisWithVariablesSound schema model operation := by
  intro hschema hoperation ObjectRef resolvers variableValues source hadmissible
  exact analysisWithVariablesSoundWithFuel schema model operation hschema hoperation
    ObjectRef resolvers variableValues (Execution.executeQueryFuelBound schema operation)
    source hadmissible

end ExactCases

-----------------------------------------------------------------------------------------
-- Syntactic factoring
-----------------------------------------------------------------------------------------

private theorem fieldUseCostAtParentTypeWithVariables_combine_le
    (schema : Schema) (model : CostModel)
    (hnonnegative : TypeCostsNonnegative schema model)
    (variableValues : Execution.VariableValues) (parentType : Name)
    (left right : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) (arguments : List Argument)
    : fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
        (fun sizedFields runtimeType =>
          Bound.add (left sizedFields runtimeType) (right sizedFields runtimeType))
        inheritedSizedFields fieldName arguments
      ≤ Bound.add
          (fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
            left inheritedSizedFields fieldName arguments)
          (fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
            right inheritedSizedFields fieldName arguments) := by
  rcases fieldUseCostAtParentTypeWithVariables_shape schema model variableValues
      parentType inheritedSizedFields fieldName arguments with hzero | ⟨outputType,
        childContext, instanceCount, callCost, htransfer⟩
  · rw [hzero, hzero left, hzero right]
    exact cost_zero_le _
  · rw [htransfer, htransfer left, htransfer right]
    have hcombine := returnedCost_combine_le schema model hnonnegative outputType
      (left childContext) (right childContext)
    have houtput : 0 ≤ outputTypeCost schema model outputType :=
      (hnonnegative outputType.namedType).1
    apply transferBound_combine_le
    · rw [returnedValueBound_typeCost]
      exact Int.le_trans houtput (outputTypeCost_le_returnedTypeCost _ _ _ _)
    · rw [returnedValueBound_typeCost]
      exact Int.le_trans houtput (outputTypeCost_le_returnedTypeCost _ _ _ _)
    · rw [returnedValueBound_typeCost, returnedValueBound_typeCost,
        returnedValueBound_typeCost]
      exact hcombine.1
    · rw [returnedValueBound_fieldCost, returnedValueBound_fieldCost,
        returnedValueBound_fieldCost]
      exact hcombine.2

private theorem representedGroup_eq_fieldUseCostAtParentType
    (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (runtimeType : Name)
    (field : Execution.ExecutableField)
    (groups : List CollectedFieldGroup) (group : CollectedFieldGroup)
    (abstractChild : Summary) (inheritedSizedFields : List SizedField)
    (hgroup : group ∈ groups)
    (hconditions
      : TreeSummary.Syntactic.conditionsAllowGroupsAt variableValues runtimeType groups)
    (hmatch : TreeSummary.Syntactic.groupsRepresentField groups field)
    (hfieldArgumentsNodup : (field.arguments.map Argument.name).Nodup)
    : groupCost schema model variableValues group abstractChild inheritedSizedFields
        runtimeType
      = fieldUseCostAtParentTypeWithVariables schema model variableValues runtimeType
          abstractChild inheritedSizedFields field.fieldName field.arguments := by
  rcases hmatch group hgroup with
    ⟨hrepresentativeName, hrepresentativeArguments⟩
  have hruntimeType : runtimeType ∈ group.condition.possibleTypes :=
    List.contains_iff_mem.mp
      (Bool.and_eq_true_iff.mp (hconditions group hgroup)).1
  rw [groupCost_of_mem schema model variableValues group abstractChild
    inheritedSizedFields hruntimeType, hrepresentativeName]
  exact fieldUseCostAtParentTypeWithVariables_eq_of_argumentsEquivalent schema model
    variableValues runtimeType abstractChild inheritedSizedFields field.fieldName
    hfieldArgumentsNodup hrepresentativeArguments

private theorem representedGroups_capacity
    (schema : Schema) (model : CostModel)
    (hnonnegative : TypeCostsNonnegative schema model)
    (variableValues : Execution.VariableValues) (runtimeType : Name)
    (field : Execution.ExecutableField)
    (groups : List CollectedFieldGroup)
    (abstractChildren : CollectedFieldGroup -> Summary)
    (inheritedSizedFields : List SizedField)
    (hnonempty : groups ≠ [])
    (hconditions
      : TreeSummary.Syntactic.conditionsAllowGroupsAt variableValues runtimeType groups)
    (hmatch : TreeSummary.Syntactic.groupsRepresentField groups field)
    (hfieldArgumentsNodup : (field.arguments.map Argument.name).Nodup)
    : fieldUseCostAtParentTypeWithVariables schema model variableValues runtimeType
        (TreeSummary.Syntactic.foldChildSummaries
          (algebra schema model variableValues) abstractChildren groups)
        inheritedSizedFields field.fieldName field.arguments
      ≤ (TreeSummary.Syntactic.foldFieldGroups (algebra schema model variableValues)
          abstractChildren groups)
          inheritedSizedFields runtimeType := by
  induction groups with
  | nil => contradiction
  | cons group rest ih =>
      have hgroup := representedGroup_eq_fieldUseCostAtParentType schema model
        variableValues runtimeType field (group :: rest) group
        (abstractChildren group) inheritedSizedFields (by simp) hconditions hmatch
        hfieldArgumentsNodup
      cases rest with
      | nil =>
          have hchildren :
              TreeSummary.Syntactic.foldChildSummaries
                  (algebra schema model variableValues) abstractChildren [group]
                = abstractChildren group := by
            funext sizedFields currentType
            simp [TreeSummary.Syntactic.foldChildSummaries, algebra, cost_add_zero]
          rw [hchildren]
          change _ ≤ Bound.add
              (groupCost schema model variableValues group (abstractChildren group)
                inheritedSizedFields runtimeType)
              Bound.zero
          rw [cost_add_zero, hgroup]
          exact cost_le_refl _
      | cons next tail =>
          have hrest := ih (by simp) (by
            intro candidate hcandidate
            exact hconditions candidate (by simp [hcandidate])) (by
            intro candidate hcandidate
            exact hmatch candidate (by simp [hcandidate]))
          have hsplit := fieldUseCostAtParentTypeWithVariables_combine_le schema model
            hnonnegative variableValues runtimeType
            (abstractChildren group)
            (TreeSummary.Syntactic.foldChildSummaries
              (algebra schema model variableValues) abstractChildren (next :: tail))
            inheritedSizedFields field.fieldName field.arguments
          change fieldUseCostAtParentTypeWithVariables schema model variableValues
              runtimeType
              (fun sizedFields currentType =>
                Bound.add (abstractChildren group sizedFields currentType)
                  (TreeSummary.Syntactic.foldChildSummaries
                    (algebra schema model variableValues) abstractChildren (next :: tail)
                    sizedFields currentType))
              inheritedSizedFields field.fieldName field.arguments
            ≤ Bound.add
                (groupCost schema model variableValues group (abstractChildren group)
                  inheritedSizedFields runtimeType)
                (TreeSummary.Syntactic.foldFieldGroups
                  (algebra schema model variableValues) abstractChildren (next :: tail)
                  inheritedSizedFields runtimeType)
          rw [hgroup]
          exact cost_le_trans hsplit (cost_add_le_add (cost_le_refl _) hrest)

namespace Syntactic

def soundness (schema : Schema) (model : CostModel)
    (hnonnegative : TypeCostsNonnegative schema model)
    (variableValues : Execution.VariableValues)
    : TreeSummary.Syntactic.Soundness (concreteAlgebra schema model)
        (algebra schema model variableValues) schema variableValues :=
  {
    approximates := ResponseObservationBound
    concreteLawful := concreteAlgebra_lawful schema model
    abstractLawful := algebraLawful schema model variableValues
    empty_sound := empty_bound
    combine_sound := by
      intro concreteLeft abstractLeft concreteRight abstractRight hleft hright
      exact combine_bound hleft hright
    approximates_upward := by
      intro concreteValue abstractLower abstractUpper hlower hle sizedFields runtimeType
        hparents hadmissible
      exact actualCost_le_trans (hlower sizedFields runtimeType hparents hadmissible)
        (bound_toCost_le_toCost (hle sizedFields runtimeType))
    object_sound := by
      intro runtimeType fields abstractFields hparents hfields
      exact object_bound schema model runtimeType fields abstractFields hparents hfields
    field_sound := by
      intro parentType field definition value groups abstractChildren hnonempty hmatch
        hconditions _hdefinitions hargumentsNodup hlookup hobjects hchildren
      intro sizedFields runtimeType hparents hadmissible
      have hruntimeType := fieldObservation_parentType schema model _ _ _ runtimeType
        hparents
      simp only [resolvedFieldProvenance] at hruntimeType
      subst hruntimeType
      let combinedChildren :=
        TreeSummary.Syntactic.foldChildSummaries
          (algebra schema model variableValues) abstractChildren groups
      have hfield := responseFieldCost_le_fieldUseCostAtParentType schema model
        variableValues parentType field definition value combinedChildren sizedFields
        hlookup hobjects hchildren hadmissible
      have hfield' :
          ((concreteAlgebra schema model).field
              (resolvedFieldProvenance schema variableValues parentType definition field)
              value (foldAnnotatedResponseValue (concreteAlgebra schema model) value)).cost
              sizedFields
            ≤ (fieldUseCostAtParentTypeWithVariables schema model variableValues
                parentType combinedChildren sizedFields field.fieldName
                field.arguments).toCost := by
        simpa [concreteAlgebra, responseFieldObservation,
          fieldUseCostAtParentTypeWithVariables, hlookup]
          using hfield
      have hcapacity := representedGroups_capacity schema model hnonnegative variableValues
        parentType field groups abstractChildren sizedFields hnonempty
        hconditions hmatch hargumentsNodup
      exact actualCost_le_trans hfield' (bound_toCost_le_toCost hcapacity)
  }

-- Proof-local explicit-fuel form of `AnalysisWithVariablesSound`.
def AnalysisWithVariablesSoundWithFuel
    (schema : Schema) (model : CostModel) (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> TypeCostsNonnegative schema model
  -> ∀ (ObjectRef : Type) (resolvers : Execution.Resolvers ObjectRef)
        (variableValues : Execution.VariableValues) (fuel : Nat)
        (source : Execution.ResolverValue ObjectRef),
      ResponseWithinEstimatedSizes schema model
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
      -> actualCost schema model
            (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
              source)
          ≤ estimateOperationWithVariables schema model variableValues operation

theorem analysisWithVariablesSoundWithFuel
    (schema : Schema) (model : CostModel) (operation : Operation)
    : AnalysisWithVariablesSoundWithFuel schema model operation := by
  intro hschema hoperation hnonnegative ObjectRef resolvers variableValues fuel source
    hadmissible
  cases hcoerce : Execution.coerceVariableValues operation variableValues with
  | none =>
      simp only [executeQueryAnnotatedWithFuel, hcoerce, actualCost_requestError,
        Syntactic.estimateOperationWithVariables]
      exact estimate_le_refl Cost.zero
  | some coercedVariableValues =>
      have hrefinement :=
        TreeSummary.Syntactic.operationWithVariablesSoundWithFuel
          (concrete := concreteAlgebra schema model)
          (algebra schema model)
          (fun values => soundness schema model hnonnegative values) operation hschema
          hoperation ObjectRef resolvers variableValues coercedVariableValues fuel source
          hcoerce
      have hcost := actualCost_le_staticBound schema model
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
        ((TreeSummary.Syntactic.summarizeOperationWithVariables
          (algebra schema model) schema coercedVariableValues operation) []
          schema.queryType)
        (executeQueryAnnotatedWithFuel_rootShape schema resolvers variableValues operation
          fuel source)
        (hrefinement [] schema.queryType
          (executeQueryAnnotatedWithFuel_rootParentTypes schema model resolvers
            variableValues operation fuel source)
          hadmissible)
      simpa [ResponseWithinEstimatedSizes, actualCost,
        Internal.evaluateAnnotatedResponse, Syntactic.estimateOperationWithVariables,
        hcoerce] using hcost

theorem analysisWithVariablesSound
    (schema : Schema) (model : CostModel) (operation : Operation)
    : AnalysisWithVariablesSound schema model operation := by
  intro hschema hoperation hnonnegative ObjectRef resolvers variableValues source
    hadmissible
  exact analysisWithVariablesSoundWithFuel schema model operation hschema hoperation
    hnonnegative ObjectRef resolvers variableValues
    (Execution.executeQueryFuelBound schema operation) source hadmissible

end Syntactic

end StaticCost
end TreeSummary
end GraphQL
