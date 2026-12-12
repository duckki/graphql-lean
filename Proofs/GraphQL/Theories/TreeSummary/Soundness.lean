import GraphQL.Theories.TreeSummary.Soundness

/-! Backend-independent lemmas for tree-summary response folds. -/

namespace GraphQL
namespace TreeSummary

open GraphQL.Execution
open GraphQL.AnnotatedExecution

universe u v

def foldAnnotatedResponseValueResult (algebra : ConcreteAlgebra)
    : Result AnnotatedResponseValue -> algebra.Summary
  | .error _errors => algebra.empty
  | .ok (value, _errors) => foldAnnotatedResponseValue algebra value

def foldAnnotatedResponseValuesResult (algebra : ConcreteAlgebra)
    : Result (List AnnotatedResponseValue) -> algebra.Summary
  | .error _errors => algebra.empty
  | .ok (values, _errors) => foldAnnotatedResponseValues algebra values

def foldChildSummaryForValueResult (algebra : Algebra) (childSummary : algebra.Summary)
    : Result AnnotatedResponseValue -> algebra.Summary
  | .error _errors => algebra.empty
  | .ok (value, _errors) => foldChildSummaryForValue algebra childSummary value

def foldChildSummaryForValuesResult (algebra : Algebra) (childSummary : algebra.Summary)
    : Result (List AnnotatedResponseValue) -> algebra.Summary
  | .error _errors => algebra.empty
  | .ok (values, _errors) => foldChildSummaryForValues algebra childSummary values

private theorem result_combine_ok {α β γ : Type} {f : α -> β -> γ}
    {left : Result α} {right : Result β} {value : γ} {errors : Nat}
    (hcombine : Result.combine f left right = .ok (value, errors))
    : ∃ leftValue leftErrors rightValue rightErrors,
        left = .ok (leftValue, leftErrors)
        ∧ right = .ok (rightValue, rightErrors)
        ∧ value = f leftValue rightValue := by
  cases left with
  | error leftErrors =>
      cases right <;> simp [Result.combine] at hcombine
  | ok leftResult =>
      cases right with
      | error rightErrors => simp [Result.combine] at hcombine
      | ok rightResult =>
          rcases leftResult with ⟨leftValue, leftErrors⟩
          rcases rightResult with ⟨rightValue, rightErrors⟩
          simp only [Result.combine, Except.ok.injEq, Prod.mk.injEq] at hcombine
          exact ⟨leftValue, leftErrors, rightValue, rightErrors, rfl, rfl, hcombine.1.symm⟩

private theorem singleAnnotatedResponseFieldResult_parentTypes
    {schema : Schema} {variableValues : VariableValues} {definition : FieldDefinition}
    {parentType responseName : Name} {field : ExecutableField}
    {completed : Result AnnotatedResponseValue}
    {fields : List AnnotatedResponseField} {errors : Nat}
    (hresult
      : singleAnnotatedResponseFieldResult schema variableValues definition parentType
          responseName field completed
        = .ok (fields, errors))
    : ∀ resolved, resolved ∈ fields -> resolved.provenance.parentType = parentType := by
  rcases completed with ⟨value, valueErrors⟩ | completedErrors <;>
    simp [singleAnnotatedResponseFieldResult] at hresult
  rcases hresult with ⟨rfl, rfl⟩
  intro resolved hresolved
  simp at hresolved
  subst resolved
  rfl

/-- Execution resolves every field of a completed object at the object's runtime type, and
completes only objects whose runtime type the field's output type includes. -/
theorem executeQueryAnnotated_provenance {ObjectRef : Type} (schema : Schema)
    (resolvers : Resolvers ObjectRef) (variableValues : VariableValues)
    : (∀ fuel parentType source groups fields errors,
        executeQueryAnnotatedCollectedFields schema resolvers variableValues fuel
            parentType source groups
          = .ok (fields, errors)
        -> ∀ resolved, resolved ∈ fields -> resolved.provenance.parentType = parentType)
      ∧ (∀ fuel parentType source responseName executableFields fields errors,
          executeQueryAnnotatedField schema resolvers variableValues fuel parentType
              source responseName executableFields
            = .ok (fields, errors)
          -> ∀ resolved, resolved ∈ fields -> resolved.provenance.parentType = parentType)
      ∧ (∀ fuel fieldType executableFields value completed errors,
          completeAnnotatedResponseValue schema resolvers variableValues fuel fieldType
              executableFields value
            = .ok (completed, errors)
          -> responseValueObjectTypesIncluded schema fieldType.namedType completed)
      ∧ (∀ fuel itemType executableFields values completed errors,
          completeAnnotatedResponseValueList schema resolvers variableValues fuel itemType
              executableFields values
            = .ok (completed, errors)
          -> responseValuesObjectTypesIncluded schema itemType.namedType completed) := by
  refine executeQueryAnnotatedCollectedFields.mutual_induct schema resolvers
    variableValues
    (fun fuel parentType source groups =>
      ∀ fields errors,
        executeQueryAnnotatedCollectedFields schema resolvers variableValues fuel
            parentType source groups
          = .ok (fields, errors)
        -> ∀ resolved, resolved ∈ fields -> resolved.provenance.parentType = parentType)
    (fun fuel parentType source responseName executableFields =>
      ∀ fields errors,
        executeQueryAnnotatedField schema resolvers variableValues fuel parentType
            source responseName executableFields
          = .ok (fields, errors)
        -> ∀ resolved, resolved ∈ fields -> resolved.provenance.parentType = parentType)
    (fun fuel fieldType executableFields value =>
      ∀ completed errors,
        completeAnnotatedResponseValue schema resolvers variableValues fuel fieldType
            executableFields value
          = .ok (completed, errors)
        -> responseValueObjectTypesIncluded schema fieldType.namedType completed)
    (fun fuel itemType executableFields values =>
      ∀ completed errors,
        completeAnnotatedResponseValueList schema resolvers variableValues fuel itemType
            executableFields values
          = .ok (completed, errors)
        -> responseValuesObjectTypesIncluded schema itemType.namedType completed)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro fuel parentType source fields errors hresult resolved hresolved
    simp [executeQueryAnnotatedCollectedFields] at hresult
    rcases hresult with ⟨rfl, rfl⟩
    simp at hresolved
  · intro fuel parentType source responseName executableFields rest head_ih tail_ih fields
      errors hresult resolved hresolved
    rw [executeQueryAnnotatedCollectedFields] at hresult
    obtain ⟨headFields, headErrors, tailFields, tailErrors, hhead, htail, rfl⟩ :=
      result_combine_ok hresult
    rcases List.mem_append.mp hresolved with hmem | hmem
    · exact head_ih headFields headErrors hhead resolved hmem
    · exact tail_ih tailFields tailErrors htail resolved hmem
  · intro fuel parentType source responseName fields errors hresult
    simp [executeQueryAnnotatedField] at hresult
  · intro parentType source responseName field rest fields errors hresult
    simp [executeQueryAnnotatedField] at hresult
  · intro parentType source responseName field rest fuel hlookup fields errors hresult
    simp [executeQueryAnnotatedField, hlookup] at hresult
  · intro parentType source responseName field rest fuel definition hlookup hcoerce fields
      errors hresult
    simp only [executeQueryAnnotatedField, hlookup, hcoerce] at hresult
    exact singleAnnotatedResponseFieldResult_parentTypes hresult
  · intro parentType source responseName field rest fuel definition hlookup coerced hcoerce
      hresolve fields errors hresult
    simp only [executeQueryAnnotatedField, hlookup, hcoerce, hresolve] at hresult
    exact singleAnnotatedResponseFieldResult_parentTypes hresult
  · intro parentType source responseName field rest fuel definition hlookup coerced hcoerce
      resolved hresolve _complete_ih fields errors hresult
    simp only [executeQueryAnnotatedField, hlookup, hcoerce, hresolve] at hresult
    exact singleAnnotatedResponseFieldResult_parentTypes hresult
  · intro fieldType executableFields value completed errors hresult
    simp [completeAnnotatedResponseValue] at hresult
  · intro fuel inner executableFields value hfuel inner_ih completed errors hresult
    cases fuel with
    | zero => exact False.elim (hfuel rfl)
    | succ fuel =>
        simp only [completeAnnotatedResponseValue] at hresult
        unfold completeNonNullAnnotatedResponseValue at hresult
        split at hresult
        · simp at hresult
        · rename_i outcome outcomeErrors hinner
          split at hresult
          · simp at hresult
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hresult
            rcases hresult with ⟨rfl, rfl⟩
            simpa [TypeRef.namedType] using inner_ih outcome outcomeErrors hinner
  · intro fuel fieldType executableFields hnotNonNull completed errors hresult
    cases fieldType with
    | nonNull inner => exact False.elim (hnotNonNull inner rfl)
    | named typeName =>
        simp [completeAnnotatedResponseValue] at hresult
        rcases hresult with ⟨rfl, rfl⟩
        simp [responseValueObjectTypesIncluded]
    | list inner =>
        simp [completeAnnotatedResponseValue] at hresult
        rcases hresult with ⟨rfl, rfl⟩
        simp [responseValueObjectTypesIncluded]
  · intro fuel typeName executableFields value hcomposite completed errors hresult
    simp [completeAnnotatedResponseValue, hcomposite] at hresult
    rcases hresult with ⟨rfl, rfl⟩
    simp [responseValueObjectTypesIncluded]
  · intro fuel typeName executableFields value hnotComposite completed errors hresult
    simp [completeAnnotatedResponseValue, hnotComposite] at hresult
    rcases hresult with ⟨rfl, rfl⟩
    simp [responseValueObjectTypesIncluded]
  · intro fuel parentType executableFields runtimeType ref hinclude childGroups _child_ih
      completed errors hresult
    cases hchild
          : executeQueryAnnotatedCollectedFields schema resolvers variableValues fuel
              runtimeType (.object runtimeType ref) childGroups with
    | error childErrors =>
        simp [childGroups, completeAnnotatedResponseValue, hinclude, hchild,
          catchAnnotatedResponseBubbleAsNull] at hresult
        rcases hresult with ⟨rfl, rfl⟩
        simp [responseValueObjectTypesIncluded]
    | ok childResult =>
        simp [childGroups, completeAnnotatedResponseValue, hinclude, hchild,
          catchAnnotatedResponseBubbleAsNull] at hresult
        rcases hresult with ⟨rfl, rfl⟩
        simpa [responseValueObjectTypesIncluded, TypeRef.namedType] using hinclude
  · intro fuel parentType executableFields runtimeType ref hnotInclude completed errors
      hresult
    simp [completeAnnotatedResponseValue, hnotInclude] at hresult
    rcases hresult with ⟨rfl, rfl⟩
    simp [responseValueObjectTypesIncluded]
  · intro fuel inner executableFields values list_ih completed errors hresult
    simp only [completeAnnotatedResponseValue] at hresult
    unfold catchAnnotatedResponseBubbleAsNull at hresult
    split at hresult
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hresult
      rcases hresult with ⟨rfl, rfl⟩
      simp [responseValueObjectTypesIncluded]
    · rename_i outcome outcomeErrors hlist
      simp only [Except.ok.injEq, Prod.mk.injEq] at hresult
      rcases hresult with ⟨rfl, rfl⟩
      simpa [responseValueObjectTypesIncluded, TypeRef.namedType]
        using list_ih outcome outcomeErrors hlist
  · intro fuel typeName executableFields values completed errors hresult
    simp [completeAnnotatedResponseValue] at hresult
    rcases hresult with ⟨rfl, rfl⟩
    simp [responseValueObjectTypesIncluded]
  · intro fuel inner executableFields value hnotNull hnotList completed errors hresult
    cases value with
    | null => exact False.elim (hnotNull rfl)
    | list values => exact False.elim (hnotList values rfl)
    | scalar scalar =>
        simp [completeAnnotatedResponseValue] at hresult
        rcases hresult with ⟨rfl, rfl⟩
        simp [responseValueObjectTypesIncluded]
    | object runtimeType ref =>
        simp [completeAnnotatedResponseValue] at hresult
        rcases hresult with ⟨rfl, rfl⟩
        simp [responseValueObjectTypesIncluded]
  · intro fuel itemType executableFields completed errors hresult
    simp [completeAnnotatedResponseValueList] at hresult
    rcases hresult with ⟨rfl, rfl⟩
    simp [responseValuesObjectTypesIncluded]
  · intro fuel itemType executableFields value values head_ih tail_ih completed errors
      hresult
    rw [completeAnnotatedResponseValueList] at hresult
    obtain ⟨headValue, headErrors, tailValues, tailErrors, hhead, htail, rfl⟩ :=
      result_combine_ok hresult
    exact ⟨head_ih headValue headErrors hhead, tail_ih tailValues tailErrors htail⟩

/-- A completed field result returns only objects its named output type includes. -/
def responseValueResultObjectTypesIncluded (schema : Schema) (typeName : Name)
    : Result AnnotatedResponseValue -> Prop
  | .error _errors => True
  | .ok (value, _errors) => responseValueObjectTypesIncluded schema typeName value

theorem executeQueryAnnotatedCollectedFields_parentTypes {ObjectRef : Type}
    (schema : Schema) (resolvers : Resolvers ObjectRef) (variableValues : VariableValues)
    {fuel : Nat} {parentType : Name} {source : ResolverValue ObjectRef}
    {groups : List (Name × List ExecutableField)}
    {fields : List AnnotatedResponseField} {errors : Nat}
    (hresult
      : executeQueryAnnotatedCollectedFields schema resolvers variableValues fuel
          parentType source groups
        = .ok (fields, errors))
    : ∀ field, field ∈ fields -> field.provenance.parentType = parentType :=
  (executeQueryAnnotated_provenance schema resolvers variableValues).1
    fuel parentType source groups fields errors hresult

theorem completeAnnotatedResponseValue_objectTypesIncluded {ObjectRef : Type}
    (schema : Schema) (resolvers : Resolvers ObjectRef) (variableValues : VariableValues)
    (fuel : Nat) (fieldType : TypeRef) (fields : List ExecutableField)
    (value : ResolverValue ObjectRef)
    : responseValueResultObjectTypesIncluded schema fieldType.namedType
        (completeAnnotatedResponseValue schema resolvers variableValues fuel fieldType
          fields value) := by
  cases hcompleted
        : completeAnnotatedResponseValue schema resolvers variableValues fuel fieldType
            fields value with
  | error errors => trivial
  | ok completed =>
      rcases completed with ⟨completed, errors⟩
      exact (executeQueryAnnotated_provenance schema resolvers variableValues).2.2.1
        fuel fieldType fields value completed errors hcompleted

/-- A field that completes to null, or fails, returns no objects. -/
theorem nullOrErrorResult_objectTypesIncluded (schema : Schema) (outputType : TypeRef)
    : responseValueResultObjectTypesIncluded schema outputType.namedType
        (match outputType with
          | .nonNull _inner => .error 1
          | _ => .ok (.null, 1)) := by
  cases outputType <;>
    simp [responseValueResultObjectTypesIncluded, responseValueObjectTypesIncluded]

/-- With an identity object hook, the root fold is the ordinary value fold. -/
theorem foldAnnotatedResponse_eq_of_object_id (algebra : ConcreteAlgebra.{u})
    (hobject : ∀ runtimeType summary, algebra.object runtimeType summary = summary)
    (response : AnnotatedResponse)
    : foldAnnotatedResponse algebra response
      = foldAnnotatedResponseValue algebra response.data := by
  unfold foldAnnotatedResponse
  split <;> simp_all [foldAnnotatedResponseValue]

theorem foldAnnotatedResponseFields_append
    (algebra : ConcreteAlgebra.{u}) (lawful : algebra.Lawful)
    (left right : List AnnotatedResponseField)
    : foldAnnotatedResponseFields algebra (left ++ right)
      = algebra.combine (foldAnnotatedResponseFields algebra left)
          (foldAnnotatedResponseFields algebra right) := by
  induction left with
  | nil =>
      simpa [foldAnnotatedResponseFields]
        using (lawful.empty_combine (foldAnnotatedResponseFields algebra right)).symm
  | cons field rest ih =>
      cases field
      simp only [List.cons_append, foldAnnotatedResponseFields]
      rw [ih, lawful.combine_assoc]

namespace SoundnessCore

theorem empty_sound_any
    {concrete : ConcreteAlgebra.{u}} {abstract : Algebra.{v}}
    (soundness : SoundnessCore concrete abstract)
    (abstractValue : abstract.Summary)
    : soundness.approximates concrete.empty abstractValue :=
  soundness.approximates_upward concrete.empty abstract.empty abstractValue
    soundness.empty_sound (soundness.abstractLawful.empty_le abstractValue)

theorem combineFieldsResult_sound
    {concrete : ConcreteAlgebra.{u}} {abstract : Algebra.{v}}
    (soundness : SoundnessCore concrete abstract)
    (left right : Result (List AnnotatedResponseField))
    (abstractLeft abstractRight : abstract.Summary)
    (hleft
      : soundness.approximates
          (foldAnnotatedResponseFieldsResult concrete left) abstractLeft)
    (hright
      : soundness.approximates
          (foldAnnotatedResponseFieldsResult concrete right) abstractRight)
    : soundness.approximates
        (foldAnnotatedResponseFieldsResult concrete
          (Result.combine List.append left right))
        (abstract.combine abstractLeft abstractRight) := by
  cases left with
  | error leftErrors =>
      cases right <;> exact soundness.empty_sound_any _
  | ok left =>
      rcases left with ⟨leftFields, leftErrors⟩
      cases right with
      | error rightErrors => exact soundness.empty_sound_any _
      | ok right =>
          rcases right with ⟨rightFields, rightErrors⟩
          simp only [Result.combine, foldAnnotatedResponseFieldsResult] at hleft hright ⊢
          change soundness.approximates
            (foldAnnotatedResponseFields concrete (leftFields ++ rightFields))
            (abstract.combine abstractLeft abstractRight)
          rw [foldAnnotatedResponseFields_append concrete soundness.concreteLawful]
          exact soundness.combine_sound _ _ _ _ hleft hright

theorem combineValuesResult_sound
    {concrete : ConcreteAlgebra.{u}} {abstract : Algebra.{v}}
    (soundness : SoundnessCore concrete abstract)
    (left : Result AnnotatedResponseValue)
    (right : Result (List AnnotatedResponseValue))
    (abstractChild : abstract.Summary)
    (hleft
      : soundness.approximates (foldAnnotatedResponseValueResult concrete left)
          (foldChildSummaryForValueResult abstract abstractChild left))
    (hright
      : soundness.approximates (foldAnnotatedResponseValuesResult concrete right)
          (foldChildSummaryForValuesResult abstract abstractChild right))
    : let combined := Result.combine List.cons left right
      soundness.approximates (foldAnnotatedResponseValuesResult concrete combined)
        (foldChildSummaryForValuesResult abstract abstractChild combined) := by
  cases left with
  | error leftErrors =>
      cases right <;>
        simpa [Result.combine, foldAnnotatedResponseValuesResult,
          foldChildSummaryForValuesResult] using soundness.empty_sound
  | ok left =>
      rcases left with ⟨leftValue, leftErrors⟩
      cases right with
      | error rightErrors =>
          simpa [Result.combine, foldAnnotatedResponseValuesResult,
            foldChildSummaryForValuesResult] using soundness.empty_sound
      | ok right =>
          rcases right with ⟨rightValues, rightErrors⟩
          simp only [Result.combine, foldAnnotatedResponseValuesResult,
            foldChildSummaryForValuesResult, foldAnnotatedResponseValues,
            foldChildSummaryForValues]
          exact soundness.combine_sound _ _ _ _ hleft hright

theorem completeNonNullResult_sound
    {concrete : ConcreteAlgebra.{u}} {abstract : Algebra.{v}}
    (soundness : SoundnessCore concrete abstract)
    (completed : Result AnnotatedResponseValue)
    (abstractChild : abstract.Summary)
    (hcompleted
      : soundness.approximates (foldAnnotatedResponseValueResult concrete completed)
          (foldChildSummaryForValueResult abstract abstractChild completed))
    : soundness.approximates
        (foldAnnotatedResponseValueResult concrete
          (completeNonNullAnnotatedResponseValue completed))
        (foldChildSummaryForValueResult abstract abstractChild
          (completeNonNullAnnotatedResponseValue completed)) := by
  cases completed with
  | error errors =>
      simpa [completeNonNullAnnotatedResponseValue,
        foldAnnotatedResponseValueResult,
        foldChildSummaryForValueResult] using hcompleted
  | ok completed =>
      rcases completed with ⟨value, errors⟩
      cases value <;> cases errors <;>
        simp_all [completeNonNullAnnotatedResponseValue,
          foldAnnotatedResponseValueResult,
          foldChildSummaryForValueResult, foldAnnotatedResponseValue,
          foldChildSummaryForValue]
      all_goals exact soundness.empty_sound

end SoundnessCore
end TreeSummary
end GraphQL
