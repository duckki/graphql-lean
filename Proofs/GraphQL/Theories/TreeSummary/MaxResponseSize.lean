import GraphQL.Theories.TreeSummary.MaxResponseSize
import Proofs.GraphQL.SchemaWellFormedness.PossibleTypes
import Proofs.GraphQL.Theories.TreeSummary.AnnotationErasure
import Proofs.GraphQL.Theories.TreeSummary.ExactCasesOptimality

/-! Maximum-response-size soundness and local optimality.

The generic tree-summary theorem first bounds the concrete algebra over an annotated
response. This module then proves two analysis-specific refinement facts: uniformly
bounded resolver lists make the executed annotated response admissible, and erasing its
resolver-call annotations preserves the ordinary structural response size. The public
soundness theorem therefore mentions only resolvers and `Execution.Response`.

The exact-case optimality section separately proves that the response-size algebra's
four local transfers preserve feasible least bounds of its multiplicity semantics.
-/

namespace GraphQL
namespace TreeSummary
namespace MaxResponseSize

open GraphQL.AnnotatedExecution

open Execution
open GraphQL.TreeSummary.Syntactic
open TreeSummary.Optimality

-----------------------------------------------------------------------------------------
-- Concrete-algebra soundness obligations
-----------------------------------------------------------------------------------------

structure ResponseObservation where
  size : Nat
  admissible : Nat -> Prop

def ResponseObservation.empty : ResponseObservation :=
  { size := 0, admissible := fun _listSize => True }

def ResponseObservation.combine (left right : ResponseObservation)
    : ResponseObservation :=
  {
    size := left.size + right.size
    admissible := fun listSize => left.admissible listSize ∧ right.admissible listSize
  }

-- Analysis-specific multiplicity of values that can contain nested response fields.
-- Null and scalar values contribute no children; their containing response fields are
-- still counted by `responseFieldObservation` below.
mutual
  def responseValueChildMultiplicity : AnnotatedResponseValue -> Nat
    | .null => 0
    | .scalar _value => 0
    | .object _runtimeType _fields => 1
    | .list values => responseValuesChildMultiplicity values

  def responseValuesChildMultiplicity : List AnnotatedResponseValue -> Nat
    | [] => 0
    | value :: rest =>
        responseValueChildMultiplicity value + responseValuesChildMultiplicity rest
end

def responseFieldObservation (schema : Schema)
    (definition : ResolvedFieldProvenance) (value : AnnotatedResponseValue)
    (children : ResponseObservation)
    : ResponseObservation :=
  {
    size := 1 + children.size
    admissible :=
      fun listSize =>
        match schema.lookupField definition.parentType definition.fieldName with
        | none => children.admissible listSize
        | some schemaDefinition =>
            responseValueChildMultiplicity value
              ≤ max 1 (listMultiplier listSize schemaDefinition.outputType)
            ∧ children.admissible listSize
  }

abbrev concreteAlgebra (schema : Schema) : ConcreteAlgebra :=
  {
    Summary := ResponseObservation
    empty := .empty
    combine := ResponseObservation.combine
    field := responseFieldObservation schema
  }

def foldAnnotatedResponse (schema : Schema) (response : AnnotatedResponse)
    : ResponseObservation :=
  TreeSummary.foldAnnotatedResponse (concreteAlgebra schema) response

def annotatedSize (schema : Schema) (response : AnnotatedResponse) : Nat :=
  (foldAnnotatedResponse schema response).size

-- A variable request error returns null data, which has no response size.
theorem annotatedSize_requestError (schema : Schema)
    : annotatedSize schema { data := .null, errors := 1 } = 0 := by
  simp [annotatedSize, foldAnnotatedResponse, TreeSummary.foldAnnotatedResponse,
    foldAnnotatedResponseValue, ResponseObservation.empty]

-- Every response field encountered by the operation stays within the multiplicity used
-- by the static field rule, and every recursively observed child is likewise admissible.
def ResponseWithinListSize (schema : Schema) (listSize : Nat)
    (response : AnnotatedResponse)
    : Prop :=
  (foldAnnotatedResponse schema response).admissible listSize

def ResponseObservationBound
    (listSize : Nat) (concrete : ResponseObservation) (abstract : Nat)
    : Prop :=
  concrete.admissible listSize -> concrete.size ≤ abstract

theorem empty_bound (listSize : Nat) : ResponseObservationBound listSize .empty 0 := by
  intro _hadmissible
  exact Nat.le_refl 0

theorem combine_bound
    {listSize : Nat}
    {concreteLeft concreteRight : ResponseObservation}
    {abstractLeft abstractRight : Nat}
    (hleft : ResponseObservationBound listSize concreteLeft abstractLeft)
    (hright : ResponseObservationBound listSize concreteRight abstractRight)
    : ResponseObservationBound listSize
        (concreteLeft.combine concreteRight) (abstractLeft + abstractRight) := by
  intro hadmissible
  exact Nat.add_le_add (hleft hadmissible.1) (hright hadmissible.2)

theorem concreteAlgebra_lawful (schema : Schema) : (concreteAlgebra schema).Lawful := by
  constructor
  · intro left middle right
    cases left
    cases middle
    cases right
    simp [concreteAlgebra, ResponseObservation.combine, Nat.add_assoc, and_assoc]
  · intro value
    cases value
    simp [concreteAlgebra, ResponseObservation.empty, ResponseObservation.combine]
  · intro value
    cases value
    simp [concreteAlgebra, ResponseObservation.empty, ResponseObservation.combine]

theorem responseValueSize_toResponseValue (schema : Schema)
    (value : AnnotatedResponseValue)
    : responseValueSize value.toResponseValue
      = (foldAnnotatedResponseValue (concreteAlgebra schema) value).size := by
  apply AnnotatedResponseValue.rec
    (motive_1 := fun value =>
      responseValueSize value.toResponseValue
        = (foldAnnotatedResponseValue (concreteAlgebra schema) value).size)
    (motive_2 := fun field =>
      responseValueSize field.value.toResponseValue
        = (foldAnnotatedResponseValue
            (concreteAlgebra schema) field.value).size)
    (motive_3 := fun fields =>
      responseObjectFieldsSize (annotatedResponseFieldsToResponseFields fields)
        = (foldAnnotatedResponseFields (concreteAlgebra schema) fields).size)
    (motive_4 := fun values =>
      responseValuesSize (annotatedResponseValuesToResponseValues values)
        = (foldAnnotatedResponseValues (concreteAlgebra schema) values).size)
    (t := value)
  all_goals
    simp_all [AnnotatedResponseValue.toResponseValue,
      annotatedResponseFieldsToResponseFields, annotatedResponseValuesToResponseValues,
      responseValueSize, responseObjectFieldsSize, responseValuesSize,
      foldAnnotatedResponseValue, foldAnnotatedResponseFields,
      foldAnnotatedResponseValues, concreteAlgebra,
      ResponseObservation.combine, ResponseObservation.empty,
      AnnotatedResponseField.value]
  intro head _tail _hhead _htail
  cases head
  simp only [annotatedResponseFieldsToResponseFields, responseObjectFieldsSize,
    foldAnnotatedResponseFields, ResponseObservation.combine,
    responseFieldObservation]
  rw [_hhead, _htail]

-- Erasing resolver-call annotations preserves the structural response-size measure.
theorem actualSize_toResponse_eq_annotatedSize
    (schema : Schema) (response : AnnotatedResponse)
    : actualSize response.toResponse = annotatedSize schema response := by
  unfold annotatedSize MaxResponseSize.foldAnnotatedResponse
  rw [foldAnnotatedResponse_eq_of_object_id _ (fun _runtimeType _summary => rfl)]
  exact responseValueSize_toResponseValue schema response.data

private def annotatedFieldsResultAdmissible (schema : Schema) (listSize : Nat)
    : Result (List AnnotatedResponseField) -> Prop
  | .error _errors => True
  | .ok (fields, _errors) =>
      (foldAnnotatedResponseFields (concreteAlgebra schema) fields).admissible listSize

private def annotatedValueResultAdmissible (schema : Schema) (listSize : Nat)
    (fieldType : TypeRef)
    : Result AnnotatedResponseValue -> Prop
  | .error _errors => True
  | .ok (value, _errors) =>
      responseValueChildMultiplicity value ≤ max 1 (listMultiplier listSize fieldType)
      ∧ (foldAnnotatedResponseValue (concreteAlgebra schema) value).admissible listSize

private def annotatedValuesResultAdmissible (schema : Schema) (listSize length : Nat)
    (itemType : TypeRef)
    : Result (List AnnotatedResponseValue) -> Prop
  | .error _errors => True
  | .ok (values, _errors) =>
      responseValuesChildMultiplicity values
        ≤ length * max 1 (listMultiplier listSize itemType)
      ∧ (foldAnnotatedResponseValues (concreteAlgebra schema) values).admissible listSize

private theorem foldAnnotatedResponseFields_append_admissible
    (schema : Schema) (listSize : Nat)
    (left right : List AnnotatedResponseField)
    : (foldAnnotatedResponseFields (concreteAlgebra schema) (left ++ right)).admissible
        listSize
      ↔ (foldAnnotatedResponseFields (concreteAlgebra schema) left).admissible listSize
        ∧ (foldAnnotatedResponseFields (concreteAlgebra schema) right).admissible
            listSize := by
  induction left with
  | nil =>
      simp [foldAnnotatedResponseFields, concreteAlgebra, ResponseObservation.empty]
  | cons field rest ih =>
      cases field
      simp only [List.cons_append, foldAnnotatedResponseFields,
        ResponseObservation.combine]
      simp [ih, and_assoc]

private theorem one_le_listMultiplier_of_pos (listSize : Nat) (outputType : TypeRef)
    (hpositive : 0 < listSize)
    : 1 ≤ listMultiplier listSize outputType := by
  induction outputType with
  | named => simp [listMultiplier]
  | list inner ih =>
      simp only [listMultiplier]
      have hmul : 0 < listSize * listMultiplier listSize inner :=
        Nat.mul_pos hpositive (by omega)
      omega
  | nonNull inner ih => simpa [listMultiplier] using ih

private theorem length_mul_max_one_listMultiplier_le
    (listSize length : Nat) (outputType : TypeRef) (hlength : length ≤ listSize)
    : length * max 1 (listMultiplier listSize outputType)
      ≤ max 1 (listSize * listMultiplier listSize outputType) := by
  cases length with
  | zero => simp
  | succ length =>
      have hpositive : 0 < listSize := Nat.lt_of_lt_of_le (by omega) hlength
      have hmultiplier := one_le_listMultiplier_of_pos listSize outputType hpositive
      rw [Nat.max_eq_right hmultiplier]
      have hproduct : 1 ≤ listSize * listMultiplier listSize outputType := by
        have := Nat.mul_pos hpositive (by omega : 0 < listMultiplier listSize outputType)
        omega
      rw [Nat.max_eq_right hproduct]
      exact Nat.mul_le_mul_right (listMultiplier listSize outputType) hlength

private theorem annotatedExecution_admissible
    (schema : Schema) (listSize : Nat) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues)
    (hresolvers : ResolversRespectListSize listSize resolvers)
    : (∀ fuel parentType source groups,
        annotatedFieldsResultAdmissible schema listSize
          (executeQueryAnnotatedCollectedFields schema resolvers variableValues fuel
            parentType source groups))
      ∧ (∀ fuel parentType source responseName fields,
          annotatedFieldsResultAdmissible schema listSize
            (executeQueryAnnotatedField schema resolvers variableValues fuel parentType
              source responseName fields))
      ∧ (∀ fuel fieldType fields value,
          resolverValueListsBounded listSize value
          -> annotatedValueResultAdmissible schema listSize fieldType
              (completeAnnotatedResponseValue schema resolvers variableValues fuel
                fieldType fields value))
      ∧ (∀ fuel itemType fields values,
          resolverValuesListsBounded listSize values
          -> annotatedValuesResultAdmissible schema listSize values.length itemType
              (completeAnnotatedResponseValueList schema resolvers variableValues fuel
                itemType fields values)) := by
  apply executeQueryAnnotatedCollectedFields.mutual_induct schema resolvers variableValues
  case case1 =>
    simp [executeQueryAnnotatedCollectedFields, annotatedFieldsResultAdmissible,
      foldAnnotatedResponseFields, ResponseObservation.empty]
  case case2 =>
    intro fuel parentType source responseName fields rest field_ih rest_ih
    cases hfield
          : executeQueryAnnotatedField schema resolvers variableValues fuel parentType
              source responseName fields with
    | error fieldErrors =>
        cases hrest : executeQueryAnnotatedCollectedFields schema resolvers variableValues
            fuel parentType source rest <;>
          simp_all [executeQueryAnnotatedCollectedFields, annotatedFieldsResultAdmissible,
            Result.combine]
    | ok fieldResult =>
        rcases fieldResult with ⟨fieldValues, fieldErrors⟩
        cases hrest
              : executeQueryAnnotatedCollectedFields schema resolvers variableValues
                  fuel parentType source rest with
        | error restErrors =>
            simp_all [executeQueryAnnotatedCollectedFields,
              annotatedFieldsResultAdmissible, Result.combine]
        | ok restResult =>
            rcases restResult with ⟨restValues, restErrors⟩
            simp_all [executeQueryAnnotatedCollectedFields,
              annotatedFieldsResultAdmissible, Result.combine,
              foldAnnotatedResponseFields_append_admissible]
  case case3 =>
    simp [executeQueryAnnotatedField, annotatedFieldsResultAdmissible]
  case case4 =>
    simp [executeQueryAnnotatedField, annotatedFieldsResultAdmissible]
  case case5 =>
    intro parentType source responseName field rest fuel hlookup
    simp [executeQueryAnnotatedField, hlookup, annotatedFieldsResultAdmissible]
  case case6 =>
    intro parentType source responseName field rest fuel definition hlookup hcoerce
    cases htype : definition.outputType <;>
      simp [executeQueryAnnotatedField, hlookup, hcoerce, htype,
        singleAnnotatedResponseFieldResult, resolvedFieldProvenance,
        annotatedFieldsResultAdmissible,
        foldAnnotatedResponseFields, responseFieldObservation,
        ResponseObservation.combine, ResponseObservation.empty,
        foldAnnotatedResponseValue, responseValueChildMultiplicity]
  case case7 =>
    intro parentType source responseName field rest fuel definition hlookup coercedArguments hcoerce
      hresolve
    cases htype : definition.outputType <;>
      simp [executeQueryAnnotatedField, hlookup, hcoerce, hresolve, htype,
        singleAnnotatedResponseFieldResult, resolvedFieldProvenance,
        annotatedFieldsResultAdmissible,
        foldAnnotatedResponseFields, responseFieldObservation,
        ResponseObservation.combine, ResponseObservation.empty,
        foldAnnotatedResponseValue, responseValueChildMultiplicity]
  case case8 =>
    intro parentType source responseName field rest fuel definition hlookup coercedArguments hcoerce
      resolved hresolve complete_ih
    have hbounded : resolverValueListsBounded listSize resolved := by
      by_cases hmeta : field.fieldName = "__typename"
      · cases source <;>
          simp [resolveFieldValue, hmeta, resolveTypenameField] at hresolve
        cases hresolve
        trivial
      · exact hresolvers _ _ _ _ _ (by simpa [resolveFieldValue, hmeta] using hresolve)
    have hcomplete := complete_ih hbounded
    cases hcompleted
          : completeAnnotatedResponseValue schema resolvers variableValues fuel
              definition.outputType (field :: rest) resolved with
    | error errors =>
        simp_all [executeQueryAnnotatedField,
          singleAnnotatedResponseFieldResult, annotatedFieldsResultAdmissible]
    | ok completed =>
        rcases completed with ⟨value, errors⟩
        simp_all [executeQueryAnnotatedField,
          singleAnnotatedResponseFieldResult, resolvedFieldProvenance,
          annotatedFieldsResultAdmissible,
          foldAnnotatedResponseFields, concreteAlgebra, responseFieldObservation,
          ResponseObservation.combine, ResponseObservation.empty]
        assumption
  case case9 =>
    simp [completeAnnotatedResponseValue, annotatedValueResultAdmissible]
  case case10 =>
    intro fuel inner fields value hfuel complete_ih hsafe
    have hcomplete := complete_ih hsafe
    cases hcompleted
          : completeAnnotatedResponseValue schema resolvers variableValues fuel
              inner fields value with
    | error errors =>
        simp_all [completeAnnotatedResponseValue,
          completeNonNullAnnotatedResponseValue, annotatedValueResultAdmissible]
    | ok completed =>
        rcases completed with ⟨outcome, errors⟩
        cases outcome <;>
          simp_all [completeAnnotatedResponseValue,
            completeNonNullAnnotatedResponseValue, annotatedValueResultAdmissible,
            listMultiplier]
  case case11 =>
    intro fuel fieldType fields hnotNonNull _hsafe
    simp [completeAnnotatedResponseValue,
      annotatedValueResultAdmissible, responseValueChildMultiplicity,
      foldAnnotatedResponseValue, ResponseObservation.empty]
  case case12 =>
    intro fuel typeName fields value hcomposite _hsafe
    simp [completeAnnotatedResponseValue, hcomposite, annotatedValueResultAdmissible,
      responseValueChildMultiplicity, foldAnnotatedResponseValue,
      ResponseObservation.empty, listMultiplier]
  case case13 =>
    intro fuel typeName fields value hnotComposite _hsafe
    have hcomposite : (TypeRef.named typeName).isCompositeBool schema = false := by
      cases hvalue : (TypeRef.named typeName).isCompositeBool schema with
      | false => rfl
      | true => exact False.elim (hnotComposite hvalue)
    simp [completeAnnotatedResponseValue, hcomposite, annotatedValueResultAdmissible,
      responseValueChildMultiplicity, foldAnnotatedResponseValue,
      ResponseObservation.empty, listMultiplier]
  case case14 =>
    intro fuel parentType fields runtimeType ref hinclude childGroups child_ih _hsafe
    cases hcompleted
          : executeQueryAnnotatedCollectedFields schema resolvers variableValues
              fuel runtimeType (.object runtimeType ref) childGroups with
    | error errors =>
        have hcompleted' :
            executeQueryAnnotatedCollectedFields schema resolvers variableValues fuel
                runtimeType (.object runtimeType ref)
                (collectFields schema variableValues runtimeType
                  (.object runtimeType ref) (mergedFieldSelectionSet fields))
              = .error errors := by
          simpa [childGroups,
            NormalForm.collectSubfields_eq_collectFields_mergedFieldSelectionSet]
            using hcompleted
        simp_all [completeAnnotatedResponseValue,
          catchAnnotatedResponseBubbleAsNull, annotatedValueResultAdmissible,
          responseValueChildMultiplicity, foldAnnotatedResponseValue,
          ResponseObservation.empty, listMultiplier]
    | ok completed =>
        rcases completed with ⟨childFields, errors⟩
        have hcompleted' :
            executeQueryAnnotatedCollectedFields schema resolvers variableValues fuel
                runtimeType (.object runtimeType ref)
                (collectFields schema variableValues runtimeType
                  (.object runtimeType ref) (mergedFieldSelectionSet fields))
              = .ok (childFields, errors) := by
          simpa [childGroups,
            NormalForm.collectSubfields_eq_collectFields_mergedFieldSelectionSet]
            using hcompleted
        simp_all [completeAnnotatedResponseValue,
          catchAnnotatedResponseBubbleAsNull, annotatedValueResultAdmissible,
          responseValueChildMultiplicity, foldAnnotatedResponseValue,
          listMultiplier]
        simpa [annotatedFieldsResultAdmissible] using child_ih
  case case15 =>
    intro fuel parentType fields runtimeType ref hnotInclude _hsafe
    have hinclude : schema.typeIncludesObjectBool parentType runtimeType = false := by
      cases hvalue : schema.typeIncludesObjectBool parentType runtimeType with
      | false => rfl
      | true => exact False.elim (hnotInclude hvalue)
    simp [completeAnnotatedResponseValue, hinclude, annotatedValueResultAdmissible,
      responseValueChildMultiplicity, foldAnnotatedResponseValue,
      ResponseObservation.empty, listMultiplier]
  case case16 =>
    intro fuel inner fields values list_ih hsafe
    have hlist := list_ih hsafe.2
    cases hcompleted
          : completeAnnotatedResponseValueList schema resolvers variableValues
              fuel inner fields values with
    | error errors =>
        simp_all [completeAnnotatedResponseValue, catchAnnotatedResponseBubbleAsNull,
          annotatedValueResultAdmissible, responseValueChildMultiplicity,
          foldAnnotatedResponseValue,
          ResponseObservation.empty, listMultiplier]
    | ok completed =>
        rcases completed with ⟨completedValues, errors⟩
        simp_all [completeAnnotatedResponseValue, catchAnnotatedResponseBubbleAsNull,
          annotatedValueResultAdmissible, responseValueChildMultiplicity,
          foldAnnotatedResponseValue, listMultiplier]
        exact ⟨Nat.le_trans hlist.1
          (length_mul_max_one_listMultiplier_le listSize values.length inner hsafe.1),
          hlist.2⟩
  case case17 =>
    simp [completeAnnotatedResponseValue, annotatedValueResultAdmissible,
      responseValueChildMultiplicity, foldAnnotatedResponseValue,
      ResponseObservation.empty, listMultiplier]
  case case18 =>
    intro fuel inner fields value hnotNull hnotList _hsafe
    simp [completeAnnotatedResponseValue, annotatedValueResultAdmissible,
      responseValueChildMultiplicity, foldAnnotatedResponseValue,
      ResponseObservation.empty, listMultiplier]
  case case19 =>
    simp [completeAnnotatedResponseValueList, annotatedValuesResultAdmissible,
      responseValuesChildMultiplicity, foldAnnotatedResponseValues,
      ResponseObservation.empty]
  case case20 =>
    intro fuel itemType fields value values head_ih tail_ih hsafe
    have hhead := head_ih hsafe.1
    have htail := tail_ih hsafe.2
    cases hcompletedHead
          : completeAnnotatedResponseValue schema resolvers variableValues
              fuel itemType fields value with
    | error headErrors =>
        cases hcompletedTail : completeAnnotatedResponseValueList schema resolvers
            variableValues fuel itemType fields values <;>
          simp_all [completeAnnotatedResponseValueList, Result.combine,
            annotatedValuesResultAdmissible]
    | ok completedHead =>
        rcases completedHead with ⟨headValue, headErrors⟩
        cases hcompletedTail
              : completeAnnotatedResponseValueList schema resolvers
                  variableValues fuel itemType fields values with
        | error tailErrors =>
            simp_all [completeAnnotatedResponseValueList, Result.combine,
              annotatedValuesResultAdmissible]
        | ok completedTail =>
            rcases completedTail with ⟨tailValues, tailErrors⟩
            simp_all [completeAnnotatedResponseValueList, Result.combine,
              annotatedValuesResultAdmissible, responseValuesChildMultiplicity,
              foldAnnotatedResponseValues, concreteAlgebra,
              ResponseObservation.combine, Nat.add_mul]
            constructor
            · simpa [Nat.add_comm] using Nat.add_le_add hhead.1 htail.1
            · exact hhead.2

def algebraLawful (schema : Schema) (listSize : Nat) : (algebra schema listSize).Lawful :=
  {
    le := Nat.le
    le_refl := Nat.le_refl
    le_trans := fun _ _ _ => Nat.le_trans
    combine_assoc := Nat.add_assoc
    combine_comm := Nat.add_comm
    empty_combine := Nat.zero_add
    combine_empty := Nat.add_zero
    empty_le := Nat.zero_le
    combine_mono := fun _ _ _ _ => Nat.add_le_add
    le_join_left := Nat.le_max_left
    le_join_right := Nat.le_max_right
  }

/-- GraphQL output covariance preserves list-wrapper shape. Nullability and the named
output type may change, but neither affects `listMultiplier`. -/
theorem listMultiplier_eq_of_outputTypeSubtype (schema : Schema) (listSize : Nat)
    {implementation expected : TypeRef}
    (hsubtype : schema.outputTypeSubtype implementation expected)
    : listMultiplier listSize implementation = listMultiplier listSize expected := by
  induction implementation generalizing expected with
  | named implementationName =>
      cases expected with
      | named expectedName => rfl
      | list expectedInner => simp [Schema.outputTypeSubtype] at hsubtype
      | nonNull expectedInner => simp [Schema.outputTypeSubtype] at hsubtype
  | list implementationInner ih =>
      cases expected with
      | named expectedName => simp [Schema.outputTypeSubtype] at hsubtype
      | list expectedInner =>
          exact congrArg (fun multiplier => listSize * multiplier) (ih hsubtype)
      | nonNull expectedInner => simp [Schema.outputTypeSubtype] at hsubtype
  | nonNull implementationInner ih =>
      cases expected with
      | named expectedName =>
          apply ih
          simpa only [Schema.outputTypeSubtype] using hsubtype
      | list expectedInner =>
          apply ih
          simpa only [Schema.outputTypeSubtype] using hsubtype
      | nonNull expectedInner =>
          exact ih (expected := expectedInner)
            (by simpa only [Schema.outputTypeSubtype] using hsubtype)

private theorem foldlListMultiplier_eq_of_nonempty_constant (listSize value : Nat)
    (outputTypes : List TypeRef) (accumulator : Nat)
    (hnonempty : outputTypes ≠ [])
    (hconstant : ∀ outputType ∈ outputTypes, listMultiplier listSize outputType = value)
    : outputTypes.foldl
        (fun maximum outputType =>
          max maximum (listMultiplier listSize outputType))
        accumulator
      = max accumulator value := by
  induction outputTypes generalizing accumulator with
  | nil => contradiction
  | cons outputType rest ih =>
      have hhead := hconstant outputType (by simp)
      cases rest with
      | nil => simp [hhead]
      | cons next tail =>
          rw [List.foldl_cons, hhead]
          rw [ih (accumulator := max accumulator value)]
          · exact Nat.max_eq_left (Nat.le_max_right accumulator value)
          · simp
          · intro candidate hcandidate
            exact hconstant candidate (by simp [hcandidate])

/-- The reference all-runtime-parent implementation agrees with one validated field
definition whenever every possible runtime lookup exists and is covariant with it. -/
theorem fieldListMultiplierForAllDefinitions_eq_forDefinition
    (schema : Schema) (listSize : Nat)
    (group : CollectedFieldGroup) (definition : FieldDefinition)
    (hnonempty : group.condition.possibleTypes ≠ [])
    (hruntime
      : ∀ parentType ∈ group.condition.possibleTypes,
          ∃ implementation,
            schema.lookupField parentType group.representativeField.fieldName
              = some implementation
            ∧ schema.outputTypeSubtype implementation.outputType definition.outputType)
    : fieldListMultiplierForAllDefinitions schema listSize group
      = fieldListMultiplierForDefinition listSize definition := by
  have houtputNonempty : group.fieldOutputTypes schema ≠ [] := by
    cases hpossible : group.condition.possibleTypes with
    | nil => exact (hnonempty hpossible).elim
    | cons parentType rest =>
        rcases hruntime parentType (by simp [hpossible]) with
          ⟨implementation, hlookup, _hsubtype⟩
        simp [CollectedFieldGroup.fieldOutputTypes, hpossible, hlookup]
  have hconstant : ∀ outputType ∈ group.fieldOutputTypes schema,
      listMultiplier listSize outputType =
        listMultiplier listSize definition.outputType := by
    intro outputType houtput
    rcases List.mem_filterMap.mp houtput with
      ⟨parentType, hparentType, hfiltered⟩
    rcases hruntime parentType hparentType with
      ⟨implementation, hlookup, hsubtype⟩
    simp [hlookup] at hfiltered
    subst outputType
    exact listMultiplier_eq_of_outputTypeSubtype schema listSize hsubtype
  exact foldlListMultiplier_eq_of_nonempty_constant listSize
    (listMultiplier listSize definition.outputType)
    (group.fieldOutputTypes schema) 1 houtputNonempty hconstant

/-- The one-parent implementation agrees with any field definition to which every
possible runtime implementation is covariant. -/
theorem fieldListMultiplier_eq_forDefinition (schema : Schema) (listSize : Nat)
    (group : CollectedFieldGroup) (definition : FieldDefinition)
    (hnonempty : group.condition.possibleTypes ≠ [])
    (hruntime
      : ∀ parentType ∈ group.condition.possibleTypes,
          ∃ implementation,
            schema.lookupField parentType group.representativeField.fieldName
              = some implementation
            ∧ schema.outputTypeSubtype implementation.outputType definition.outputType)
    : fieldListMultiplier schema listSize group
      = fieldListMultiplierForDefinition listSize definition := by
  cases hpossible : group.condition.possibleTypes with
  | nil => exact (hnonempty hpossible).elim
  | cons parentType rest =>
      rcases hruntime parentType (by simp [hpossible]) with
        ⟨implementation, hlookup, hsubtype⟩
      simp only [fieldListMultiplier, hpossible, hlookup]
      rw [fieldListMultiplierForDefinition]
      rw [listMultiplier_eq_of_outputTypeSubtype schema listSize hsubtype]
      rfl

/-- The original all-parent fold equals the one-parent shortcut on a valid field group.
The premise is group-local: it does not choose or retain the source field's parent. -/
theorem fieldListMultiplierForAllDefinitions_eq_fieldListMultiplier
    (schema : Schema) (listSize : Nat)
    (group : CollectedFieldGroup)
    (hnonempty : group.condition.possibleTypes ≠ [])
    (hcompatible : group.FieldDefinitionsCompatible schema)
    : fieldListMultiplierForAllDefinitions schema listSize group
      = fieldListMultiplier schema listSize group := by
  rcases hcompatible with ⟨expectedOutputType, hruntime⟩
  let definition : FieldDefinition :=
    { name := group.representativeField.fieldName, outputType := expectedOutputType }
  rw [fieldListMultiplierForAllDefinitions_eq_forDefinition schema listSize group
    definition hnonempty hruntime]
  exact (fieldListMultiplier_eq_forDefinition schema listSize group definition
    hnonempty hruntime).symm

/-- Schema well-formedness discharges the group-local runtime-lookup premise when the
group's possible parents come from the selected field's static parent type. -/
theorem fieldListMultiplier_eq_forDefinition_of_schemaWellFormed
    (schema : Schema) (listSize : Nat) (group : CollectedFieldGroup)
    (staticParentType : Name) (definition : FieldDefinition)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hdefinition
      : schema.lookupField staticParentType group.representativeField.fieldName
        = some definition)
    (hpossible
      : ∀ parentType ∈ group.condition.possibleTypes,
          parentType ∈ schema.getPossibleTypes staticParentType)
    (hnonempty : group.condition.possibleTypes ≠ [])
    : fieldListMultiplier schema listSize group
      = fieldListMultiplierForDefinition listSize definition := by
  apply fieldListMultiplier_eq_forDefinition schema listSize group definition hnonempty
  intro parentType hparentType
  have hparentPossible := hpossible parentType hparentType
  rcases SchemaWellFormedness.schemaWellFormed_possibleObject_lookupField_exists
      hschema hparentPossible hdefinition with
    ⟨implementation, himplementation⟩
  exact ⟨implementation, himplementation,
    SchemaWellFormedness.schemaWellFormed_possibleObject_lookupField_outputTypeSubtype
      hschema hparentPossible hdefinition himplementation⟩

private theorem foldlListMultiplier_ge_accumulator (listSize : Nat)
    (outputTypes : List TypeRef) (accumulator : Nat)
    : accumulator
      ≤ outputTypes.foldl
          (fun maximum outputType =>
            max maximum (listMultiplier listSize outputType))
          accumulator := by
  induction outputTypes generalizing accumulator with
  | nil => exact Nat.le_refl _
  | cons outputType rest ih =>
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem listMultiplier_le_foldl_of_mem (listSize : Nat)
    (outputType : TypeRef) (outputTypes : List TypeRef) (accumulator : Nat)
    (hmem : outputType ∈ outputTypes)
    : listMultiplier listSize outputType
      ≤ outputTypes.foldl
          (fun maximum candidate =>
            max maximum (listMultiplier listSize candidate))
          accumulator := by
  induction outputTypes generalizing accumulator with
  | nil => simp at hmem
  | cons candidate rest ih =>
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl heq =>
          subst candidate
          exact Nat.le_trans (Nat.le_max_right _ _)
            (foldlListMultiplier_ge_accumulator listSize rest _)
      | inr hrest => exact ih _ hrest

theorem listMultiplier_le_fieldListMultiplierForAllDefinitions
    (schema : Schema) (listSize : Nat)
    (group : CollectedFieldGroup) (outputType : TypeRef)
    (hmem : outputType ∈ group.fieldOutputTypes schema)
    : listMultiplier listSize outputType
      ≤ fieldListMultiplierForAllDefinitions schema listSize group := by
  exact listMultiplier_le_foldl_of_mem listSize outputType
    (group.fieldOutputTypes schema) 1 hmem

theorem one_le_fieldListMultiplierForAllDefinitions (schema : Schema) (listSize : Nat)
    (group : CollectedFieldGroup)
    : 1 ≤ fieldListMultiplierForAllDefinitions schema listSize group := by
  exact foldlListMultiplier_ge_accumulator listSize (group.fieldOutputTypes schema) 1

theorem max_one_listMultiplier_le_fieldListMultiplierForAllDefinitions
    (schema : Schema) (listSize : Nat) (group : CollectedFieldGroup)
    (outputType : TypeRef) (hmem : outputType ∈ group.fieldOutputTypes schema)
    : max 1 (listMultiplier listSize outputType)
      ≤ fieldListMultiplierForAllDefinitions schema listSize group := by
  exact Nat.max_le.mpr
    ⟨one_le_fieldListMultiplierForAllDefinitions schema listSize group,
      listMultiplier_le_fieldListMultiplierForAllDefinitions schema listSize group
        outputType hmem
  ⟩

theorem max_one_listMultiplier_le_fieldListMultiplier
    (schema : Schema) (listSize : Nat) (group : CollectedFieldGroup)
    (outputType : TypeRef) (hmem : outputType ∈ group.fieldOutputTypes schema)
    (hcompatible : group.FieldDefinitionsCompatible schema)
    : max 1 (listMultiplier listSize outputType)
      ≤ fieldListMultiplier schema listSize group := by
  have hnonempty : group.condition.possibleTypes ≠ [] := by
    intro hempty
    simp [CollectedFieldGroup.fieldOutputTypes, hempty] at hmem
  rw [← fieldListMultiplierForAllDefinitions_eq_fieldListMultiplier schema
    listSize group hnonempty hcompatible]
  exact max_one_listMultiplier_le_fieldListMultiplierForAllDefinitions schema
    listSize group outputType hmem

mutual
  private theorem foldChildSummaryForValue_le_mul
      (schema : Schema) (listSize childSummary : Nat)
      (value : AnnotatedResponseValue)
      : Nat.le (foldChildSummaryForValue (algebra schema listSize) childSummary value)
          (responseValueChildMultiplicity value * childSummary) := by
    cases value with
    | null => simp [foldChildSummaryForValue, responseValueChildMultiplicity, algebra]
    | scalar value =>
        simp [foldChildSummaryForValue, responseValueChildMultiplicity, algebra]
    | object runtimeType fields =>
        simp [foldChildSummaryForValue, responseValueChildMultiplicity, algebra]
    | list values =>
        exact foldChildSummaryForValues_le_mul schema listSize childSummary values

  private theorem foldChildSummaryForValues_le_mul
      (schema : Schema) (listSize childSummary : Nat)
      (values : List AnnotatedResponseValue)
      : Nat.le (foldChildSummaryForValues (algebra schema listSize) childSummary values)
          (responseValuesChildMultiplicity values * childSummary) := by
    cases values with
    | nil => simp [foldChildSummaryForValues, responseValuesChildMultiplicity, algebra]
    | cons value rest =>
        exact Nat.le_trans
          (Nat.add_le_add
            (foldChildSummaryForValue_le_mul schema listSize childSummary value)
            (foldChildSummaryForValues_le_mul schema listSize childSummary rest))
          (by simp [responseValuesChildMultiplicity, Nat.add_mul])
end

namespace ExactCases

private theorem natBestBound_attains {outcomes : OutcomeSet Nat} {estimate : Nat}
    (hbest : BestBound Nat.le Nat.le outcomes estimate)
    : outcomes estimate := by
  by_cases hattained : outcomes estimate
  · exact hattained
  · cases estimate with
    | zero =>
        rcases hbest.feasible with ⟨outcome, houtcome⟩
        have hle := hbest.sound outcome houtcome
        have : outcome = 0 := Nat.eq_zero_of_le_zero hle
        exact False.elim (hattained (this ▸ houtcome))
    | succ predecessor =>
        have hupper : ∀ outcome, outcomes outcome -> outcome ≤ predecessor := by
          intro outcome houtcome
          have hle : outcome ≤ Nat.succ predecessor := hbest.sound outcome houtcome
          have hne : outcome ≠ Nat.succ predecessor := by
            intro heq
            subst outcome
            exact hattained houtcome
          exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hle hne)
        have hleast : Nat.succ predecessor ≤ predecessor :=
          hbest.least predecessor hupper
        exact False.elim (Nat.not_succ_le_self predecessor hleast)

-- The response-size transfer algebra computes feasible least bounds of its local
-- multiplicity semantics. Positivity of `listSize` is only needed when interpreting
-- the model as actual list cardinalities; the algebraic result is valid for every Nat.
private def bestTransferLaws (schema : Schema) (listSize : Nat)
    : TreeSummary.ExactCases.BestTransferLaws (outcomeSemantics schema listSize)
        (algebra schema listSize) Nat.le := by
  unfold outcomeSemantics algebra
  exact {
    approximates := Nat.le
    empty_best := by
      refine ⟨⟨0, rfl⟩, ?_, ?_⟩
      · intro concrete hconcrete
        simpa [OutcomeSet.singleton] using hconcrete
      · intro candidate hcandidate
        exact hcandidate 0 rfl
    combine_best := by
      intro left right abstractLeft abstractRight hleft hright
      refine ⟨?_, ?_, ?_⟩
      · rcases hleft.feasible with ⟨leftValue, hleftValue⟩
        rcases hright.feasible with ⟨rightValue, hrightValue⟩
        exact ⟨leftValue + rightValue,
          ⟨leftValue, rightValue, hleftValue, hrightValue, rfl⟩⟩
      · intro concrete hconcrete
        rcases hconcrete with
          ⟨leftValue, rightValue, hleftValue, hrightValue, rfl⟩
        exact Nat.add_le_add
          (hleft.sound leftValue hleftValue)
          (hright.sound rightValue hrightValue)
      · intro candidate hcandidate
        have hleftAttained := natBestBound_attains hleft
        have hrightAttained := natBestBound_attains hright
        exact hcandidate (abstractLeft + abstractRight)
          ⟨abstractLeft, abstractRight, hleftAttained, hrightAttained, rfl⟩
    field_best := by
      intro group children abstractChildren hchildren
      refine ⟨?_, ?_, ?_⟩
      · rcases hchildren.feasible with ⟨child, hchild⟩
        exact ⟨1, ⟨child, hchild, 0, Nat.zero_le _, by simp⟩⟩
      · intro concrete hconcrete
        rcases hconcrete with ⟨child, hchild, multiplicity, hmultiplicity, rfl⟩
        exact Nat.le_trans
          (Nat.add_le_add_left
            (Nat.mul_le_mul_left multiplicity (hchildren.sound child hchild)) 1)
          (Nat.add_le_add_left
            (Nat.mul_le_mul_right abstractChildren hmultiplicity) 1)
      · intro candidate hcandidate
        have hattained := natBestBound_attains hchildren
        exact hcandidate
          (1 + fieldListMultiplier schema listSize group * abstractChildren)
          ⟨abstractChildren, hattained,
            fieldListMultiplier schema listSize group, Nat.le_refl _, rfl⟩
    join_best := by
      intro left right abstractLeft abstractRight hleft hright
      refine ⟨?_, ?_, ?_⟩
      · rcases hleft.feasible with ⟨concrete, hconcrete⟩
        exact ⟨concrete, Or.inl hconcrete⟩
      · intro concrete hconcrete
        cases hconcrete with
        | inl hleftConcrete =>
            exact Nat.le_trans (hleft.sound concrete hleftConcrete)
              (Nat.le_max_left _ _)
        | inr hrightConcrete =>
            exact Nat.le_trans (hright.sound concrete hrightConcrete)
              (Nat.le_max_right _ _)
      · intro candidate hcandidate
        exact Nat.max_le.mpr
          ⟨hleft.least candidate fun concrete hconcrete =>
              hcandidate concrete (Or.inl hconcrete),
            hright.least candidate fun concrete hconcrete =>
              hcandidate concrete (Or.inr hconcrete)⟩
  }

-- Public witness: the exact response-size summary is the least bound of the local
-- multiplicity semantics, recursively through every child selection set.
theorem analysisOptimal (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisOptimal schema listSize operation := by
  simpa [AnalysisOptimal, estimateOperation, bestTransferLaws, outcomeSemantics, algebra]
    using TreeSummary.ExactCases.summarizeOperation_best
      (bestTransferLaws schema listSize) operation

-- Public witness for the variable-aware response-size optimality statement.
theorem analysisWithVariablesOptimal (schema : Schema) (listSize : Nat)
    (variableValues : Execution.VariableValues) (operation : Operation)
    : AnalysisWithVariablesOptimal schema listSize variableValues operation := by
  intro coercedVariableValues hcoerce
  simpa [estimateOperationWithVariables, hcoerce, bestTransferLaws, outcomeSemantics,
    algebra]
    using TreeSummary.ExactCases.summarizeOperationWithVariables_best
      (fun _values => algebra schema listSize) (schema := schema) coercedVariableValues
      operation (bestTransferLaws schema listSize)

theorem joinFactoringLaws (schema : Schema) (listSize : Nat)
    : TreeSummary.ExactCases.JoinFactoringLaws (algebra schema listSize)
        (algebraLawful schema listSize) := by
  unfold algebra
  exact {
    join_le := fun _ _ _ hleft hright => Nat.max_le.mpr ⟨hleft, hright⟩
    combine_join_le := by
      intro left right other
      change max left right + other ≤ max (left + other) (right + other)
      by_cases hle : left ≤ right
      · rw [Nat.max_eq_right hle,
          Nat.max_eq_right (Nat.add_le_add_right hle other)]
        exact Nat.le_refl _
      · have hge : right ≤ left := Nat.le_of_not_ge hle
        rw [Nat.max_eq_left hge,
          Nat.max_eq_left (Nat.add_le_add_right hge other)]
        exact Nat.le_refl _
    field_join_le := by
      intro group left right
      change 1 + fieldListMultiplier schema listSize group * max left right
        ≤ max (1 + fieldListMultiplier schema listSize group * left)
            (1 + fieldListMultiplier schema listSize group * right)
      by_cases hle : left ≤ right
      · rw [Nat.max_eq_right hle,
          Nat.max_eq_right (Nat.add_le_add_left
            (Nat.mul_le_mul_left (fieldListMultiplier schema listSize group) hle) 1)]
        exact Nat.le_refl _
      · have hge : right ≤ left := Nat.le_of_not_ge hle
        rw [Nat.max_eq_left hge,
          Nat.max_eq_left (Nat.add_le_add_left
            (Nat.mul_le_mul_left (fieldListMultiplier schema listSize group) hge) 1)]
        exact Nat.le_refl _
  }

def soundness (schema : Schema) (listSize : Nat)
    (variableValues : Execution.VariableValues)
    : TreeSummary.ExactCases.SoundnessWithFactoring (concreteAlgebra schema)
        (algebra schema listSize) schema variableValues :=
  {
    approximates := ResponseObservationBound listSize
    concreteLawful := concreteAlgebra_lawful schema
    abstractLawful := algebraLawful schema listSize
    joinFactoringLaws := joinFactoringLaws schema listSize
    empty_sound := empty_bound listSize
    combine_sound := by
      intro concreteLeft abstractLeft concreteRight abstractRight hleft hright
      exact combine_bound hleft hright
    approximates_upward := by
      intro concreteValue abstractLower abstractUpper hlower hle hadmissible
      exact Nat.le_trans (hlower hadmissible) hle
    field_sound := by
      intro group parentType _field schemaDefinition value abstractChildren
        _hrepresentative _hparent _harguments hlookup houtput hcompatible _hobjects hchildren
      generalize foldAnnotatedResponseValue (concreteAlgebra schema) value = children
        at hchildren ⊢
      intro hadmissible
      have hadmissible' :
          responseValueChildMultiplicity value
                ≤ max 1 (listMultiplier listSize schemaDefinition.outputType)
            ∧ children.admissible listSize := by
        simpa [concreteAlgebra, responseFieldObservation, resolvedFieldProvenance,
          hlookup]
          using hadmissible
      have hchild := Nat.le_trans (hchildren hadmissible'.2)
        (foldChildSummaryForValue_le_mul schema listSize abstractChildren value)
      have hmultiplier := Nat.le_trans hadmissible'.1
        (max_one_listMultiplier_le_fieldListMultiplier schema listSize group
          schemaDefinition.outputType houtput hcompatible)
      exact Nat.add_le_add_left
        (Nat.le_trans hchild
          (Nat.mul_le_mul_right abstractChildren hmultiplier)) 1
  }

end ExactCases

private def foldChildSummariesNat (schema : Schema) (listSize : Nat)
    (abstractChildren : CollectedFieldGroup -> Nat)
    (groups : List CollectedFieldGroup)
    : Nat :=
  foldChildSummaries (algebra schema listSize) abstractChildren groups

private def foldFieldGroupsNat (schema : Schema) (listSize : Nat)
    (abstractChildren : CollectedFieldGroup -> Nat)
    (groups : List CollectedFieldGroup)
    : Nat :=
  foldFieldGroups (algebra schema listSize) abstractChildren groups

private theorem summarizedGroups_capacity
    (schema : Schema) (listSize instanceCount : Nat)
    (abstractChildren : CollectedFieldGroup -> Nat)
    (groups : List CollectedFieldGroup)
    (hmultiplier
      : ∀ group,
          group ∈ groups -> instanceCount ≤ fieldListMultiplier schema listSize group)
    : groups.length
        + instanceCount * foldChildSummariesNat schema listSize abstractChildren groups
      ≤ foldFieldGroupsNat schema listSize abstractChildren groups := by
  induction groups with
  | nil => simp [foldChildSummariesNat, foldFieldGroupsNat, foldChildSummaries,
      foldFieldGroups, algebra]
  | cons group rest ih =>
      have hgroup := hmultiplier group (by simp)
      have hrest := ih (by
        intro candidate hcandidate
        exact hmultiplier candidate (by simp [hcandidate]))
      simp only [List.length_cons, foldChildSummariesNat, foldFieldGroupsNat,
        foldChildSummaries, foldFieldGroups, algebra]
      change rest.length + 1
          + instanceCount
          * (abstractChildren group
              + foldChildSummariesNat schema listSize abstractChildren rest)
        ≤ (1 + fieldListMultiplier schema listSize group
              * abstractChildren group)
            + foldFieldGroupsNat schema listSize abstractChildren rest
      rw [Nat.mul_add]
      have hchild := Nat.mul_le_mul_right
        (abstractChildren group)
        hgroup
      have hcombined := Nat.add_le_add (Nat.add_le_add_left hchild 1) hrest
      omega

namespace Syntactic

def soundness (schema : Schema) (listSize : Nat)
    (variableValues : Execution.VariableValues)
    : TreeSummary.Syntactic.Soundness (concreteAlgebra schema)
        (algebra schema listSize) schema variableValues :=
  {
    approximates := ResponseObservationBound listSize
    concreteLawful := concreteAlgebra_lawful schema
    abstractLawful := algebraLawful schema listSize
    empty_sound := empty_bound listSize
    combine_sound := by
      intro concreteLeft abstractLeft concreteRight abstractRight hleft hright
      exact combine_bound hleft hright
    approximates_upward := by
      intro concreteValue abstractLower abstractUpper hlower hle hadmissible
      exact Nat.le_trans (hlower hadmissible) hle
    field_sound := by
      intro parentType field definition value groups abstractChildren hnonempty hmatch
        hconditions hdefinitions _harguments hlookup _hobjects hchildren
      generalize foldAnnotatedResponseValue (concreteAlgebra schema) value = children
        at hchildren ⊢
      intro hadmissible
      have hadmissible' :
          responseValueChildMultiplicity value
                ≤ max 1 (listMultiplier listSize definition.outputType)
            ∧ children.admissible listSize := by
        simpa [concreteAlgebra, responseFieldObservation, resolvedFieldProvenance,
          hlookup]
          using hadmissible
      have hchild := Nat.le_trans (hchildren hadmissible'.2)
        (foldChildSummaryForValue_le_mul schema listSize
          (foldChildSummariesNat schema listSize abstractChildren groups) value)
      have hmultipliers : ∀ group,
          group ∈ groups
          -> responseValueChildMultiplicity value
            ≤ fieldListMultiplier schema listSize group := by
        intro group hgroup
        have hrepresentative :=
          representativeMatches_of_groupsRepresentField groups field hmatch group hgroup
        have hlookupRepresentative :
            schema.lookupField parentType group.representativeField.fieldName
              = some definition := by
          rw [hrepresentative.1]
          exact hlookup
        have houtput :=
          CollectedFieldGroup.representativeOutputType_mem_fieldOutputTypes schema
            variableValues parentType group definition (hconditions group hgroup)
            hlookupRepresentative
        exact Nat.le_trans hadmissible'.1
          (max_one_listMultiplier_le_fieldListMultiplier schema listSize group
            definition.outputType houtput (hdefinitions group hgroup))
      have hcapacity := summarizedGroups_capacity schema listSize
        (responseValueChildMultiplicity value) abstractChildren groups hmultipliers
      have hlength : 1 ≤ groups.length := by
        exact List.length_pos_iff.mpr hnonempty
      have hbeforeCapacity
          : 1 + children.size
            ≤ groups.length
              + responseValueChildMultiplicity value
                * foldChildSummariesNat schema listSize abstractChildren groups := by
        exact Nat.add_le_add hlength hchild
      exact Nat.le_trans hbeforeCapacity hcapacity
  }

end Syntactic

-- The resolver-level list bound is stronger than the concrete algebra's admissibility
-- predicate on the particular annotated response produced by execution.
theorem executeQueryAnnotatedWithFuel_responseWithinListSize
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (resolvers : Resolvers ObjectRef) (variableValues : VariableValues)
    (fuel : Nat) (source : ResolverValue ObjectRef)
    (hresolvers : ResolversRespectListSize listSize resolvers)
    : ResponseWithinListSize schema listSize
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source) := by
  rcases hcoerce : coerceVariableValues operation variableValues with _ | coercedValues
  · simp [ResponseWithinListSize, MaxResponseSize.foldAnnotatedResponse,
      TreeSummary.foldAnnotatedResponse, executeQueryAnnotatedWithFuel, hcoerce,
      foldAnnotatedResponseValue, ResponseObservation.empty]
  obtain rfl := Execution.coerceVariableValues_eq_some hcoerce
  let coercedVariableValues := applyVariableDefaults operation variableValues
  let groups :=
    collectFields schema coercedVariableValues (operation.rootType schema) source
      operation.selectionSet
  have hfields :=
    (annotatedExecution_admissible schema listSize resolvers coercedVariableValues
      hresolvers).1 fuel (operation.rootType schema) source groups
  cases hroot : rootSourceAppliesBool schema operation source with
  | false =>
      simp [ResponseWithinListSize, MaxResponseSize.foldAnnotatedResponse,
        TreeSummary.foldAnnotatedResponse, executeQueryAnnotatedWithFuel, hcoerce, hroot,
        foldAnnotatedResponseValue, ResponseObservation.empty]
  | true =>
      cases hresult
            : executeQueryAnnotatedCollectedFields schema resolvers
                coercedVariableValues fuel (operation.rootType schema) source groups with
      | error errors =>
          simp [ResponseWithinListSize, MaxResponseSize.foldAnnotatedResponse,
            TreeSummary.foldAnnotatedResponse, executeQueryAnnotatedWithFuel, hcoerce, hroot,
            coercedVariableValues, groups, hresult, foldAnnotatedResponseValue,
            ResponseObservation.empty]
      | ok completed =>
          rcases completed with ⟨fields, errors⟩
          rw [hresult] at hfields
          simpa [ResponseWithinListSize, MaxResponseSize.foldAnnotatedResponse,
            TreeSummary.foldAnnotatedResponse, executeQueryAnnotatedWithFuel, hcoerce, hroot,
            coercedVariableValues, groups, hresult, annotatedFieldsResultAdmissible,
            foldAnnotatedResponseValue] using hfields

theorem executeQueryAnnotated_responseWithinListSize
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (resolvers : Resolvers ObjectRef) (variableValues : VariableValues)
    (source : ResolverValue ObjectRef)
    (hresolvers : ResolversRespectListSize listSize resolvers)
    : ResponseWithinListSize schema listSize
        (executeQueryAnnotated schema resolvers variableValues operation source) := by
  exact executeQueryAnnotatedWithFuel_responseWithinListSize schema listSize operation
    resolvers variableValues (executeQueryFuelBound schema operation) source hresolvers

namespace ExactCases

theorem algebraSoundWithFuel (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (fuel : Nat) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
            source))
    : annotatedSize schema
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
      ≤ estimateOperation schema listSize operation := by
  have hrefinement :=
    TreeSummary.ExactCases.SoundnessWithFactoring.executeQueryAnnotatedWithFuel_sound
      operation
      resolvers variableValues
      (soundness schema listSize
        (Execution.applyVariableDefaults operation variableValues))
      fuel source hschema hoperation
  simpa [ResponseWithinListSize, annotatedSize, MaxResponseSize.foldAnnotatedResponse,
    estimateOperation, MaxResponseSize.ExactCases.estimateOperation]
    using hrefinement hadmissible

theorem algebraSound (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotated schema resolvers variableValues operation source))
    : annotatedSize schema
        (executeQueryAnnotated schema resolvers variableValues operation source)
      ≤ estimateOperation schema listSize operation := by
  exact algebraSoundWithFuel schema listSize operation hschema hoperation ObjectRef resolvers
    variableValues (Execution.executeQueryFuelBound schema operation) source hadmissible

-- Proof-local explicit-fuel form of `AnalysisSound`.
def AnalysisSoundWithFuel (schema : Schema) (listSize : Nat) (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> ∀ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
        (variableValues : VariableValues) (fuel : Nat)
        (source : ResolverValue ObjectRef),
      ResolversRespectListSize listSize resolvers
      -> actualSize
            (executeQueryWithFuel schema resolvers variableValues operation fuel source)
          ≤ estimateOperation schema listSize operation

theorem analysisSoundWithFuel (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisSoundWithFuel schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues fuel source hresolvers
  have hbound := algebraSoundWithFuel schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues fuel source
    (executeQueryAnnotatedWithFuel_responseWithinListSize schema listSize operation
      resolvers variableValues fuel source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotatedWithFuel_toResponse] using hbound

theorem analysisSound (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisSound schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues source hresolvers
  have hbound := algebraSound schema listSize operation hschema hoperation ObjectRef
    resolvers variableValues source
    (executeQueryAnnotated_responseWithinListSize schema listSize operation resolvers
      variableValues source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotated_toResponse] using hbound

theorem algebraWithVariablesSoundWithFuel
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (fuel : Nat) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
            source))
    : annotatedSize schema
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
      ≤ estimateOperationWithVariables schema listSize variableValues operation := by
  cases hcoerce : Execution.coerceVariableValues operation variableValues with
  | none =>
      simp [executeQueryAnnotatedWithFuel, hcoerce, annotatedSize_requestError]
  | some coercedVariableValues =>
      have hrefinement :=
        TreeSummary.ExactCases.operationWithVariablesSoundWithFuel
          (fun _values => algebra schema listSize)
          (fun values => (soundness schema listSize values).toSoundness)
          operation hschema hoperation ObjectRef resolvers variableValues
          coercedVariableValues fuel source hcoerce
      simpa [ResponseWithinListSize, annotatedSize, MaxResponseSize.foldAnnotatedResponse,
        estimateOperationWithVariables, hcoerce]
        using hrefinement hadmissible

theorem algebraWithVariablesSound
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotated schema resolvers variableValues operation source))
    : annotatedSize schema
        (executeQueryAnnotated schema resolvers variableValues operation source)
      ≤ estimateOperationWithVariables schema listSize variableValues operation := by
  exact algebraWithVariablesSoundWithFuel schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues (Execution.executeQueryFuelBound schema operation)
    source hadmissible

-- Proof-local explicit-fuel form of `AnalysisWithVariablesSound`.
def AnalysisWithVariablesSoundWithFuel
    (schema : Schema) (listSize : Nat) (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> ∀ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
        (variableValues : VariableValues) (fuel : Nat)
        (source : ResolverValue ObjectRef),
      ResolversRespectListSize listSize resolvers
      -> actualSize
            (executeQueryWithFuel schema resolvers variableValues operation fuel source)
          ≤ estimateOperationWithVariables schema listSize variableValues operation

theorem analysisWithVariablesSoundWithFuel
    (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisWithVariablesSoundWithFuel schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues fuel source hresolvers
  have hbound := algebraWithVariablesSoundWithFuel schema listSize operation hschema
    hoperation ObjectRef resolvers variableValues fuel source
    (executeQueryAnnotatedWithFuel_responseWithinListSize schema listSize operation
      resolvers variableValues fuel source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotatedWithFuel_toResponse] using hbound

theorem analysisWithVariablesSound
    (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisWithVariablesSound schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues source hresolvers
  have hbound := algebraWithVariablesSound schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues source
    (executeQueryAnnotated_responseWithinListSize schema listSize operation resolvers
      variableValues source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotated_toResponse] using hbound

end ExactCases

namespace Syntactic

theorem algebraSoundWithFuel
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (fuel : Nat) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
            source))
    : annotatedSize schema
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
      ≤ estimateOperation schema listSize operation := by
  have hrefinement :=
    _root_.GraphQL.TreeSummary.Syntactic.operationSoundWithFuel
      (fun values => soundness schema listSize values)
      hschema hoperation ObjectRef resolvers variableValues fuel source
  simpa [ResponseWithinListSize, annotatedSize, MaxResponseSize.foldAnnotatedResponse,
    estimateOperation]
    using hrefinement hadmissible

theorem algebraSound
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotated schema resolvers variableValues operation source))
    : annotatedSize schema
        (executeQueryAnnotated schema resolvers variableValues operation source)
      ≤ estimateOperation schema listSize operation := by
  exact algebraSoundWithFuel schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues (Execution.executeQueryFuelBound schema operation)
    source hadmissible

-- Proof-local explicit-fuel form of `AnalysisSound`.
def AnalysisSoundWithFuel (schema : Schema) (listSize : Nat) (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> ∀ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
        (variableValues : VariableValues) (fuel : Nat)
        (source : ResolverValue ObjectRef),
      ResolversRespectListSize listSize resolvers
      -> actualSize
            (executeQueryWithFuel schema resolvers variableValues operation fuel source)
          ≤ estimateOperation schema listSize operation

theorem analysisSoundWithFuel (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisSoundWithFuel schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues fuel source hresolvers
  have hbound := algebraSoundWithFuel schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues fuel source
    (executeQueryAnnotatedWithFuel_responseWithinListSize schema listSize operation
      resolvers variableValues fuel source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotatedWithFuel_toResponse] using hbound

theorem analysisSound (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisSound schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues source hresolvers
  have hbound := algebraSound schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues source
    (executeQueryAnnotated_responseWithinListSize schema listSize operation resolvers
      variableValues source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotated_toResponse] using hbound

theorem algebraWithVariablesSoundWithFuel
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (fuel : Nat) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
            source))
    : annotatedSize schema
        (executeQueryAnnotatedWithFuel schema resolvers variableValues operation fuel
          source)
      ≤ estimateOperationWithVariables schema listSize variableValues operation := by
  cases hcoerce : Execution.coerceVariableValues operation variableValues with
  | none =>
      simp [executeQueryAnnotatedWithFuel, hcoerce, annotatedSize_requestError]
  | some coercedVariableValues =>
      have hrefinement :=
        _root_.GraphQL.TreeSummary.Syntactic.operationWithVariablesSoundWithFuel
          (concrete := concreteAlgebra schema)
          (fun _values => algebra schema listSize)
          (fun values => soundness schema listSize values) operation hschema hoperation
          ObjectRef resolvers variableValues coercedVariableValues fuel source hcoerce
      simpa [ResponseWithinListSize, annotatedSize, MaxResponseSize.foldAnnotatedResponse,
        estimateOperationWithVariables, hcoerce]
        using hrefinement hadmissible

theorem algebraWithVariablesSound
    (schema : Schema) (listSize : Nat) (operation : Operation)
    (hschema : SchemaWellFormedness.schemaWellFormed schema)
    (hoperation : Validation.operationDefinitionValid schema operation)
    (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
    (variableValues : VariableValues) (source : ResolverValue ObjectRef)
    (hadmissible
      : ResponseWithinListSize schema listSize
          (executeQueryAnnotated schema resolvers variableValues operation source))
    : annotatedSize schema
        (executeQueryAnnotated schema resolvers variableValues operation source)
      ≤ estimateOperationWithVariables schema listSize variableValues operation := by
  exact algebraWithVariablesSoundWithFuel schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues (Execution.executeQueryFuelBound schema operation)
    source hadmissible

-- Proof-local explicit-fuel form of `AnalysisWithVariablesSound`.
def AnalysisWithVariablesSoundWithFuel
    (schema : Schema) (listSize : Nat) (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> ∀ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
        (variableValues : VariableValues) (fuel : Nat)
        (source : ResolverValue ObjectRef),
      ResolversRespectListSize listSize resolvers
      -> actualSize
            (executeQueryWithFuel schema resolvers variableValues operation fuel source)
          ≤ estimateOperationWithVariables schema listSize variableValues operation

theorem analysisWithVariablesSoundWithFuel
    (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisWithVariablesSoundWithFuel schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues fuel source hresolvers
  have hbound := algebraWithVariablesSoundWithFuel schema listSize operation hschema
    hoperation ObjectRef resolvers variableValues fuel source
    (executeQueryAnnotatedWithFuel_responseWithinListSize schema listSize operation
      resolvers variableValues fuel source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotatedWithFuel_toResponse] using hbound

theorem analysisWithVariablesSound
    (schema : Schema) (listSize : Nat) (operation : Operation)
    : AnalysisWithVariablesSound schema listSize operation := by
  intro hschema hoperation ObjectRef resolvers variableValues source hresolvers
  have hbound := algebraWithVariablesSound schema listSize operation hschema hoperation
    ObjectRef resolvers variableValues source
    (executeQueryAnnotated_responseWithinListSize schema listSize operation resolvers
      variableValues source hresolvers)
  rw [← actualSize_toResponse_eq_annotatedSize schema] at hbound
  simpa [executeQueryAnnotated_toResponse] using hbound

end Syntactic

end MaxResponseSize
end TreeSummary
end GraphQL
