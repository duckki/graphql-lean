import Proofs.GraphQL.Theories.ConditionTree.Reduce.Semantics
import Proofs.GraphQL.Execution.VariableCoercion

/-! Public soundness witnesses for condition-tree reduction. -/

namespace GraphQL
namespace ConditionTree

open GraphQL.Execution
open NormalForm.GroundTypeNormalization
open NormalForm.GroundTypeNormalization.ReorderingSoundness
open ExecutionEquivalence

@[simp]
theorem reduceOperation_rootType (schema : Schema) (operation : Operation)
    : (reduceOperation schema operation).rootType schema = operation.rootType schema :=
  rfl

@[simp]
theorem reduceOperation_applyVariableDefaults
    (schema : Schema) (operation : Operation) (variableValues : VariableValues)
    : applyVariableDefaults (reduceOperation schema operation) variableValues
      = applyVariableDefaults operation variableValues :=
  rfl

@[simp]
theorem reduceOperation_rootSourceAppliesBool
    {ObjectRef : Type} (schema : Schema) (operation : Operation)
    (source : ResolverValue ObjectRef)
    : rootSourceAppliesBool schema (reduceOperation schema operation) source
      = rootSourceAppliesBool schema operation source := by
  simp [rootSourceAppliesBool]

theorem reduction_sound (schema : Schema) (parentType : Name)
    (selectionSet : List Selection)
    : ReductionSound schema parentType selectionSet := by
  intro variableDefinitions hschema hvalid hmerge ObjectRef resolvers
    variableValues fuel runtimeType ref hinclude
  have hpossible : runtimeType ∈ schema.getPossibleTypes parentType :=
    List.contains_iff_mem.mp hinclude
  have hobject : schema.objectType runtimeType :=
    SchemaWellFormedness.schemaWellFormed_possibleTypesAreObjects hschema
      parentType runtimeType hpossible
  let units : List ReductionUnit := [.reduce parentType [] selectionSet]
  have hready : NormalForm.selectionSetSemanticsReady schema runtimeType
      selectionSet :=
    NormalForm.selectionSetSemanticsReady_of_selectionSetValid_possibleObject schema
      variableDefinitions parentType runtimeType hschema hpossible selectionSet hvalid
  have happlicable : ReductionUnit.AllRuntimeApplicable schema variableValues
      runtimeType units := by
    intro unit hunit
    have hunitEq : unit = .reduce parentType [] selectionSet :=
      List.mem_singleton.mp hunit
    subst unit
    simp only [ReductionUnit.RuntimeApplicable]
    constructor
    · rfl
    · exact hinclude
  have hparentRuntime :
      Algorithms.ExecutionUngroupedUncached.Eager.ScopedParentRuntimeApplies schema
        runtimeType parentType := by
    exact hinclude
  have hscoped :=
    Algorithms.ExecutionUngroupedUncached.Eager.collectFields_entriesRuntimeScopedBy_of_selectionSetValid
      schema variableDefinitions variableValues runtimeType parentType runtimeType ref
      selectionSet hparentRuntime hvalid
  have hcompatible :=
    Algorithms.ExecutionUngroupedUncached.Eager.collectFields_fieldCompatible_of_canMerge_runtimeScoped
      schema variableValues runtimeType parentType runtimeType
      (.object runtimeType ref) selectionSet hmerge hscoped
  have hargumentsAndChildrenNodup :=
    Algorithms.ExecutionUngroupedUncached.Eager.collectFields_argumentsAndChildrenNodup
      schema variableValues runtimeType (.object runtimeType ref) selectionSet
      (Algorithms.ExecutionUngroupedUncached.Eager.selectionSetArgumentsNodup_of_selectionSetValid
        hvalid)
  have hgroupScoped : ∀ {responseName fields},
      (responseName, fields) ∈ collectFields schema variableValues runtimeType
          (.object runtimeType ref) selectionSet
      -> Algorithms.ExecutionUngroupedUncached.Eager.ExecutableEntriesRuntimeScopedBy schema
          runtimeType (FieldMerge.collectFields schema parentType selectionSet)
          (fields.map (fun field => (responseName, field))) := by
    intro responseName fields hgroup entry hentry
    rcases List.mem_map.mp hentry with ⟨field, hfield, rfl⟩
    exact hscoped (responseName, field)
      (Algorithms.ExecutionUngroupedUncached.Eager.collectedExecutableEntries_mem_of_group_mem
        hgroup hfield)
  have hresult := reductionUnits_execute_equivalent schema resolvers variableValues
    hschema fuel parentType runtimeType ref units (reduce schema parentType selectionSet)
    selectionSet hobject hinclude hready hcompatible hargumentsAndChildrenNodup.1
    hargumentsAndChildrenNodup.2 hgroupScoped
    (NormalForm.runtimeMergeSource_of_valid schema variableDefinitions hobject
      hinclude hvalid hmerge) happlicable
    (by simp [units, ReductionUnit.outputSelectionSet, reduce])
    (by simp [units, ReductionUnit.inputSelectionSet, ReductionUnit.selectionSet])
  exact responseEquivalent_of_selectionSetResultEquivalent
    (selectionSetResultEquivalent_symm hresult)

theorem reduceOperation_sound (schema : Schema) (operation : Operation)
    : ReduceOperationSound schema operation := by
  intro ObjectRef resolvers variableValues fuel source hschema hoperation
  let reduced := reduceOperation schema operation
  have hrootType : reduced.rootType schema = operation.rootType schema := by
    simp [reduced]
  have hcoerce : coerceVariableValues (reduceOperation schema operation) variableValues
      = coerceVariableValues operation variableValues :=
    coerceVariableValues_congr (by simp [reduceOperation]) variableValues
  have hrootReduced : rootSourceAppliesBool schema reduced source
      = rootSourceAppliesBool schema operation source := by
    simp [reduced]
  simp only [executeQueryWithFuel]
  rw [hcoerce]
  cases hcoerceOperation : coerceVariableValues operation variableValues with
  | none => exact Response.semanticEquivalent_refl _
  | some coercedVariableValues =>
      cases coerceVariableValues_eq_some hcoerceOperation
      dsimp only
      cases hroot : rootSourceAppliesBool schema operation source with
      | false =>
          rw [hrootReduced, hroot]
          exact Response.semanticEquivalent_refl _
      | true =>
          obtain ⟨runtimeType, ref, rfl, hinclude⟩ :=
            NormalForm.GroundTypeNormalization.rootSourceAppliesBool_true_object
              schema operation source hroot
          have hrootObject : schema.objectType (operation.rootType schema) := by
            rw [Validation.operationDefinitionValid_rootType_eq hoperation]
            exact hschema.2.1
          have hruntime : runtimeType = operation.rootType schema :=
            object_typeIncludesObjectBool_eq_self schema hrootObject hinclude
          subst runtimeType
          have hselection := reduction_sound schema (operation.rootType schema)
            operation.selectionSet operation.variableDefinitions hschema
            (Validation.operationDefinitionValid_selectionSetValid hoperation)
            (Validation.operationDefinitionValid_fieldsInSetCanMerge hoperation)
            resolvers (applyVariableDefaults operation variableValues) fuel
            (operation.rootType schema) ref hinclude
          rw [hrootReduced, hroot]
          simp only [ite_true]
          rw [hrootType]
          simpa [reduced, reduceOperation, Execution.executeSelectionSet,
            Execution.executeRootSelectionSet]
            using hselection

end ConditionTree
end GraphQL
