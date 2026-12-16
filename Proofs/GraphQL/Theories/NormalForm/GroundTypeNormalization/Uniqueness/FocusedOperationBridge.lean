import Proofs.GraphQL.Execution.ArgumentCoercion
import Proofs.GraphQL.Theories.NormalForm.CompleteNormalization.Uniqueness.GroundBridge
import Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Uniqueness.CoercionDiff
import Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Uniqueness.FocusedValidSeparation
import Proofs.GraphQL.Theories.NormalForm.GroundTypeNormalization.Uniqueness.OperationBridge

/-!
Operation-level assembly for ground normal-form uniqueness.
-/

namespace GraphQL

namespace NormalForm

namespace GroundTypeNormalization

theorem
    normal_operations_semanticallyEquivalent_equalUpToReordering_of_validNormalSelectionSets
    {schema : Schema} {left right : Operation}
    : normalOperationsSemanticallyEquivalentEqualUpToReordering schema left right := by
  intro hschema hleftValid hrightValid hleftFree hrightFree hleftTypes hrightTypes
    hleftNormal hrightNormal hleftSub hrightSub hdefinitions hsem
  have hroot :
      left.rootType schema = right.rootType schema :=
    operation_rootType_eq_of_operationDefinitionValid hleftValid hrightValid
  refine ⟨?_, ?_⟩
  · cases left.operationType
    cases right.operationType
    rfl
  · intro variableValues coercedLeft coercedRight hleftCoerce hrightCoerce hleftArguments
      hrightArguments
    obtain rfl := Execution.coerceVariableValues_eq_some hleftCoerce
    obtain rfl := Execution.coerceVariableValues_eq_some hrightCoerce
    have hleftCoercible : operationArgumentsCoercible schema variableValues left :=
      ⟨_, hleftCoerce, hleftArguments⟩
    have hrightCoercible : operationArgumentsCoercible schema variableValues right :=
      ⟨_, hrightCoerce, hrightArguments⟩
    let leftValues := Execution.applyVariableDefaults left variableValues
    let rightValues := Execution.applyVariableDefaults right variableValues
    have hvalues :
        Execution.variableValuesCoercionEquivalent leftValues rightValues :=
      Execution.applyVariableDefaults_coercionEquivalent_of_variableDefinitionsSyntacticallyEquivalent
        (Validation.operationDefinitionValid_variableDefinitionsValid hleftValid).1
        (Validation.operationDefinitionValid_variableDefinitionsValid hrightValid).1
        (Execution.variableValuesCoercionEquivalent_refl variableValues)
        hdefinitions
    have hleftCoercion :
        selectionSetArgumentsCoercible schema leftValues
          (left.rootType schema) left.selectionSet := by
      simpa [leftValues] using hleftCoercible.arguments
    have hrightCoercion :
        selectionSetArgumentsCoercible schema rightValues
          (right.rootType schema) right.selectionSet := by
      simpa [rightValues] using hrightCoercible.arguments
    have hleftSelectionValid :=
      Validation.operationDefinitionValid_selectionSetValid hleftValid
    have hrightSelectionValid :
        Validation.selectionSetValid schema right.variableDefinitions
          (left.rootType schema) right.selectionSet := by
      simpa [hroot]
        using Validation.operationDefinitionValid_selectionSetValid hrightValid
    have hleftSelectionNormal :
        selectionSetNormal schema (left.rootType schema) left.selectionSet := by
      simpa [operationNormal] using hleftNormal
    have hrightSelectionNormal :
        selectionSetNormal schema (left.rootType schema) right.selectionSet := by
      simpa [operationNormal, hroot] using hrightNormal
    have hleftSelectionSub :
        selectionSetSubselectionsNonempty schema (left.rootType schema)
          left.selectionSet := by
      simpa [operationSubselectionsNonempty] using hleftSub
    have hrightSelectionSub :
        selectionSetSubselectionsNonempty schema (left.rootType schema)
          right.selectionSet := by
      simpa [operationSubselectionsNonempty, hroot] using hrightSub
    have hobject :
        objectTypeNameBool schema (left.rootType schema) = true :=
      operation_root_objectTypeNameBool_of_wf_valid hschema hleftValid
    apply
      CompleteNormalization.validNormalObjectSelectionSets_semanticallyEquivalent_equalUpToReordering
        hvalues hschema hleftSelectionValid hrightSelectionValid
        hleftCoercion hrightCoercion hleftFree
        hrightFree hleftSelectionNormal hleftSelectionSub hrightSelectionNormal
        hrightSelectionSub hobject
    intro ObjectRef resolvers fuel source hsource
    rcases hsource with ⟨runtimeType, ref, hsource, hinclude⟩
    have hleftRoot :
        Execution.rootSourceAppliesBool schema left source = true := by
      simp [hsource, Execution.rootSourceAppliesBool,
        Execution.runtimeObjectType?, hinclude]
    have hrightInclude :
        schema.typeIncludesObjectBool (right.rootType schema)
          runtimeType = true := by
      simpa [hroot] using hinclude
    have hrightRoot :
        Execution.rootSourceAppliesBool schema right source = true := by
      simp [hsource, Execution.rootSourceAppliesBool,
        Execution.runtimeObjectType?, hrightInclude]
    simpa only [leftValues, rightValues, Execution.executeQueryWithFuel,
      Execution.coerceVariableValues_eq_some_of_isSome hleftCoercible.coerces,
      Execution.coerceVariableValues_eq_some_of_isSome hrightCoercible.coerces, hleftRoot,
      hrightRoot, ite_true, Execution.executeSelectionSetAsResponse,
      Execution.executeSelectionSet, hroot]
      using hsem resolvers variableValues fuel source hleftCoercible hrightCoercible

end GroundTypeNormalization

end NormalForm

end GraphQL
