import Proofs.GraphQL.Theories.ExecutionReadiness.ConditionVariables

namespace GraphQL.Tests.ExecutionReadiness.ConditionVariables

open Execution

-- `query ($b: <definition>) { ... @include(if: $b) { f } }`
private def operation (definition : VariableDefinition) : Operation :=
  {
    variableDefinitions := [definition]
    selectionSet :=
      [.inlineFragment none [.include (.variable "b")] [.field "f" "f" [] [] []]]
  }

-- How `$b` resolves after variable coercion; outer `none` is a request error.
private def resolveAfterCoercion (definition : VariableDefinition)
    (values : VariableValues)
    : Option (Option Bool) :=
  (coerceVariableValues (operation definition) values).map
    fun coercedValues => inputValueBoolean? coercedValues (.variable "b")

private def defaultedBoolean : VariableDefinition :=
  { name := "b", typeRef := .named "Boolean", defaultValue := some (.boolean true) }

private def nonNullBoolean : VariableDefinition :=
  { name := "b", typeRef := .nonNull (.named "Boolean") }

-- `$b: Boolean = true` is valid at `if: Boolean!` (spec 5.8.5). Omitted, it resolves to
-- the default; an explicit `null` survives coercion and does not resolve, so
-- `@include` drops the selection.
example : resolveAfterCoercion defaultedBoolean [] = some (some true) := by cbv

example
    : resolveAfterCoercion defaultedBoolean [("b", .boolean false)]
      = some (some false) := by cbv

example : resolveAfterCoercion defaultedBoolean [("b", .null)] = some none := by cbv

-- `$b: Boolean!` always resolves once coercion succeeds; missing or `null` values are
-- request errors.
example
    : resolveAfterCoercion nonNullBoolean [("b", .boolean true)] = some (some true) := by
  cbv

example : resolveAfterCoercion nonNullBoolean [] = none := by cbv
example : resolveAfterCoercion nonNullBoolean [("b", .null)] = none := by cbv

-- A string no longer conforms to `Boolean`, so the theorem's premise excludes it.
private def schema : Schema := { queryType := "Query", types := [] }

example
    : ¬ variableValuesConform schema (operation nonNullBoolean) [("b", .string "x")] := by
  intro hconform
  have htyped := hconform nonNullBoolean (.string "x") (by simp [operation]) (by cbv)
  cases htyped with
  | nonNull _ _ _ _ hinner =>
      cases hinner with
      | namedLeaf _ _ _ _ _ haccepts => exact absurd haccepts (by decide)

-- Witness smoke test and axiom audit for the public statement.
theorem coercedVariableConditionsResolveApiSmoke (schema : Schema) (operation : Operation)
    : CoercedVariableConditionsResolve schema operation :=
  GraphQL.ExecutionReadiness.coercedVariableConditionsResolve_holds

#print axioms GraphQL.ExecutionReadiness.coercedVariableConditionsResolve_holds

end GraphQL.Tests.ExecutionReadiness.ConditionVariables
