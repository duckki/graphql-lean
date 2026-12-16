import Proofs.GraphQL.Theories.ExecutionReadiness.VariableValues

namespace GraphQL.Tests.ExecutionReadiness.VariableValues

open Execution

private def intArgument (defaultValue : Option ConstInputValue := none)
    : InputValueDefinition :=
  { name := "a", inputType := .nonNull (.named "Int"), defaultValue := defaultValue }

private def field (name : Name) (defaultValue : Option ConstInputValue := none)
    : FieldDefinition :=
  { name := name, outputType := .named "String", arguments := [intArgument defaultValue] }

-- `h(a: Int)` reads its argument at a nullable location.
private def nullableField : FieldDefinition :=
  {
    name := "h",
    outputType := .named "String",
    arguments := [{ name := "a", inputType := .named "Int" }]
  }

private def schema : Schema :=
  {
    queryType := "Query"
    types :=
      [.object
        {
          name := "Query", fields := [field "f", field "g" (some (.int 3)), nullableField]
        }]
  }

private def arguments : List Argument := [{ name := "a", value := .variable "x" }]

private def operation (definition : VariableDefinition) (fieldName : Name)
    (typeCondition : Option Name := none)
    : Operation :=
  {
    variableDefinitions := [definition]
    selectionSet :=
      [.inlineFragment typeCondition [] [.field fieldName fieldName arguments [] []]]
  }

-- Argument coercion after variable coercion; `none` is a variable-coercion request error.
private def coerceAt (schema : Schema) (fieldDefinition : FieldDefinition)
    (definition : VariableDefinition) (values : VariableValues)
    (typeCondition : Option Name := none)
    : Option Bool :=
  (coerceVariableValues (operation definition fieldDefinition.name typeCondition)
    values).map
    fun coercedValues =>
      (coerceArgumentValues schema coercedValues fieldDefinition.arguments
        arguments).isSuccess

private def defaultedInt : VariableDefinition :=
  { name := "x", typeRef := .named "Int", defaultValue := some (.int 5) }

private def nullDefaultedInt : VariableDefinition :=
  { name := "x", typeRef := .named "Int", defaultValue := some .null }

private def nullableInt : VariableDefinition := { name := "x", typeRef := .named "Int" }

private def nonNullInt : VariableDefinition :=
  { name := "x", typeRef := .nonNull (.named "Int") }

-- A missing or `null` value for `$x: Int!` is a request error, before any argument.
example : coerceAt schema (field "f") nonNullInt [] = none := by cbv
example : coerceAt schema (field "f") nonNullInt [("x", .null)] = none := by cbv
example : coerceAt schema (field "f") nonNullInt [("x", .int 2)] = some true := by cbv

-- `$x: Int = 5` may meet `f(a: Int!)` through its own default (spec 5.8.5). Variable
-- coercion still admits an explicit `null`, which argument coercion must reject.
example : coerceAt schema (field "f") defaultedInt [] = some true := by cbv
example : coerceAt schema (field "f") defaultedInt [("x", .null)] = some false := by cbv

-- `$x: Int = null` may meet `g(a: Int! = 3)` through the argument default, but the
-- materialized `null` default fails without any supplied value.
example
    : coerceAt schema (field "g" (some (.int 3))) nullDefaultedInt [] = some false := by
  cbv

example : coerceAt schema (field "g" (some (.int 3))) nullableInt [] = some true := by cbv

-- The same `null` coerces at the nullable `h(a: Int)`.
example : coerceAt schema nullableField nullableInt [("x", .null)] = some true := by cbv

-- The null-variable condition tells the two uses apart: `null` read at `f(a: Int!)`
-- violates it, and at `h(a: Int)` it holds.
example
    : ¬ selectionSetNullVariablesAtNullable schema [("x", .null)] "Query"
          (operation defaultedInt "f").selectionSet := by
  intro h
  have hfield := ((h.1 rfl trivial).1 rfl (field "f") (by cbv)).1
  have hnullable := hfield (intArgument none) (.variable "x") (by simp [field]) (by cbv)
    "x" _ (.variable "x" _) (by cbv)
  simp [intArgument, TypeRef.isNonNull] at hnullable

example
    : selectionSetNullVariablesAtNullable schema [("x", .null)] "Query"
        (operation nullableInt "h").selectionSet := by
  refine ⟨fun _ _ => ⟨fun _ definition hlookup => ?_, trivial⟩, trivial⟩
  have hfield : schema.lookupField "Query" "h" = some nullableField := by cbv
  rw [hfield] at hlookup
  cases hlookup
  refine ⟨?_, fun _ _ => trivial⟩
  intro argument value hmem hvalue _ _ huse _
  simp only [nullableField, List.mem_singleton] at hmem
  subst hmem
  simp only [arguments, Argument.lookupValue?, ↓reduceIte, Option.some.injEq] at hvalue
  subst hvalue
  cases huse
  rfl

-- Without the proposed default-preservation rule, an unbound nullable variable admitted
-- by an interface default fails at an implementation without one, and no `null` is
-- involved.
private def abstractSchema : Schema :=
  {
    queryType := "Query"
    types :=
      [
        .interface { name := "I", fields := [field "f" (some (.int 1))] },
        .object { name := "Query", interfaces := ["I"], fields := [field "f"] }
      ]
  }

example : coerceAt abstractSchema (field "f") nullableInt [] (some "I") = some false := by
  cbv

example
    : coerceAt abstractSchema (field "f") nullableInt [("x", .int 2)] (some "I")
      = some true := by
  cbv

-- Witness smoke test and axiom audit for the public statement.
theorem coercedVariableArgumentsCoercibleApiSmoke (schema : Schema)
    (operation : Operation)
    : CoercedVariableArgumentsCoercible schema operation :=
  GraphQL.ExecutionReadiness.coercedVariableArgumentsCoercible_holds

#print axioms GraphQL.ExecutionReadiness.coercedVariableArgumentsCoercible_holds

end GraphQL.Tests.ExecutionReadiness.VariableValues
