import GraphQL.Execution
import GraphQL.Validation

/-! Literal acceptance at built-in scalars, enums, and custom scalars.

Covers the literal input coercion rules for each built-in scalar, enum values, and the
opaque custom-scalar payload, and shows that both typing predicates and variable
conformance reject a literal of the wrong kind.
-/

namespace GraphQL.Tests.LeafInputValues

open GraphQL

private def schema : Schema :=
  {
    queryType := "Query"
    types :=
      [
        .enum { name := "Color", values := ["RED", "GREEN"] },
        .customScalar { name := "JSON" }
      ]
  }

private def accepts (typeName : Name) (value : ConstInputValue) : Bool :=
  decide (schema.leafTypeAcceptsConstInputValue typeName value)

-- `Int` accepts a signed 32-bit integer and nothing else.
#guard accepts "Int" (.int 4)
#guard accepts "Int" (.int 2147483647)
#guard accepts "Int" (.int (-2147483648))
#guard !accepts "Int" (.int 2147483648)
#guard !accepts "Int" (.int (-2147483649))
#guard !accepts "Int" (.string "ten")
#guard !accepts "Int" (.float "1.0")
#guard !accepts "Int" (.list [.int 7])
#guard !accepts "Int" (.boolean true)

-- `Float` also accepts an integer.
#guard accepts "Float" (.float "1.5")
#guard accepts "Float" (.int 1)
#guard !accepts "Float" (.string "1.5")

#guard accepts "String" (.string "x")
#guard !accepts "String" (.int 1)
#guard !accepts "String" (.enum "RED")

#guard accepts "Boolean" (.boolean false)
#guard !accepts "Boolean" (.int 1)
#guard !accepts "Boolean" (.string "true")

-- `ID` accepts a string or an integer.
#guard accepts "ID" (.string "a")
#guard accepts "ID" (.int 1)
#guard !accepts "ID" (.float "1.0")

-- An enum accepts one of its own values, written as an enum literal.
#guard accepts "Color" (.enum "RED")
#guard !accepts "Color" (.enum "BLUE")
#guard !accepts "Color" (.string "RED")

-- A custom scalar's payload is opaque.
#guard accepts "JSON" (.list [.string "x"])
#guard accepts "JSON" (.int 1)

-- Undefined types accept nothing.
#guard !accepts "Missing" (.int 1)

private theorem intInput : (TypeRef.named "Int").isInputType schema :=
  ⟨.builtinScalar .int, rfl, trivial⟩

theorem intLiteralCorrectType
    : Schema.ConstInputValueIsCorrectType schema (.int 4) (.nonNull (.named "Int")) :=
  .nonNull _ _ intInput (by simp)
    (.namedLeaf _ _ intInput (by simp) (by simp) (by decide))

-- A string default no longer type-checks at `Int`.
theorem stringDefaultRejectedAtInt
    : ¬ Schema.ConstInputValueIsCorrectType schema (.string "ten") (.named "Int") := by
  intro h
  cases h with
  | namedLeaf _ _ _ _ _ haccepts => exact absurd haccepts (by decide)

-- A list default no longer type-checks at `Int`.
theorem listDefaultRejectedAtInt
    : ¬ Schema.ConstInputValueIsCorrectType schema (.list [.int 7]) (.named "Int") := by
  intro h
  cases h with
  | namedLeaf _ _ _ _ _ haccepts => exact absurd haccepts (by decide)

-- An unknown enum value no longer type-checks at the enum.
theorem unknownEnumDefaultRejected
    : ¬ Schema.ConstInputValueIsCorrectType schema (.enum "BLUE") (.named "Color") := by
  intro h
  cases h with
  | namedLeaf _ _ _ _ _ haccepts => exact absurd haccepts (by decide)

-- The operation literal `first: "ten"` is not a valid `Int` argument.
theorem stringLiteralRejectedAtInt
    : ¬ Validation.ValueIsCorrectTypeAtLocation schema [] (.string "ten") (.named "Int")
          none := by
  intro h
  cases h with
  | namedLeaf _ _ _ _ _ _ _ hconst =>
      obtain ⟨constValue, heq, haccepts⟩ := hconst
      cases constValue <;> simp [ConstInputValue.toInputValue] at heq
      subst heq
      exact absurd haccepts (by decide)

private def intVariableOperation : Operation :=
  {
    selectionSet := [],
    variableDefinitions := [{ name := "n", typeRef := .nonNull (.named "Int") }]
  }

-- `{"n": 2}` conforms to `$n: Int!`.
theorem intVariableConforms
    : Execution.variableValuesConform schema intVariableOperation [("n", .int 2)] := by
  intro definition value hmem hlookup
  simp only [intVariableOperation, List.mem_singleton] at hmem
  subst definition
  cases (show value = .int 2 from (Option.some.inj hlookup).symm)
  exact .nonNull _ _ intInput (by simp)
    (.namedLeaf _ _ intInput (by simp) (by simp) (by decide))

-- `{"n": "abc"}` does not conform to `$n: Int!`.
theorem stringVariableDoesNotConform
    : ¬ Execution.variableValuesConform schema intVariableOperation
          [("n", .string "abc")] := by
  intro h
  have htyped := h _ (.string "abc") (List.mem_singleton_self _) rfl
  cases htyped with
  | nonNull _ _ _ _ hinner =>
      cases hinner with
      | namedLeaf _ _ _ _ _ haccepts => exact absurd haccepts (by decide)

end GraphQL.Tests.LeafInputValues
