import Proofs.GraphQL.Theories.SelectionConditions.Runtime
import GraphQL.Theories.ExecutionReadiness

/-! Soundness and completeness of symbolic Boolean-clause coverage.

`booleanConditionCoveredByBool_sound`: an accepted check is a semantic implication for every
assignment complete on the covers' variables. `booleanConditionCoveredByBool_complete`, the
converse for consistent conditions: a consistent condition every assignment satisfying which
satisfies some cover passes the check.

Every clause the check leaves uncovered is consistent, extends the condition, and holds the
complement of a literal of each cover (`mem_uncoveredBooleanConditions`), so the assignment
read off it (`clauseAssignment`) satisfies the condition and no cover. -/

namespace GraphQL
namespace SelectionConditions

open Execution

def booleanConditionsVariables (conditions : List (List BooleanLiteral)) : List Name :=
  (conditions.flatMap
    fun condition => condition.map BooleanLiteral.variableName).eraseDups

theorem BooleanLiteral.allows_or_complement_of_complete
    (variableValues : VariableValues) (literal : BooleanLiteral)
    (hcomplete
      : ∃ value,
          inputValueBoolean? variableValues (.variable literal.variableName) = some value)
    : literal.allows variableValues = true
      ∨ literal.complement.allows variableValues = true := by
  rcases hcomplete with ⟨value, hvalue⟩
  cases literal <;> cases value <;>
    simp_all [BooleanLiteral.allows, BooleanLiteral.complement,
      BooleanLiteral.variableName, BooleanLiteral.toDirective,
      directiveAllowsSelectionBool]

theorem subtractBooleanCondition_exists_allows (variableValues : VariableValues)
    : ∀ condition cover,
        booleanConditionAllows variableValues condition = true
        -> booleanConditionAllows variableValues cover = false
        -> boolVarsComplete (cover.map BooleanLiteral.variableName) variableValues
        -> ∃ remainder,
            remainder ∈ subtractBooleanCondition condition cover
            ∧ booleanConditionAllows variableValues remainder = true
  | condition, [], _hcondition, hcover, _hcomplete => by
      simp [booleanConditionAllows] at hcover
  | condition, literal :: rest, hcondition, hcover, hcomplete => by
      have hliteralComplete := hcomplete literal.variableName (by simp)
      have hrestComplete : boolVarsComplete
          (rest.map BooleanLiteral.variableName) variableValues := by
        intro variableName hvariable
        exact hcomplete variableName (by simp [hvariable])
      by_cases hcomplementMem : literal.complement ∈ condition
      · refine ⟨condition, ?_, hcondition⟩
        simp [subtractBooleanCondition, hcomplementMem]
      · by_cases hliteralMem : literal ∈ condition
        ·
          have hliteralAllows : literal.allows variableValues = true :=
            booleanConditionAllows_member variableValues condition hcondition
              hliteralMem
          have hrestFalse : booleanConditionAllows variableValues rest = false := by
            simpa [booleanConditionAllows, hliteralAllows] using hcover
          rcases subtractBooleanCondition_exists_allows variableValues condition rest
              hcondition hrestFalse hrestComplete with
            ⟨remainder, hmember, hallows⟩
          exact ⟨remainder, by
            simp [subtractBooleanCondition, hcomplementMem, hliteralMem,
              hmember], hallows⟩
        · rcases BooleanLiteral.allows_or_complement_of_complete variableValues
              literal hliteralComplete with hliteralAllows | hcomplementAllows
          · have hrestFalse : booleanConditionAllows variableValues rest = false := by
              simpa [booleanConditionAllows, hliteralAllows] using hcover
            have hinside : booleanConditionAllows variableValues
                (literal :: condition) = true := by
              simp [booleanConditionAllows, hliteralAllows, hcondition]
            rcases subtractBooleanCondition_exists_allows variableValues
                (literal :: condition) rest hinside hrestFalse hrestComplete with
              ⟨remainder, hmember, hallows⟩
            refine ⟨remainder, ?_, hallows⟩
            simp [subtractBooleanCondition, hcomplementMem, hliteralMem, hmember]
          · refine ⟨literal.complement :: condition, ?_, ?_⟩
            · simp [subtractBooleanCondition, hcomplementMem, hliteralMem]
            · simp [booleanConditionAllows, hcomplementAllows, hcondition]

theorem subtractBooleanConditions_exists_allows
    (variableValues : VariableValues)
    (conditions : List (List BooleanLiteral)) (cover : List BooleanLiteral)
    (hcondition
      : ∃ condition,
          condition ∈ conditions ∧ booleanConditionAllows variableValues condition = true)
    (hcover : booleanConditionAllows variableValues cover = false)
    (hcomplete : boolVarsComplete (cover.map BooleanLiteral.variableName) variableValues)
    : ∃ remainder,
        remainder ∈ subtractBooleanConditions conditions cover
        ∧ booleanConditionAllows variableValues remainder = true := by
  rcases hcondition with ⟨condition, hmember, hallows⟩
  rcases subtractBooleanCondition_exists_allows variableValues condition cover
      hallows hcover hcomplete with ⟨remainder, hremainder, hallows⟩
  exact ⟨
    remainder,
    by
      simp [subtractBooleanConditions]
      exact ⟨condition, hmember, hremainder⟩,
    hallows
  ⟩

theorem uncoveredBooleanConditions_exists_allows (variableValues : VariableValues)
    : ∀ conditions covers,
        (∃ condition,
          condition ∈ conditions ∧ booleanConditionAllows variableValues condition = true)
        -> (∀ cover,
              cover ∈ covers -> booleanConditionAllows variableValues cover = false)
        -> boolVarsComplete (booleanConditionsVariables covers) variableValues
        -> ∃ remainder,
            remainder ∈ uncoveredBooleanConditions conditions covers
            ∧ booleanConditionAllows variableValues remainder = true
  | conditions, [], hcondition, _hcovers, _hcomplete => by
      simpa [uncoveredBooleanConditions] using hcondition
  | conditions, cover :: rest, hcondition, hcovers, hcomplete => by
      have hcoverFalse := hcovers cover (by simp)
      have hcoverComplete : boolVarsComplete
          (cover.map BooleanLiteral.variableName) variableValues := by
        intro variableName hvariable
        apply hcomplete variableName
        apply List.mem_eraseDups.mpr
        apply List.mem_append.mpr
        exact Or.inl hvariable
      have hrestComplete : boolVarsComplete
          (booleanConditionsVariables rest) variableValues := by
        intro variableName hvariable
        apply hcomplete variableName
        simp [booleanConditionsVariables] at hvariable ⊢
        exact Or.inr hvariable
      have hsubtracted := subtractBooleanConditions_exists_allows variableValues
        conditions cover hcondition hcoverFalse hcoverComplete
      apply uncoveredBooleanConditions_exists_allows variableValues
        (subtractBooleanConditions conditions cover) rest hsubtracted
      · intro candidate hcandidate
        exact hcovers candidate (by simp [hcandidate])
      · exact hrestComplete

-- A successful symbolic coverage check is a semantic implication for every complete
-- assignment of the variables mentioned by its covering clauses.
theorem booleanConditionCoveredByBool_sound
    (condition : List BooleanLiteral) (covers : List (List BooleanLiteral))
    (hcheck : booleanConditionCoveredByBool condition covers = true)
    (variableValues : VariableValues)
    (hcomplete : boolVarsComplete (booleanConditionsVariables covers) variableValues)
    (hcondition : booleanConditionAllows variableValues condition = true)
    : ∃ cover, cover ∈ covers ∧ booleanConditionAllows variableValues cover = true := by
  by_cases hcovered : ∃ cover,
      cover ∈ covers
      ∧ booleanConditionAllows variableValues cover = true
  · exact hcovered
  · have hcoversFalse
        : ∀ cover,
            cover ∈ covers -> booleanConditionAllows variableValues cover = false := by
      intro cover hcover
      cases hallows : booleanConditionAllows variableValues cover with
      | false => rfl
      | true =>
          exact False.elim <| hcovered ⟨cover, hcover, hallows⟩
    have hremainder := uncoveredBooleanConditions_exists_allows variableValues
      [condition] covers ⟨condition, by simp, hcondition⟩ hcoversFalse hcomplete
    rcases hremainder with ⟨remainder, hmember, _hallows⟩
    have hempty : uncoveredBooleanConditions [condition] covers = [] :=
      List.isEmpty_iff.mp hcheck
    rw [hempty] at hmember
    simp at hmember

/-- A conjunction of literals holding no literal beside its complement. -/
def BooleanConditionConsistent (condition : List BooleanLiteral) : Prop :=
  ∀ literal ∈ condition, literal.complement ∉ condition

/-- The assignment giving each literal's variable the value satisfying it. -/
def clauseAssignment (clause : List BooleanLiteral) : BoolCase :=
  clause.map fun literal => (literal.variableName, literal.requiredValue)

theorem BooleanLiteral.complement_complement (literal : BooleanLiteral)
    : literal.complement.complement = literal := by
  cases literal <;> rfl

theorem BooleanLiteral.eq_or_eq_complement {left right : BooleanLiteral}
    (hsame : left.variableName = right.variableName)
    : left = right ∨ left = right.complement := by
  cases left <;> cases right <;>
    simp_all [BooleanLiteral.variableName, BooleanLiteral.complement]

theorem booleanConditionAllows_iff (variableValues : VariableValues)
    : ∀ condition : List BooleanLiteral,
        booleanConditionAllows variableValues condition = true
        <-> ∀ literal ∈ condition, literal.allows variableValues = true
  | [] => by simp [booleanConditionAllows]
  | literal :: rest => by
      simp [booleanConditionAllows, booleanConditionAllows_iff variableValues rest]

/-- Read off a consistent clause, each of its literals' variables holds the value
satisfying the literal. -/
theorem inputValueBoolean?_clauseAssignment
    : ∀ (clause : List BooleanLiteral),
        BooleanConditionConsistent clause
        -> ∀ literal ∈ clause,
            inputValueBoolean? (boolCaseVariableValues (clauseAssignment clause))
              (.variable literal.variableName)
            = some literal.requiredValue
  | [], _, _, hliteral => by simp at hliteral
  | first :: rest, hconsistent, literal, hliteral => by
      by_cases hsame : first.variableName = literal.variableName
      · have hvalue : first.requiredValue = literal.requiredValue := by
          rcases BooleanLiteral.eq_or_eq_complement hsame with heq | hcomplement
          · rw [heq]
          · exfalso
            have hcomplementMem : literal.complement ∈ first :: rest := by
              rw [← hcomplement]
              exact List.mem_cons_self
            exact hconsistent literal hliteral hcomplementMem
        simp [clauseAssignment, boolCaseVariableValues, inputValueBoolean?,
          lookupVariableValue?, hsame, hvalue, ConstInputValue.toInputValue,
          InputValue.staticBoolean?]
      · have hrest : literal ∈ rest := by
          rcases List.mem_cons.mp hliteral with heq | hrest
          · exact absurd (congrArg BooleanLiteral.variableName heq).symm hsame
          · exact hrest
        have hrestConsistent : BooleanConditionConsistent rest :=
          fun other hother hcomplement =>
            hconsistent other (List.mem_cons_of_mem _ hother)
              (List.mem_cons_of_mem _ hcomplement)
        have hinner :=
          inputValueBoolean?_clauseAssignment rest hrestConsistent literal hrest
        simp only [clauseAssignment, boolCaseVariableValues, List.append_nil] at hinner
        simpa [clauseAssignment, boolCaseVariableValues, inputValueBoolean?,
          lookupVariableValue?, hsame] using hinner

theorem BooleanLiteral.allows_of_value {variableValues : VariableValues}
    {literal : BooleanLiteral} {value : Bool}
    (hvalue
      : inputValueBoolean? variableValues (.variable literal.variableName) = some value)
    : literal.allows variableValues = (value == literal.requiredValue) := by
  cases literal <;> cases value <;>
    simp_all [BooleanLiteral.allows, BooleanLiteral.toDirective,
      BooleanLiteral.variableName, BooleanLiteral.requiredValue,
      directiveAllowsSelectionBool]

/-- The assignment read off a consistent clause satisfies the clause. -/
theorem clauseAssignment_allows {clause : List BooleanLiteral}
    (hconsistent : BooleanConditionConsistent clause) {literal : BooleanLiteral}
    (hliteral : literal ∈ clause)
    : literal.allows (boolCaseVariableValues (clauseAssignment clause)) = true := by
  rw [BooleanLiteral.allows_of_value
    (inputValueBoolean?_clauseAssignment clause hconsistent literal hliteral)]
  simp

/-- The assignment read off a consistent clause falsifies each literal whose complement
the clause holds. -/
theorem clauseAssignment_refutes {clause : List BooleanLiteral}
    (hconsistent : BooleanConditionConsistent clause) {literal : BooleanLiteral}
    (hcomplement : literal.complement ∈ clause)
    : literal.allows (boolCaseVariableValues (clauseAssignment clause)) = false := by
  have hvalue :=
    inputValueBoolean?_clauseAssignment clause hconsistent literal.complement hcomplement
  have hvariable : literal.complement.variableName = literal.variableName := by
    cases literal <;> rfl
  rw [hvariable] at hvalue
  rw [BooleanLiteral.allows_of_value hvalue]
  cases literal <;> rfl

/-- What subtracting a cover from a consistent clause leaves: consistent clauses
extending it, each holding the complement of a literal of the cover. -/
theorem mem_subtractBooleanCondition
    : ∀ (clause cover : List BooleanLiteral),
        BooleanConditionConsistent clause
        -> ∀ remainder ∈ subtractBooleanCondition clause cover,
            BooleanConditionConsistent remainder
            ∧ (∀ literal ∈ clause, literal ∈ remainder)
            ∧ ∃ literal ∈ cover, literal.complement ∈ remainder
  | _, [], _, _, hremainder => by simp [subtractBooleanCondition] at hremainder
  | clause, literal :: rest, hconsistent, remainder, hremainder => by
      by_cases hcomplementMem : literal.complement ∈ clause
      · simp only [subtractBooleanCondition, List.contains_iff_mem, hcomplementMem,
          ↓reduceIte, List.mem_singleton] at hremainder
        subst hremainder
        exact ⟨hconsistent, fun _ h => h, literal, List.mem_cons_self, hcomplementMem⟩
      · by_cases hliteralMem : literal ∈ clause
        · simp only [subtractBooleanCondition, List.contains_iff_mem, hcomplementMem,
            hliteralMem, ↓reduceIte] at hremainder
          obtain ⟨hremainderConsistent, hextends, other, hother, hotherComplement⟩ :=
            mem_subtractBooleanCondition clause rest hconsistent remainder hremainder
          exact ⟨hremainderConsistent, hextends, other, List.mem_cons_of_mem _ hother,
            hotherComplement⟩
        · simp only [subtractBooleanCondition, List.contains_iff_mem, hcomplementMem,
            hliteralMem, ↓reduceIte, List.mem_cons] at hremainder
          rcases hremainder with rfl | hremainder
          · refine ⟨?_, fun _ h => List.mem_cons_of_mem _ h, literal, List.mem_cons_self,
              List.mem_cons_self⟩
            intro other hother hotherComplement
            rcases List.mem_cons.mp hother with rfl | hother
            · rcases List.mem_cons.mp hotherComplement with hself | hin
              · cases literal <;> simp [BooleanLiteral.complement] at hself
              · rw [BooleanLiteral.complement_complement] at hin
                exact hliteralMem hin
            · rcases List.mem_cons.mp hotherComplement with heq | hin
              · rw [← BooleanLiteral.complement_complement other, heq,
                  BooleanLiteral.complement_complement] at hother
                exact hliteralMem hother
              · exact hconsistent other hother hin
          · have hinsideConsistent : BooleanConditionConsistent (literal :: clause) := by
              intro other hother hotherComplement
              rcases List.mem_cons.mp hother with rfl | hother
              · rcases List.mem_cons.mp hotherComplement with hself | hin
                · cases other <;> simp [BooleanLiteral.complement] at hself
                · exact hcomplementMem hin
              · rcases List.mem_cons.mp hotherComplement with heq | hin
                · rw [← BooleanLiteral.complement_complement other, heq] at hother
                  exact hcomplementMem hother
                · exact hconsistent other hother hin
            obtain ⟨hremainderConsistent, hextends, other, hother, hotherComplement⟩ :=
              mem_subtractBooleanCondition (literal :: clause) rest hinsideConsistent
                remainder hremainder
            exact ⟨hremainderConsistent,
              fun x hx => hextends x (List.mem_cons_of_mem _ hx), other,
              List.mem_cons_of_mem _ hother, hotherComplement⟩

/-- What the check leaves uncovered of consistent clauses: consistent clauses extending
one of them, each holding the complement of a literal of every cover. -/
theorem mem_uncoveredBooleanConditions
    : ∀ (covers conditions : List (List BooleanLiteral)),
        (∀ condition ∈ conditions, BooleanConditionConsistent condition)
        -> ∀ remainder ∈ uncoveredBooleanConditions conditions covers,
            BooleanConditionConsistent remainder
            ∧ (∃ condition ∈ conditions, ∀ literal ∈ condition, literal ∈ remainder)
            ∧ ∀ cover ∈ covers, ∃ literal ∈ cover, literal.complement ∈ remainder
  | [], conditions, hconsistent, remainder, hremainder => by
      simp only [uncoveredBooleanConditions] at hremainder
      exact ⟨hconsistent remainder hremainder, ⟨remainder, hremainder, fun _ h => h⟩,
        by simp⟩
  | cover :: rest, conditions, hconsistent, remainder, hremainder => by
      simp only [uncoveredBooleanConditions] at hremainder
      have hsubtractedConsistent
          : ∀ clause ∈ subtractBooleanConditions conditions cover,
              BooleanConditionConsistent clause := by
        intro clause hclause
        simp only [subtractBooleanConditions, List.mem_flatMap] at hclause
        obtain ⟨condition, hcondition, hclause⟩ := hclause
        exact (mem_subtractBooleanCondition condition cover (hconsistent _ hcondition)
          clause hclause).1
      obtain ⟨hremainderConsistent, ⟨clause, hclause, hextends⟩, hcovers⟩ :=
        mem_uncoveredBooleanConditions rest _ hsubtractedConsistent remainder hremainder
      simp only [subtractBooleanConditions, List.mem_flatMap] at hclause
      obtain ⟨condition, hcondition, hclauseMem⟩ := hclause
      obtain ⟨-, hclauseExtends, literal, hliteral, hliteralComplement⟩ :=
        mem_subtractBooleanCondition condition cover (hconsistent _ hcondition) clause
          hclauseMem
      refine ⟨hremainderConsistent,
        ⟨condition, hcondition, fun x hx => hextends x (hclauseExtends x hx)⟩, ?_⟩
      intro other hother
      rcases List.mem_cons.mp hother with rfl | hother
      · exact ⟨literal, hliteral, hextends _ hliteralComplement⟩
      · exact hcovers other hother

/-- Completeness of `booleanConditionCoveredByBool`: a consistent condition every
assignment satisfying which satisfies some cover passes the check. -/
theorem booleanConditionCoveredByBool_complete (condition : List BooleanLiteral)
    (covers : List (List BooleanLiteral))
    (hconsistent : BooleanConditionConsistent condition)
    (hcovered
      : ∀ assignment : BoolCase,
          booleanConditionAllows (boolCaseVariableValues assignment) condition = true
          -> ∃ cover ∈ covers,
              booleanConditionAllows (boolCaseVariableValues assignment) cover = true)
    : booleanConditionCoveredByBool condition covers = true := by
  unfold booleanConditionCoveredByBool
  cases huncovered : uncoveredBooleanConditions [condition] covers with
  | nil => rfl
  | cons remainder rest =>
      exfalso
      obtain ⟨hremainderConsistent, ⟨original, horiginal, hextends⟩, hrefutes⟩ :=
        mem_uncoveredBooleanConditions covers [condition]
          (fun c hc => by rw [List.mem_singleton.mp hc]; exact hconsistent) remainder
          (by rw [huncovered]; exact List.mem_cons_self)
      rw [List.mem_singleton] at horiginal
      subst horiginal
      obtain ⟨cover, hcover, hallows⟩ :=
        hcovered (clauseAssignment remainder)
          ((booleanConditionAllows_iff _ _).mpr fun literal hliteral =>
            clauseAssignment_allows hremainderConsistent (hextends literal hliteral))
      obtain ⟨literal, hliteral, hcomplement⟩ := hrefutes cover hcover
      have hfalse := clauseAssignment_refutes hremainderConsistent hcomplement
      rw [(booleanConditionAllows_iff _ _).mp hallows literal hliteral] at hfalse
      cases hfalse

theorem BooleanLiteral.variableName_complement (literal : BooleanLiteral)
    : literal.complement.variableName = literal.variableName := by
  cases literal <;> rfl

/-- A consistent clause, a positive literal added for each variable of `variables` it does
not mention: consistent still, and its assignment gives every such variable a value. -/
theorem clauseAssignment_padded {clause : List BooleanLiteral}
    (hconsistent : BooleanConditionConsistent clause) (variables : List Name)
    : let padded :=
        clause
        ++ (variables.filter
              fun variableName =>
                !clause.any fun literal => literal.variableName == variableName).map
            BooleanLiteral.positive
      BooleanConditionConsistent padded
      ∧ ∀ variableName ∈ variables,
          ∃ value,
            inputValueBoolean? (boolCaseVariableValues (clauseAssignment padded))
              (.variable variableName)
            = some value := by
  intro padded
  have hpadding :
      ∀ literal,
        literal
          ∈ (variables.filter
                fun variableName =>
                  !clause.any fun literal => literal.variableName == variableName).map
              BooleanLiteral.positive
        -> (∃ variableName, literal = .positive variableName)
          ∧ ∀ other ∈ clause, other.variableName ≠ literal.variableName := by
    intro literal hliteral
    obtain ⟨variableName, hvariable, rfl⟩ := List.mem_map.mp hliteral
    have hfree := (List.mem_filter.mp hvariable).2
    refine ⟨⟨variableName, rfl⟩, fun other hother hsame => ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hfree
    exact hfree other hother hsame
  have hpaddedConsistent : BooleanConditionConsistent padded := by
    intro literal hliteral hcomplement
    rcases List.mem_append.mp hliteral with hin | hin <;>
      rcases List.mem_append.mp hcomplement with hcin | hcin
    · exact hconsistent literal hin hcin
    · exact (hpadding _ hcin).2 literal hin (BooleanLiteral.variableName_complement literal).symm
    · exact (hpadding _ hin).2 _ hcin (BooleanLiteral.variableName_complement literal)
    · obtain ⟨⟨name, hname⟩, -⟩ := hpadding _ hin
      obtain ⟨⟨name', hname'⟩, -⟩ := hpadding _ hcin
      subst hname
      cases hname'
  refine ⟨hpaddedConsistent, fun variableName hvariable => ?_⟩
  by_cases hmentioned : ∃ literal ∈ clause, literal.variableName = variableName
  · obtain ⟨literal, hliteral, rfl⟩ := hmentioned
    exact ⟨_, inputValueBoolean?_clauseAssignment padded hpaddedConsistent literal
      (List.mem_append_left _ hliteral)⟩
  · have hpadded : BooleanLiteral.positive variableName ∈ padded := by
      refine List.mem_append_right _ (List.mem_map.mpr ⟨variableName, ?_, rfl⟩)
      refine List.mem_filter.mpr ⟨hvariable, ?_⟩
      simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
      exact fun literal hliteral hsame => hmentioned ⟨literal, hliteral, hsame⟩
    exact ⟨_, inputValueBoolean?_clauseAssignment padded hpaddedConsistent _ hpadded⟩

/-- Coverage holds with more covers: a consistent condition the check finds covered by
`covers` it finds covered by any list holding them. The assignment read off a clause left
uncovered by the larger list, given a value for every variable of `covers`, satisfies the
condition and refutes every cover, which `booleanConditionCoveredByBool_sound` rules out.
-/
theorem booleanConditionCoveredByBool_mono {condition : List BooleanLiteral}
    {covers more : List (List BooleanLiteral)}
    (hconsistent : BooleanConditionConsistent condition)
    (hmore : ∀ cover ∈ covers, cover ∈ more)
    (hcovered : booleanConditionCoveredByBool condition covers = true)
    : booleanConditionCoveredByBool condition more = true := by
  unfold booleanConditionCoveredByBool
  cases huncovered : uncoveredBooleanConditions [condition] more with
  | nil => rfl
  | cons remainder rest =>
      exfalso
      obtain ⟨hremainderConsistent, ⟨original, horiginal, hextends⟩, hrefutes⟩ :=
        mem_uncoveredBooleanConditions more [condition]
          (fun c hc => by rw [List.mem_singleton.mp hc]; exact hconsistent) remainder
          (by rw [huncovered]; exact List.mem_cons_self)
      rw [List.mem_singleton] at horiginal
      subst horiginal
      obtain ⟨hpaddedConsistent, hvalues⟩ :=
        clauseAssignment_padded hremainderConsistent (booleanConditionsVariables covers)
      obtain ⟨cover, hcover, hcoverAllows⟩ :=
        booleanConditionCoveredByBool_sound original covers hcovered _ hvalues
          ((booleanConditionAllows_iff _ _).mpr fun literal hliteral =>
            clauseAssignment_allows hpaddedConsistent
              (List.mem_append_left _ (hextends literal hliteral)))
      obtain ⟨literal, hliteral, hcomplement⟩ := hrefutes cover (hmore cover hcover)
      have hfalse :=
        clauseAssignment_refutes hpaddedConsistent (List.mem_append_left _ hcomplement)
      rw [(booleanConditionAllows_iff _ _).mp hcoverAllows literal hliteral] at hfalse
      cases hfalse

theorem BooleanLiteral.complement_not_allows (variableValues : VariableValues)
    (literal : BooleanLiteral) (hallows : literal.allows variableValues = true)
    : literal.complement.allows variableValues = false := by
  cases literal with
  | positive name =>
      cases hvalue : inputValueBoolean? variableValues (.variable name) <;>
        simp_all [BooleanLiteral.allows, BooleanLiteral.complement,
          BooleanLiteral.toDirective, directiveAllowsSelectionBool]
  | negative name =>
      cases hvalue : inputValueBoolean? variableValues (.variable name) <;>
        simp_all [BooleanLiteral.allows, BooleanLiteral.complement,
          BooleanLiteral.toDirective, directiveAllowsSelectionBool]

/-- A condition some variable values satisfy is consistent. -/
theorem booleanConditionConsistent_of_allows {variableValues : VariableValues}
    {condition : List BooleanLiteral}
    (hallows : booleanConditionAllows variableValues condition = true)
    : BooleanConditionConsistent condition := by
  intro literal hliteral hcomplement
  have hboth := (booleanConditionAllows_iff variableValues condition).mp hallows
  have hfalse :=
    BooleanLiteral.complement_not_allows variableValues literal (hboth literal hliteral)
  rw [hboth _ hcomplement] at hfalse
  cases hfalse

/-- A canonical condition is consistent. -/
theorem booleanConditionConsistent_of_canonical {source target : List BooleanLiteral}
    (hcanonical : canonicalBooleanCondition source = some target)
    : BooleanConditionConsistent target := by
  obtain ⟨values, hvalues⟩ := canonicalBooleanCondition_some_satisfiable hcanonical
  exact booleanConditionConsistent_of_allows hvalues

end SelectionConditions
end GraphQL
