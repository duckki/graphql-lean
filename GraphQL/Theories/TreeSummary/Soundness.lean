import GraphQL.Theories.AnnotatedExecution
import GraphQL.Theories.TreeSummary.Core

/-! Concrete and abstract response interpretations used by tree-summary soundness. -/

namespace GraphQL
namespace TreeSummary

open GraphQL.AnnotatedExecution

universe u v

-----------------------------------------------------------------------------------------
-- Abstract algebra folding of annotated responses
-----------------------------------------------------------------------------------------

-- Replays only the child-response shape of one completed field value in an abstract
-- algebra. Null and scalar values have no child fields, objects contribute one child
-- summary closed at their runtime type, and lists combine the child shapes of their
-- elements. Analyses define any numeric cardinality or cost measure separately.
mutual
  def foldChildSummaryForValue (algebra : Algebra) (childSummary : algebra.Summary)
      : AnnotatedResponseValue -> algebra.Summary
    | .null => algebra.empty
    | .scalar _value => algebra.empty
    | .object runtimeType _fields => algebra.object runtimeType childSummary
    | .list values => foldChildSummaryForValues algebra childSummary values

  def foldChildSummaryForValues (algebra : Algebra) (childSummary : algebra.Summary)
      : List AnnotatedResponseValue -> algebra.Summary
    | [] => algebra.empty
    | value :: rest =>
        algebra.combine
          (foldChildSummaryForValue algebra childSummary value)
          (foldChildSummaryForValues algebra childSummary rest)
end

-----------------------------------------------------------------------------------------
-- Concrete algebra over annotated responses
-----------------------------------------------------------------------------------------

/-- A concrete algebra observes the exact resolver call selected by one execution.
`child` is synthesized from the object fields contained in the completed value; lists
combine the child summaries of all returned items. `object` closes the fields of one
returned object at its runtime type, defaulting to the identity. There is intentionally
no concrete `join`: execution has already selected one runtime path. -/
structure ConcreteAlgebra where
  Summary : Type u
  empty : Summary
  combine : Summary -> Summary -> Summary
  field : ResolvedFieldProvenance -> AnnotatedResponseValue -> Summary -> Summary
  object : Name -> Summary -> Summary := fun _runtimeType summary => summary

/-- Concrete response folds form a monoid. A value is the witness used when execution
regrouping changes only the association of simultaneously returned fields. -/
structure ConcreteAlgebra.Lawful (algebra : ConcreteAlgebra.{u}) : Prop where
  combine_assoc
    : ∀ left middle right,
        algebra.combine (algebra.combine left middle) right
        = algebra.combine left (algebra.combine middle right)
  empty_combine : ∀ value, algebra.combine algebra.empty value = value
  combine_empty : ∀ value, algebra.combine value algebra.empty = value

-----------------------------------------------------------------------------------------
-- Concrete algebra folding of annotated responses
-----------------------------------------------------------------------------------------

-- Folds an annotated response. Lists combine the summaries of their returned items, and
-- object fields combine the summaries of response-name groups executed together before
-- the object closes them at its runtime type.
mutual
  def foldAnnotatedResponseValue (algebra : ConcreteAlgebra)
      : AnnotatedResponseValue -> algebra.Summary
    | .null => algebra.empty
    | .scalar _value => algebra.empty
    | .object runtimeType fields =>
        algebra.object runtimeType (foldAnnotatedResponseFields algebra fields)
    | .list values => foldAnnotatedResponseValues algebra values

  def foldAnnotatedResponseValues (algebra : ConcreteAlgebra)
      : List AnnotatedResponseValue -> algebra.Summary
    | [] => algebra.empty
    | value :: rest =>
        algebra.combine
          (foldAnnotatedResponseValue algebra value)
          (foldAnnotatedResponseValues algebra rest)

  def foldAnnotatedResponseFields (algebra : ConcreteAlgebra)
      : List AnnotatedResponseField -> algebra.Summary
    | [] => algebra.empty
    | .resolved _responseName call value :: rest =>
        algebra.combine
          (algebra.field call value (foldAnnotatedResponseValue algebra value))
          (foldAnnotatedResponseFields algebra rest)
end

/-- Interprets the result of executing one collected-field boundary. Null bubbling or
another boundary error contributes the concrete algebra's empty observation. -/
def foldAnnotatedResponseFieldsResult (algebra : ConcreteAlgebra)
    : Execution.Result (List AnnotatedResponseField) -> algebra.Summary
  | .error _errors => algebra.empty
  | .ok (fields, _errors) => foldAnnotatedResponseFields algebra fields

/-- Folds a completed annotated response through a concrete algebra. The root object's
fields are folded without closing the object: they correspond to the operation summary,
which no field transfer closes either. -/
def foldAnnotatedResponse (algebra : ConcreteAlgebra) (annotated : AnnotatedResponse)
    : algebra.Summary :=
  match annotated.data with
  | .object _runtimeType fields => foldAnnotatedResponseFields algebra fields
  | data => foldAnnotatedResponseValue algebra data

-- Every object returned directly by a field value, through any list wrappers, has a
-- runtime type the named output type includes. Execution checks this before completing
-- an object (`completeAnnotatedResponseValue`).
mutual
  def responseValueObjectTypesIncluded (schema : Schema) (typeName : Name)
      : AnnotatedResponseValue -> Prop
    | .null => True
    | .scalar _value => True
    | .object runtimeType _fields => schema.typeIncludesObjectBool typeName runtimeType
    | .list values => responseValuesObjectTypesIncluded schema typeName values

  def responseValuesObjectTypesIncluded (schema : Schema) (typeName : Name)
      : List AnnotatedResponseValue -> Prop
    | [] => True
    | value :: rest =>
        responseValueObjectTypesIncluded schema typeName value
        ∧ responseValuesObjectTypesIncluded schema typeName rest
end

-----------------------------------------------------------------------------------------
-- Core soundness contract
-----------------------------------------------------------------------------------------

/-- Backend-independent obligations relating one concrete response fold to one abstract
summary algebra. Exact and syntactic traversal contracts extend this core with only the
field-transfer obligation specific to their grouping strategy.

`object_sound` closes the fields of one returned object. Execution resolves all of them
at the object's runtime type, which the premise records; an analysis whose summaries
distinguish parent runtime types needs it to close per type. With the default identity
hooks the law is the premise itself and need not be supplied. -/
structure SoundnessCore (concrete : ConcreteAlgebra.{u}) (abstract : Algebra.{v})
    : Type (max u v) where
  approximates : concrete.Summary -> abstract.Summary -> Prop
  concreteLawful : concrete.Lawful
  abstractLawful : abstract.Lawful
  empty_sound : approximates concrete.empty abstract.empty
  combine_sound
    : ∀ concreteLeft abstractLeft concreteRight abstractRight,
        approximates concreteLeft abstractLeft
        -> approximates concreteRight abstractRight
        -> approximates (concrete.combine concreteLeft concreteRight)
            (abstract.combine abstractLeft abstractRight)
  approximates_upward
    : ∀ concreteValue abstractLower abstractUpper,
        approximates concreteValue abstractLower
        -> abstractLawful.le abstractLower abstractUpper
        -> approximates concreteValue abstractUpper
  object_sound
    : ∀ runtimeType (fields : List AnnotatedResponseField) abstractFields,
        (∀ field, field ∈ fields -> field.provenance.parentType = runtimeType)
        -> approximates (foldAnnotatedResponseFields concrete fields) abstractFields
        -> approximates
            (concrete.object runtimeType (foldAnnotatedResponseFields concrete fields))
            (abstract.object runtimeType abstractFields) := by
    intro _runtimeType _fields _abstractFields _hparents hfields
    exact hfields

end TreeSummary
end GraphQL
