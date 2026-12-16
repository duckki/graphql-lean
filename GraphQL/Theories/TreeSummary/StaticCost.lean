import GraphQL.Theories.TreeSummary.Soundness
import GraphQL.Theories.TreeSummary.ExactCasesOptimality
import GraphQL.Theories.TreeSummary.Syntactic
import GraphQL.SchemaWellFormedness
import GraphQL.Validation
import GraphQL.Theories.QueryInclusion

/-! Static analysis for the IBM GraphQL Cost Directives specification.

The core schema syntax deliberately omits custom directives. `CostModel` supplies the
information that an IBM cost-directive schema would carry through `@cost` and
`@listSize`, plus a finite fallback for lists that the specification otherwise treats as
unbounded. The analysis folds a condition tree and returns maximum IBM type and field
costs for a query. This formalization uses integral costs instead of the specification's
decimal weights.
-/

namespace GraphQL
namespace TreeSummary
namespace StaticCost

open GraphQL.AnnotatedExecution

-----------------------------------------------------------------------------------------
-- External cost and list-size model
-----------------------------------------------------------------------------------------

/-- A schema field coordinate, used as the target of field metadata. -/
structure FieldCoordinate where
  parentType : Name
  fieldName : Name
deriving Repr, DecidableEq

/-- A schema location supported by IBM's `@cost` directive in the scoped syntax. -/
inductive CostCoordinate where
  | typeDefinition (typeName : Name)
  | fieldDefinition (field : FieldCoordinate)
  | argumentDefinition (field : FieldCoordinate) (argumentName : Name)
  | inputFieldDefinition (inputType : Name) (fieldName : Name)
deriving Repr, DecidableEq

/-- The information represented by one IBM `@listSize` application. Names are already
parsed instead of being stored in their SDL string form. -/
structure ListSize where
  assumedSize : Option Nat := none
  slicingArguments : List Name := []
  sizedFields : List Name := []
  requireOneSlicingArgument : Bool := true
deriving Repr

/-- Static-cost metadata kept separate from `Schema` because this project does not model
custom schema directives. Cost weights are signed so argument and input-field weights
can reduce a resolver's call cost; each complete field cost is clamped at zero. -/
structure CostModel where
  defaultListSize : Nat
  cost : CostCoordinate -> Option Int := fun _coordinate => none
  listSize : FieldCoordinate -> Option ListSize := fun _field => none

/-- IBM reports type cost and field cost independently. Type cost is signed because the
specification permits negative type weights. Field cost remains nonnegative because
every complete field-call cost is clamped at zero. -/
structure Cost where
  typeCost : Int
  fieldCost : Nat
deriving Repr, DecidableEq

namespace Cost

def zero : Cost := { typeCost := 0, fieldCost := 0 }

def add (left right : Cost) : Cost :=
  {
    typeCost := left.typeCost + right.typeCost
    fieldCost := left.fieldCost + right.fieldCost
  }

instance : LE Cost where
  le lower upper :=
    lower.typeCost ≤ upper.typeCost ∧ lower.fieldCost ≤ upper.fieldCost

instance : DecidableRel (fun lower upper : Cost => lower ≤ upper) :=
  fun lower upper => by
    change Decidable
      (lower.typeCost ≤ upper.typeCost ∧ lower.fieldCost ≤ upper.fieldCost)
    infer_instance

instance : OfNat Cost 0 where
  ofNat := zero

instance : Add Cost where
  add := add

end Cost

/-- Static query analysis bounds every response, including executions where a nullable
value or an error contributes no returned type. Its synthesized contributions are
therefore nonnegative even though the concrete IBM type cost is signed. Keeping this
invariant in the carrier lets the generic tree-summary order use zero as its bottom. -/
structure Bound where
  typeCost : Nat
  fieldCost : Nat
deriving Repr, DecidableEq

namespace Bound

def zero : Bound := { typeCost := 0, fieldCost := 0 }

def add (left right : Bound) : Bound :=
  {
    typeCost := left.typeCost + right.typeCost
    fieldCost := left.fieldCost + right.fieldCost
  }

def max (left right : Bound) : Bound :=
  {
    typeCost := Nat.max left.typeCost right.typeCost
    fieldCost := Nat.max left.fieldCost right.fieldCost
  }

def scale (count : Nat) (bound : Bound) : Bound :=
  {
    typeCost := count * bound.typeCost
    fieldCost := count * bound.fieldCost
  }

instance : LE Bound where
  le lower upper :=
    lower.typeCost ≤ upper.typeCost ∧ lower.fieldCost ≤ upper.fieldCost

instance : DecidableRel (fun lower upper : Bound => lower ≤ upper) :=
  fun lower upper => by
    change Decidable
      (lower.typeCost ≤ upper.typeCost ∧ lower.fieldCost ≤ upper.fieldCost)
    infer_instance

def toCost (bound : Bound) : Cost :=
  {
    typeCost := Int.ofNat bound.typeCost
    fieldCost := bound.fieldCost
  }

instance : OfNat Bound 0 where
  ofNat := zero

end Bound

-----------------------------------------------------------------------------------------
-- Input and schema cost helpers
-----------------------------------------------------------------------------------------

def typeRefIsListOutput : TypeRef -> Bool
  | .named _typeName => false
  | .list _inner => true
  | .nonNull inner => typeRefIsListOutput inner

def fieldCoordinate (parentType fieldName : Name) : FieldCoordinate :=
  { parentType, fieldName }

def defaultTypeCost (typeDefinition : TypeDefinition) : Nat :=
  match typeDefinition with
  | .object _objectType => 1
  | .interface _interfaceType => 1
  | .union _unionType => 1
  | .inputObject _inputObjectType => 1
  | .builtinScalar _scalar => 0
  | .customScalar _scalar => 0
  | .enum _enumType => 0

-- The weight of one returned object of runtime type `typeName`: its modeled signed
-- `@cost` value, or IBM's composite default of one.
def objectTypeCost (model : CostModel) (typeName : Name) : Int :=
  (model.cost (.typeDefinition typeName)).getD 1

-- Object, scalar, and enum weights use the modeled signed `@cost` value when present.
-- An abstract type's own weight is the maximum possible concrete-object weight. Static
-- bounds charge returned objects per runtime type, so this only seeds them. The maximum
-- is not seeded with zero: exclusively negative possible-type weights remain negative.
def namedTypeCost (schema : Schema) (model : CostModel) (typeName : Name) : Int :=
  match schema.lookupType typeName with
  | none => 0
  | some (.interface _interfaceType)
  | some (.union _unionType) =>
      let possibleTypes := schema.getPossibleTypes typeName
      (possibleTypes.map (objectTypeCost model)) |>.max? |>.getD 1
  | some typeDefinition =>
      match model.cost (.typeDefinition typeName) with
      | some weight => weight
      | none => Int.ofNat (defaultTypeCost typeDefinition)

def outputTypeCost (schema : Schema) (model : CostModel) (outputType : TypeRef) : Int :=
  namedTypeCost schema model outputType.namedType

-- The syntactic backend factors common field transfers. That transformation duplicates
-- return-type contributions and is order-preserving only when type costs are
-- nonnegative: both named-type weights and the weights charged to returned objects.
-- Negative argument and input-field weights do not affect this predicate: they are
-- already combined and clamped at the field-call boundary.
def TypeCostsNonnegative (schema : Schema) (model : CostModel) : Prop :=
  ∀ typeName, 0 ≤ namedTypeCost schema model typeName ∧ 0 ≤ objectTypeCost model typeName

def defaultFieldWeight (schema : Schema) (outputType : TypeRef) : Nat :=
  match schema.lookupType outputType.namedType with
  | some typeDefinition => defaultTypeCost typeDefinition
  | none => 0

-- StaticCost consumes the successful schema-coerced argument map produced by
-- `Execution.coerceArgumentValues`. A coercion error invokes no resolver and therefore
-- contributes no argument values; the containing field transfer still accounts for the
-- response field itself.
namespace Internal

def argumentCoercionResultArguments : Execution.ArgumentCoercionResult -> List Argument
  | .success arguments => arguments.map Execution.CoercedArgument.toArgument
  | .error => []

-- Keeping every value for a name leaves this
-- low-level helper total on arbitrary argument maps; execution-produced maps have
-- unique names. The cost fold is proved semantically insensitive to input-object field
-- order.
def argumentValues (arguments : List Argument) (argumentName : Name) : List InputValue :=
  (arguments.filterMap
    fun argument =>
      if argument.name == argumentName then some argument.value else none)

-- IBM slicing arguments have type `Int` (possibly non-null). Negative values are
-- conservatively clamped to zero by the integral model.
def inferListSize? (value : InputValue) : Option Nat :=
  match value with
  | .int size => some size.toNat
  | _ => none

def slicingArgumentSize? (arguments : List Argument) (argumentName : Name)
    : Option Nat := do
  ((argumentValues arguments argumentName).filterMap inferListSize?).max?

-- Slicing values take precedence over `assumedSize`; when several are available their
-- maximum preserves the static upper bound. `requireOneSlicingArgument` is validation
-- metadata and does not make this total estimator partial.
def expectedSize? (listSize : ListSize) (arguments : List Argument) : Option Nat :=
  (listSize.slicingArguments.filterMap (slicingArgumentSize? arguments)).max?
  |>.orElse (fun _unit => listSize.assumedSize)

private def inputCoordinateWeight (schema : Schema) (model : CostModel)
    (coordinate : CostCoordinate) (definition : InputValueDefinition)
    : Int :=
  match model.cost coordinate with
  | some weight => weight
  | none =>
      match schema.lookupType definition.inputType.namedType with
      | some typeDefinition => Int.ofNat (defaultTypeCost typeDefinition)
      | none => 0

-- Cost of one effective argument or input field. Its coordinate weight is paid once;
-- list values then sum the costs of input fields used inside their elements without
-- repeating the containing argument or input-field weight. Missing/default semantics
-- have already been materialized, so this fold is structural even for recursive input
-- object types.
mutual
  def resolvedInputValueCost (schema : Schema) (model : CostModel)
      (includeOwnWeight : Bool) (coordinate : CostCoordinate)
      (definition : InputValueDefinition)
      : InputValue -> Int
    | .list values =>
        let ownWeight :=
          if includeOwnWeight then
            inputCoordinateWeight schema model coordinate definition
          else
            0
        ownWeight + resolvedInputValuesCost schema model coordinate definition values
    | .object fields =>
        let ownWeight :=
          if includeOwnWeight then
            inputCoordinateWeight schema model coordinate definition
          else
            0
        match schema.lookupInputObject definition.inputType.namedType with
        | none => ownWeight
        | some inputObject =>
            ownWeight + resolvedInputObjectFieldsCost schema model inputObject fields
    | _ =>
        if includeOwnWeight then
          inputCoordinateWeight schema model coordinate definition
        else
          0
  termination_by value => sizeOf value
  decreasing_by
    all_goals
      simp_wf

  def resolvedInputValuesCost (schema : Schema) (model : CostModel)
      (coordinate : CostCoordinate) (definition : InputValueDefinition)
      : List InputValue -> Int
    | [] => 0
    | value :: rest =>
        resolvedInputValueCost schema model false coordinate definition value
        + resolvedInputValuesCost schema model coordinate definition rest
  termination_by values => sizeOf values
  decreasing_by
    all_goals
      simp_wf
      omega

  def resolvedInputObjectFieldsCost (schema : Schema) (model : CostModel)
      (inputObject : InputObjectType)
      : List (Name × InputValue) -> Int
    | [] => 0
    | (fieldName, value) :: rest =>
        (match Schema.lookupArgumentDefinition inputObject.inputFields fieldName with
          | none => 0
          | some fieldDefinition =>
              resolvedInputValueCost schema model true
                (.inputFieldDefinition inputObject.name fieldName) fieldDefinition value)
        + resolvedInputObjectFieldsCost schema model inputObject rest
  termination_by fields => sizeOf fields
  decreasing_by
    all_goals
      simp_wf
      omega
end

def inputValueCost (schema : Schema) (model : CostModel)
    (coordinate : CostCoordinate) (definition : InputValueDefinition) (value : InputValue)
    : Int :=
  resolvedInputValueCost schema model true coordinate definition value

def argumentsCost (schema : Schema) (model : CostModel)
    (field : FieldCoordinate)
    (definitions : List InputValueDefinition) (arguments : List Argument)
    : Int :=
  definitions.foldl
    (fun cost definition =>
      let values := argumentValues arguments definition.name
      let argumentCost :=
        (values.map
          fun value =>
            inputValueCost schema model
              (.argumentDefinition field definition.name) definition value).max?
        |>.getD 0
      cost + argumentCost)
    0

end Internal

-----------------------------------------------------------------------------------------
-- Tree-summary algebra for cost analysis
-----------------------------------------------------------------------------------------

/-- A resolved `sizedFields` entry waiting to be applied to a direct child field. -/
structure SizedField where
  fieldName : Name
  size : Nat
deriving Repr

/-- A cost bound parameterized by inherited direct-child size information and indexed by
the runtime object type whose fields it covers. Sibling fields add their bounds for the
same runtime type, so a returned object is charged the sum for its own type rather than
a sum of per-field maxima over all possible types. -/
abbrev Summary := List SizedField -> Name -> Bound

/-- Pointwise order on synthesized static-cost summaries. -/
def SummaryBound (lower upper : Summary) : Prop :=
  ∀ sizedFields runtimeType, lower sizedFields runtimeType ≤ upper sizedFields runtimeType

namespace Internal

def sizesForField (fieldName : Name) (sizedFields : List SizedField) : List Nat :=
  sizedFields.filterMap
    fun sizedField =>
      if sizedField.fieldName == fieldName then some sizedField.size else none

def inheritedSize? (fieldName : Name) (sizedFields : List SizedField) : Option Nat :=
  (sizesForField fieldName sizedFields).max?

def resolvedSizedFields (listSize : ListSize) (expectedSize : Option Nat)
    : List SizedField :=
  match expectedSize with
  | none => []
  | some size =>
      listSize.sizedFields.map fun fieldName => { fieldName, size }

def expectedListSize? (model : CostModel) (coordinate : FieldCoordinate)
    (arguments : List Argument)
    : Option Nat :=
  (model.listSize coordinate).bind fun annotation => expectedSize? annotation arguments

def childSizedFields (model : CostModel) (coordinate : FieldCoordinate)
    (expectedSize : Option Nat)
    : List SizedField :=
  match model.listSize coordinate with
  | some annotation => resolvedSizedFields annotation expectedSize
  | none => []

def staticInstanceCount (model : CostModel) (coordinate : FieldCoordinate)
    (fieldName : Name)
    (definition : FieldDefinition) (expectedSize : Option Nat)
    (inheritedSizedFields : List SizedField)
    : Nat :=
  if typeRefIsListOutput definition.outputType then
    let ownExpectedSize :=
      match model.listSize coordinate with
      | some annotation =>
          if annotation.sizedFields.isEmpty then expectedSize else none
      | none => expectedSize
    (inheritedSize? fieldName inheritedSizedFields).getD
      (ownExpectedSize.getD model.defaultListSize)
  else
    1

def fieldCallWeight (schema : Schema) (model : CostModel)
    (coordinate : FieldCoordinate)
    (definition : FieldDefinition) (arguments : List Argument)
    : Int :=
  let ownWeight :=
    match model.cost (.fieldDefinition coordinate) with
    | some weight => weight
    | none => Int.ofNat (defaultFieldWeight schema definition.outputType)
  ownWeight + argumentsCost schema model coordinate definition.arguments arguments

def fieldCallCost (schema : Schema) (model : CostModel)
    (coordinate : FieldCoordinate)
    (definition : FieldDefinition) (arguments : List Argument)
    : Nat :=
  (fieldCallWeight schema model coordinate definition arguments).toNat

-- `(schema.getPossibleTypes typeName, namedTypeCost schema model typeName)` from one
-- type lookup.
def possibleTypesAndCost (schema : Schema) (model : CostModel) (typeName : Name)
    : ObjectTypeNames × Int :=
  match schema.lookupType typeName with
  | none => ([], 0)
  | some (.object objectType) => ([objectType.name], objectTypeCost model typeName)
  | some (.interface interfaceType) =>
      let possibleTypes := schema.objectTypesImplementingInterface interfaceType.name
      (possibleTypes, (possibleTypes.map (objectTypeCost model)).max?.getD 1)
  | some (.union unionType) =>
      (unionType.members, (unionType.members.map (objectTypeCost model)).max?.getD 1)
  | some typeDefinition =>
      (
        [],
        match model.cost (.typeDefinition typeName) with
        | some weight => weight
        | none => Int.ofNat (defaultTypeCost typeDefinition)
      )

-- The most expensive single value one field occurrence can return. A leaf value costs
-- the declared output type's weight. An object of runtime type `u` costs `u`'s weight
-- plus the child bound for `u`; each possible type's child bound is read once.
def returnedValueBound (schema : Schema) (model : CostModel) (outputType : TypeRef)
    (childCost : Name -> Bound)
    : Cost :=
  let (possibleTypes, outputCost) :=
    possibleTypesAndCost schema model outputType.namedType
  possibleTypes.foldl
    (fun bound runtimeType =>
      let child := childCost runtimeType
      {
        typeCost :=
          max bound.typeCost (objectTypeCost model runtimeType + Int.ofNat child.typeCost)
        fieldCost := max bound.fieldCost child.fieldCost
      })
    { typeCost := outputCost, fieldCost := 0 }

-- Low-level field transfer over the already-coerced resolver argument map, for one
-- parent runtime type.
def fieldUseCostAtParentType (schema : Schema) (model : CostModel)
    (parentType : Name)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) (arguments : List Argument)
    : Bound :=
  let coordinate := fieldCoordinate parentType fieldName
  match schema.lookupField parentType fieldName with
  | none => .zero
  | some definition =>
      let expectedSize := expectedListSize? model coordinate arguments
      let returned :=
        returnedValueBound schema model definition.outputType
          (childSummary (childSizedFields model coordinate expectedSize))
      let instanceCount :=
        staticInstanceCount model coordinate fieldName definition expectedSize
          inheritedSizedFields
      {
        typeCost := (Int.ofNat instanceCount * returned.typeCost).toNat
        fieldCost :=
          fieldCallCost schema model coordinate definition arguments
          + instanceCount * returned.fieldCost
      }

-- Request-aware entry to one parent-type transfer. Argument coercion happens exactly
-- where the schema field definition becomes known, matching `resolveFieldValue` and
-- annotated execution.
def fieldUseCostAtParentTypeWithVariables (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (parentType : Name)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) (arguments : List Argument)
    : Bound :=
  match schema.lookupField parentType fieldName with
  | none => .zero
  | some definition =>
      fieldUseCostAtParentType schema model parentType childSummary
        inheritedSizedFields fieldName
        (argumentCoercionResultArguments
          (Execution.coerceArgumentValues schema variableValues definition.arguments
            arguments))

-- A condition group contributes at each of its possible runtime object parents, and at
-- no other runtime type; concrete execution selects exactly one parent.
def groupCost (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (parentType : Name)
    : Bound :=
  if group.condition.possibleTypes.contains parentType then
    fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
      childSummary inheritedSizedFields group.representativeField.fieldName
      group.representativeField.arguments
  else
    .zero

end Internal

/-- The synthesized summary is a function of inherited, already-resolved `sizedFields`
metadata. This lets a bottom-up fold apply a parent field's list-size annotation to a
selected direct-child list. It is also indexed by the parent runtime type: `combine` and
`join` act separately at each type, and a field transfer takes its maximum over the
returned value's possible types only after siblings have been added. `object` reads one
returned object's entry; only proofs replay it. -/
def algebra (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : Algebra :=
  {
    Summary := Summary
    empty := fun _sizedFields _parentType => .zero
    field :=
      fun group childSummary sizedFields parentType =>
        Internal.groupCost schema model variableValues group childSummary sizedFields
          parentType
    combine :=
      fun left right sizedFields parentType =>
        Bound.add (left sizedFields parentType) (right sizedFields parentType)
    join :=
      fun left right sizedFields parentType =>
        Bound.max (left sizedFields parentType) (right sizedFields parentType)
    object :=
      fun runtimeType childSummary sizedFields _parentType =>
        childSummary sizedFields runtimeType
  }

-----------------------------------------------------------------------------------------
-- Public analysis entry points
-----------------------------------------------------------------------------------------

namespace ExactCases

/-- Exact-case estimate of a request under its coerced variable values. A request error
(`Execution.coerceVariableValues` returns `none`) estimates to zero, the cost of its null
response. A `@skip` or `@include` condition that does not resolve to a Boolean is false,
as in execution. -/
def estimateOperationWithVariables (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (operation : Operation)
    : Cost :=
  match Execution.coerceVariableValues operation variableValues with
  | none => .zero
  | some coercedVariableValues =>
      let selectionCost :=
        (TreeSummary.ExactCases.summarizeOperationWithVariables
          (algebra schema model) schema coercedVariableValues operation)
          [] schema.queryType
      {
        typeCost :=
          max 0
            (namedTypeCost schema model schema.queryType
              + Int.ofNat selectionCost.typeCost)
        fieldCost := selectionCost.fieldCost
      }

end ExactCases

namespace Syntactic

/-- Fast syntactic estimate of a request under its coerced variable values. A request
error estimates to zero. A `@skip` or `@include` condition that does not resolve to a
Boolean stays unknown, and both of its branches are joined. -/
def estimateOperationWithVariables (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (operation : Operation)
    : Cost :=
  match Execution.coerceVariableValues operation variableValues with
  | none => .zero
  | some coercedVariableValues =>
      let selectionCost :=
        (TreeSummary.Syntactic.summarizeOperationWithVariables
          (algebra schema model) schema coercedVariableValues operation)
          [] schema.queryType
      {
        typeCost :=
          max 0
            (namedTypeCost schema model schema.queryType
              + Int.ofNat selectionCost.typeCost)
        fieldCost := selectionCost.fieldCost
      }

end Syntactic

-----------------------------------------------------------------------------------------
-- Concrete cost specification: actual cost computed from AnnotatedResponse
-----------------------------------------------------------------------------------------

-- Analysis-specific multiplicity of returned, non-null cost-bearing values after list
-- wrappers are traversed. Null is still observed by the enclosing field rule, which
-- pays its resolver-call cost, but contributes no returned type or child cost.
namespace Internal

mutual
  def actualInstanceCount : AnnotatedResponseValue -> Nat
    | .null => 0
    | .scalar _value => 1
    | .object _runtimeType _fields => 1
    | .list values => actualInstanceCountList values

  def actualInstanceCountList : List AnnotatedResponseValue -> Nat
    | [] => 0
    | value :: rest =>
        actualInstanceCount value + actualInstanceCountList rest
end

-- The concrete value produced after one response boundary has been observed. It carries
-- both IBM actual costs and the response-list bound needed to relate actual
-- cardinalities to static estimates. `parentTypes` lists the parent runtime types of the
-- response fields folded directly into it; closing a returned object clears it.
structure ResponseObservation where
  cost : List SizedField -> Cost
  admissible : List SizedField -> Prop
  parentTypes : List Name

def ResponseObservation.empty : ResponseObservation :=
  {
    cost := fun _sizedFields => .zero
    admissible := fun _sizedFields => True
    parentTypes := []
  }

def ResponseObservation.combine (left right : ResponseObservation)
    : ResponseObservation :=
  {
    cost := fun sizedFields => Cost.add (left.cost sizedFields) (right.cost sizedFields)
    admissible :=
      fun sizedFields =>
        left.admissible sizedFields ∧ right.admissible sizedFields
    parentTypes := left.parentTypes ++ right.parentTypes
  }

def ResponseObservation.close (observation : ResponseObservation) : ResponseObservation :=
  { observation with parentTypes := [] }

-- Exact type cost contributed by the completed value: a leaf value pays its declared
-- type's weight and an object pays its runtime type's weight. Child field costs are
-- synthesized separately by the concrete response algebra.
mutual
  def responseValueTypeCost (schema : Schema) (model : CostModel) (outputType : TypeRef)
      : AnnotatedResponseValue -> Int
    | .null => 0
    | .scalar _value => outputTypeCost schema model outputType
    | .object runtimeType _fields => objectTypeCost model runtimeType
    | .list values =>
        responseValuesTypeCost schema model outputType values

  def responseValuesTypeCost (schema : Schema) (model : CostModel) (outputType : TypeRef)
      : List AnnotatedResponseValue -> Int
    | [] => 0
    | value :: rest =>
        responseValueTypeCost schema model outputType value
        + responseValuesTypeCost schema model outputType rest
end

def responseFieldCost (schema : Schema) (model : CostModel)
    (definition : ResolvedFieldProvenance)
    (value : AnnotatedResponseValue) (children : ResponseObservation)
    (_inheritedSizedFields : List SizedField)
    : Cost :=
  let coordinate := fieldCoordinate definition.parentType definition.fieldName
  match schema.lookupField definition.parentType definition.fieldName with
  | none => .zero
  | some schemaDefinition =>
      let arguments := argumentCoercionResultArguments definition.coercedArguments
      let expectedSize := expectedListSize? model coordinate arguments
      let childContext := childSizedFields model coordinate expectedSize
      let callWeight := fieldCallWeight schema model coordinate schemaDefinition arguments
      match value with
      | .list values =>
          {
            typeCost :=
              responseValuesTypeCost schema model schemaDefinition.outputType values
              + (children.cost childContext).typeCost
            fieldCost := callWeight.toNat + (children.cost childContext).fieldCost
          }
      | .null =>
          { typeCost := 0, fieldCost := callWeight.toNat }
      | .scalar _scalar =>
          {
            typeCost := outputTypeCost schema model schemaDefinition.outputType
            fieldCost := callWeight.toNat
          }
      | .object runtimeType _fields =>
          {
            typeCost :=
              objectTypeCost model runtimeType + (children.cost childContext).typeCost
            fieldCost := callWeight.toNat + (children.cost childContext).fieldCost
          }

def responseFieldAdmissible (schema : Schema) (model : CostModel)
    (definition : ResolvedFieldProvenance)
    (value : AnnotatedResponseValue) (children : ResponseObservation)
    (inheritedSizedFields : List SizedField)
    : Prop :=
  let coordinate := fieldCoordinate definition.parentType definition.fieldName
  match schema.lookupField definition.parentType definition.fieldName with
  | none => children.admissible inheritedSizedFields
  | some schemaDefinition =>
      let arguments := argumentCoercionResultArguments definition.coercedArguments
      let expectedSize := expectedListSize? model coordinate arguments
      actualInstanceCount value
        ≤ staticInstanceCount model coordinate definition.fieldName schemaDefinition
            expectedSize inheritedSizedFields
      ∧ children.admissible (childSizedFields model coordinate expectedSize)

def responseFieldObservation (schema : Schema) (model : CostModel)
    (definition : ResolvedFieldProvenance)
    (value : AnnotatedResponseValue) (children : ResponseObservation)
    : ResponseObservation :=
  {
    cost :=
      fun sizedFields =>
        responseFieldCost schema model definition value children sizedFields
    admissible :=
      fun sizedFields =>
        responseFieldAdmissible schema model definition value children sizedFields
    parentTypes := [definition.parentType]
  }

end Internal

/-- Concrete static-cost semantics. -/
def concreteAlgebra (schema : Schema) (model : CostModel) : ConcreteAlgebra :=
  {
    Summary := Internal.ResponseObservation
    empty := .empty
    combine := Internal.ResponseObservation.combine
    field := Internal.responseFieldObservation schema model
    object := fun _runtimeType observation => observation.close
  }

namespace Internal

def evaluateAnnotatedResponse (schema : Schema) (model : CostModel)
    (response : AnnotatedResponse)
    : ResponseObservation :=
  TreeSummary.foldAnnotatedResponse (concreteAlgebra schema model) response

def responseRootCost (schema : Schema) (model : CostModel) (response : AnnotatedResponse)
    : Cost :=
  match response.data with
  | .object _runtimeType _fields =>
      { typeCost := namedTypeCost schema model schema.queryType, fieldCost := 0 }
  | _ => .zero

end Internal

/-- IBM query-response costs calculated from the annotated response. Field and argument
costs are paid once per resolver; returned values determine type counts, including the
query root. -/
def actualCost (schema : Schema) (model : CostModel) (response : AnnotatedResponse)
    : Cost :=
  Cost.add (Internal.responseRootCost schema model response)
    ((Internal.evaluateAnnotatedResponse schema model response).cost [])

-----------------------------------------------------------------------------------------
-- Soundness statements
-----------------------------------------------------------------------------------------

/-- The concrete response satisfies every list-size estimate encountered while matching
the operation to the response. This assumption is necessary: an estimated list size is
not an upper bound when a resolver returns more items than the model predicts. -/
def ResponseWithinEstimatedSizes (schema : Schema) (model : CostModel)
    (response : AnnotatedResponse)
    : Prop :=
  (Internal.evaluateAnnotatedResponse schema model response).admissible []

namespace ExactCases

/-- Default-executor soundness target, quantified over all resolvers, variable conditions,
and root source values. Its theorem witness is
`StaticCost.ExactCases.analysisWithVariablesSound` in the static-cost proof module. -/
def AnalysisWithVariablesSound (schema : Schema) (model : CostModel)
    (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> ∀ (ObjectRef : Type) (resolvers : Execution.Resolvers ObjectRef)
        (variableValues : Execution.VariableValues)
        (source : Execution.ResolverValue ObjectRef),
      ResponseWithinEstimatedSizes schema model
        (executeQueryAnnotated schema resolvers variableValues operation source)
      -> actualCost schema model
            (executeQueryAnnotated schema resolvers variableValues operation source)
          ≤ estimateOperationWithVariables schema model variableValues operation

end ExactCases

namespace Syntactic

/-- Default-executor soundness for the variable-aware syntactic estimator under the same
nonnegative-type-cost premise. Its theorem witness is
`StaticCost.Syntactic.analysisWithVariablesSound` in the static-cost proof module. -/
def AnalysisWithVariablesSound (schema : Schema) (model : CostModel)
    (operation : Operation)
    : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> TypeCostsNonnegative schema model
  -> ∀ (ObjectRef : Type) (resolvers : Execution.Resolvers ObjectRef)
        (variableValues : Execution.VariableValues)
        (source : Execution.ResolverValue ObjectRef),
      ResponseWithinEstimatedSizes schema model
        (executeQueryAnnotated schema resolvers variableValues operation source)
      -> actualCost schema model
            (executeQueryAnnotated schema resolvers variableValues operation source)
          ≤ estimateOperationWithVariables schema model variableValues operation

end Syntactic

-----------------------------------------------------------------------------------------
-- Optimality statements
-----------------------------------------------------------------------------------------

namespace ExactCases

/-- Local static-cost semantics used by the exact-case optimality theorem. Each field
outcome applies one deterministic modeled field transfer; condition alternatives remain
separate outcomes. -/
def outcomeSemantics (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : TreeSummary.ExactCases.OutcomeSemantics :=
  {
    Summary := Summary
    empty := fun _sizedFields _parentType => .zero
    combine :=
      fun left right sizedFields parentType =>
        Bound.add (left sizedFields parentType) (right sizedFields parentType)
    fieldOutcomes :=
      fun group childSummary =>
        OutcomeSet.singleton
          (fun sizedFields parentType =>
            Internal.groupCost schema model variableValues group childSummary sizedFields
              parentType)
  }

/-- The variable-aware exact-case summary is the pointwise least bound of its recursively
feasible modeled outcomes. Its witness is
`StaticCost.ExactCases.analysisWithVariablesOptimal` in the static-cost proof module. -/
def AnalysisWithVariablesOptimal (schema : Schema) (model : CostModel)
    (coercedVariableValues : Execution.VariableValues) (operation : Operation)
    : Prop :=
  Optimality.BestBound SummaryBound SummaryBound
    (TreeSummary.ExactCases.operationOutcomesWithVariables
      (outcomeSemantics schema model coercedVariableValues)
      schema coercedVariableValues operation)
    (TreeSummary.ExactCases.summarizeOperationWithVariables
      (algebra schema model) schema coercedVariableValues operation)

end ExactCases

-----------------------------------------------------------------------------------------
-- Monotonicity of estimate
-----------------------------------------------------------------------------------------

namespace ExactCases

/-- Selecting more response paths never lowers the exact-case estimate. `larger` includes
`operation` (`QueryInclusion.includes`) when, under every Boolean assignment of the
variables either query branches on, `larger` selects every response path `operation`
selects, with the same field and equivalent argument syntax at each step, and the
variables both queries define have the same type and default. Both queries are estimated
for the same request, which `larger` must accept: a request error estimates to zero.
Signed type weights are allowed.

Neither query needs to be in normal form: summaries are indexed by the parent runtime
type, so the estimate depends only on the fields collected at each runtime object, which
is what inclusion compares path by path. The request settles every `@skip` and `@include`
condition for both queries the same way, since a variable both use has one definition
and the exact-case estimator, like execution, treats a value that is not a Boolean as
false. Its theorem witness is `ExactCases.estimateMonotoneUnderInclusion`. -/
def EstimateMonotoneUnderInclusion (schema : Schema) (model : CostModel) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> ∀ (variableValues : Execution.VariableValues) (operation larger : Operation),
      Validation.operationDefinitionValid schema operation
      -> Validation.operationDefinitionValid schema larger
      -> QueryInclusion.includes schema larger operation
      -> (Execution.coerceVariableValues larger variableValues).isSome = true
      -> estimateOperationWithVariables schema model variableValues operation
          ≤ estimateOperationWithVariables schema model variableValues larger

end ExactCases

-----------------------------------------------------------------------------------------
-- Comparison with IBM's static rule
-----------------------------------------------------------------------------------------

/-! IBM's static analysis charges a field selected on an abstract parent its maximum cost
over the parent's possible runtime types, and a field returning an abstract type the
maximum weight of its possible object types plus a separately maximized child cost.
`IBMStatic` states that rule as a second tree-summary algebra, whose summaries are not
indexed by runtime type, so the per-runtime-type estimate can be compared with it. -/

namespace IBMStatic

/-- A cost bound parameterized by inherited direct-child size information only. -/
abbrev Summary := List SizedField -> Bound

namespace Internal

-- One parent-type transfer over the already-coerced resolver argument map. The returned
-- value is charged the declared output type's weight plus the whole child bound.
def fieldUseCostAtParentType (schema : Schema) (model : CostModel)
    (parentType : Name)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) (arguments : List Argument)
    : Bound :=
  let coordinate := fieldCoordinate parentType fieldName
  match schema.lookupField parentType fieldName with
  | none => .zero
  | some definition =>
      let expectedSize := StaticCost.Internal.expectedListSize? model coordinate arguments
      let childCost :=
        childSummary (StaticCost.Internal.childSizedFields model coordinate expectedSize)
      let instanceCount :=
        StaticCost.Internal.staticInstanceCount model coordinate fieldName definition
          expectedSize inheritedSizedFields
      {
        typeCost :=
          (Int.ofNat instanceCount
            * (outputTypeCost schema model definition.outputType
                + Int.ofNat childCost.typeCost)).toNat
        fieldCost :=
          StaticCost.Internal.fieldCallCost schema model coordinate definition arguments
          + instanceCount * childCost.fieldCost
      }

-- Request-aware entry to one parent-type transfer, coercing arguments as the
-- per-runtime-type transfer does.
def fieldUseCostAtParentTypeWithVariables (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (parentType : Name)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    (fieldName : Name) (arguments : List Argument)
    : Bound :=
  match schema.lookupField parentType fieldName with
  | none => .zero
  | some definition =>
      fieldUseCostAtParentType schema model parentType childSummary
        inheritedSizedFields fieldName
        (StaticCost.Internal.argumentCoercionResultArguments
          (Execution.coerceArgumentValues schema variableValues definition.arguments
            arguments))

-- A condition group is charged its maximum over its possible runtime parent types.
def groupCost (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (group : CollectedFieldGroup)
    (childSummary : Summary) (inheritedSizedFields : List SizedField)
    : Bound :=
  group.condition.possibleTypes.foldl
    (fun cost parentType =>
      Bound.max cost
        (fieldUseCostAtParentTypeWithVariables schema model variableValues parentType
          childSummary inheritedSizedFields group.representativeField.fieldName
          group.representativeField.arguments))
    .zero

end Internal

/-- IBM's static rule as a tree-summary algebra. Each field group contributes one bound,
maximized over its possible parent types before siblings are added. -/
def algebra (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues)
    : Algebra :=
  {
    Summary := Summary
    empty := fun _sizedFields => .zero
    field :=
      fun group childSummary sizedFields =>
        Internal.groupCost schema model variableValues group childSummary sizedFields
    combine :=
      fun left right sizedFields => Bound.add (left sizedFields) (right sizedFields)
    join :=
      fun left right sizedFields => Bound.max (left sizedFields) (right sizedFields)
  }

namespace ExactCases

/-- Exact-case estimate of a request under IBM's static rule, under its coerced variable
values. A request error estimates to zero. -/
def estimateOperationWithVariables (schema : Schema) (model : CostModel)
    (variableValues : Execution.VariableValues) (operation : Operation)
    : Cost :=
  match Execution.coerceVariableValues operation variableValues with
  | none => .zero
  | some coercedVariableValues =>
      let selectionCost :=
        (TreeSummary.ExactCases.summarizeOperationWithVariables
          (algebra schema model) schema coercedVariableValues operation)
          []
      {
        typeCost :=
          max 0
            (namedTypeCost schema model schema.queryType
              + Int.ofNat selectionCost.typeCost)
        fieldCost := selectionCost.fieldCost
      }

end ExactCases

end IBMStatic

namespace ExactCases

/-- The per-runtime-type estimate is never above IBM's static rule
(`IBMStatic.ExactCases.estimateOperationWithVariables`), for every operation and request.
Both estimates traverse the same exact-case forest. At each runtime type, the
per-runtime-type estimate adds sibling fields' costs at that type, while IBM's rule adds
each field's maximum over its possible parent types; and it charges an abstract return
the maximum over its possible types of that type's weight plus that type's child cost,
while IBM's rule adds the maximum weight to the maximum child cost. A maximum of sums
never exceeds the sum of the maxima, also for signed type weights. Its theorem witness
is `ExactCases.estimateWithinIBMStatic`. -/
def EstimateWithinIBMStatic (schema : Schema) (model : CostModel) : Prop :=
  ∀ (variableValues : Execution.VariableValues) (operation : Operation),
    estimateOperationWithVariables schema model variableValues operation
    ≤ IBMStatic.ExactCases.estimateOperationWithVariables schema model variableValues
        operation

end ExactCases

end StaticCost
end TreeSummary
end GraphQL
