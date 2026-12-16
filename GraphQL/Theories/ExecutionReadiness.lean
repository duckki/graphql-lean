import GraphQL.Execution
import GraphQL.SchemaWellFormedness
import GraphQL.Theories.SelectionConditions
import GraphQL.Validation

/-!
Execution-readiness definitions shared by theories.

Boolean-support extraction identifies the variables used by conditional execution;
completeness says that an environment gives every variable in that support a concrete
Boolean value. The coercion predicates describe argument readiness for one concrete
supplied-variable environment. Concrete argument defaults support constructing
coercible environments after validation. These conditions supplement operation
validity: an otherwise valid operation may reject a particular runtime assignment.
Semantic soundness states that the readiness predicates admit an execution with zero
counted errors. The separate static checker characterizes those predicates.
-/

namespace GraphQL

open Execution

-----------------------------------------------------------------------------------------
-- Boolean variables from operation
-----------------------------------------------------------------------------------------

-- Boolean environments are shared by analyses that explore conditional selections.
-- A case supplies concrete Boolean values and may be layered over an existing runtime
-- environment.
abbrev BoolVar := Name

mutual
  def inputValueBooleanVariables : InputValue -> List BoolVar
    | .variable name => [name]
    | .list values => inputValuesBooleanVariables values
    | .object fields => inputObjectFieldsBooleanVariables fields
    | _ => []

  def inputValuesBooleanVariables : List InputValue -> List BoolVar
    | [] => []
    | value :: rest =>
        inputValueBooleanVariables value ++ inputValuesBooleanVariables rest

  def inputObjectFieldsBooleanVariables : List (Name × InputValue) -> List BoolVar
    | [] => []
    | (_name, value) :: rest =>
        inputValueBooleanVariables value ++ inputObjectFieldsBooleanVariables rest
end

def directiveBooleanVariables : DirectiveApplication -> List BoolVar
  | .skip ifArgument => inputValueBooleanVariables ifArgument
  | .include ifArgument => inputValueBooleanVariables ifArgument

def directivesBooleanVariables : List DirectiveApplication -> List BoolVar
  | [] => []
  | directive :: rest =>
      directiveBooleanVariables directive ++ directivesBooleanVariables rest

mutual
  def selectionBooleanVariables : Selection -> List BoolVar
    | .field _responseName _fieldName _arguments directives selectionSet =>
        directivesBooleanVariables directives ++ selectionSetBooleanVariables selectionSet
    | .inlineFragment _typeCondition directives selectionSet =>
        directivesBooleanVariables directives ++ selectionSetBooleanVariables selectionSet

  def selectionSetBooleanVariables : List Selection -> List BoolVar
    | [] => []
    | selection :: rest =>
        selectionBooleanVariables selection ++ selectionSetBooleanVariables rest
end

def boolVariableMem (varName : BoolVar) : List BoolVar -> Bool
  | [] => false
  | candidate :: rest =>
      if candidate == varName then true else boolVariableMem varName rest

def dedupBoolVars : List BoolVar -> List BoolVar
  | [] => []
  | varName :: rest =>
      let dedupedRest := dedupBoolVars rest
      if boolVariableMem varName dedupedRest then
        dedupedRest
      else
        varName :: dedupedRest

-- Named operation-global Boolean-variable support used by execution and normalization
-- theories.
def operationBoolVars (operation : Operation) : List BoolVar :=
  dedupBoolVars (selectionSetBooleanVariables operation.selectionSet)

-----------------------------------------------------------------------------------------
-- Boolean variable assignment completeness
-----------------------------------------------------------------------------------------

-- A runtime variable environment is complete for a Boolean-variable support when
-- every variable in that support resolves to a Boolean value.
def boolVarsComplete (variables : List BoolVar) (variableValues : VariableValues)
    : Prop :=
  ∀ varName,
    varName ∈ variables
    -> ∃ value, inputValueBoolean? variableValues (.variable varName) = some value

def operationBoolVarsComplete (operation : Operation) (variableValues : VariableValues)
    : Prop :=
  boolVarsComplete (operationBoolVars operation) variableValues

-- Every Boolean variable of the operation resolves to a Boolean in the coerced variable
-- values. A request error leaves nothing to execute, so it imposes no requirement.
def coercedOperationBoolVarsComplete (operation : Operation)
    (variableValues : VariableValues)
    : Prop :=
  ∀ coercedValues,
    coerceVariableValues operation variableValues = some coercedValues
    -> operationBoolVarsComplete operation coercedValues

-----------------------------------------------------------------------------------------
-- Boolean variable assignments
-----------------------------------------------------------------------------------------

abbrev BoolCase := List (BoolVar × Bool)

def boolCaseVariableValues (boolCase : BoolCase) (base : VariableValues := [])
    : VariableValues :=
  boolCase.map (fun entry => (entry.1, .boolean entry.2)) ++ base

-----------------------------------------------------------------------------------------
-- Argument coercion safety
-----------------------------------------------------------------------------------------

mutual
  def selectionArgumentsCoercible (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      : Selection -> Prop
    | .field _responseName fieldName arguments directives selectionSet =>
        selectionDirectivesAllowBool variableValues directives = true
        -> ∀ definition,
            schema.lookupField parentType fieldName = some definition
            -> (coerceArgumentValues schema variableValues definition.arguments
                    arguments).isSuccess
                  = true
                ∧ ∀ runtimeType,
                    schema.typeIncludesObjectBool definition.outputType.namedType
                        runtimeType
                      = true
                    -> selectionSetArgumentsCoercible schema variableValues runtimeType
                        selectionSet
    | .inlineFragment typeCondition directives selectionSet =>
        selectionDirectivesAllowBool variableValues directives = true
        -> (match typeCondition with
            | none => True
            | some condition =>
                schema.typeIncludesObjectBool condition parentType = true)
        -> selectionSetArgumentsCoercible schema variableValues parentType selectionSet

  def selectionSetArgumentsCoercible (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      : List Selection -> Prop
    | [] => True
    | selection :: rest =>
        selectionArgumentsCoercible schema variableValues parentType selection
        ∧ selectionSetArgumentsCoercible schema variableValues parentType rest
end

-- Request inputs coerce without error: variable coercion reports no request error, and
-- argument coercion succeeds at every enabled field under the coerced variables.
def operationArgumentsCoercible (schema : Schema)
    (suppliedValues : VariableValues) (operation : Operation)
    : Prop :=
  ∃ coercedValues,
    coerceVariableValues operation suppliedValues = some coercedValues
    ∧ selectionSetArgumentsCoercible schema coercedValues (operation.rootType schema)
        operation.selectionSet

-----------------------------------------------------------------------------------------
-- Field output type inhabitance
-----------------------------------------------------------------------------------------

-- A non-null, non-list composite return needs a possible object type to admit an
-- error-free value. A nullable return can be null, and a list return (even a non-null
-- list of non-null objects) can be empty. Runtime-type and directive conditions are
-- not themselves required to be feasible: an impossible inline-fragment scope
-- contributes no field-execution obligation. The selected-field predicate applies
-- this condition only to composite output types. Repeated non-null wrappers are
-- invalid schema syntax; the recursive case supports proofs over raw type refs.
def nonNullNonListOutputTypeInhabited (schema : Schema) : TypeRef -> Prop
  | .nonNull (.named typeName) =>
      schema.getPossibleTypes typeName ≠ []
  | .nonNull (.nonNull inner) =>
      nonNullNonListOutputTypeInhabited schema (.nonNull inner)
  | _ => True

mutual
  def selectionCompositeFieldTypesInhabited (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      : Selection -> Prop
    | .field _ fieldName _ directives selectionSet =>
        selectionDirectivesAllowBool variableValues directives = true
        -> ∀ definition,
            schema.lookupField parentType fieldName = some definition
            -> definition.outputType.isCompositeBool schema = true
            -> nonNullNonListOutputTypeInhabited schema definition.outputType
                ∧ ∀ runtimeType,
                    schema.typeIncludesObjectBool definition.outputType.namedType
                        runtimeType
                      = true
                    -> selectionSetCompositeFieldTypesInhabited schema variableValues
                        runtimeType selectionSet
    | .inlineFragment none directives selectionSet =>
        selectionDirectivesAllowBool variableValues directives = true
        -> selectionSetCompositeFieldTypesInhabited schema variableValues parentType
            selectionSet
    | .inlineFragment (some typeCondition) directives selectionSet =>
        selectionDirectivesAllowBool variableValues directives = true
        -> schema.typeIncludesObjectBool typeCondition parentType = true
        -> selectionSetCompositeFieldTypesInhabited schema variableValues parentType
            selectionSet

  def selectionSetCompositeFieldTypesInhabited (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      (selectionSet : List Selection)
      : Prop :=
    ∀ selection,
      selection ∈ selectionSet
      -> selectionCompositeFieldTypesInhabited schema variableValues parentType selection
end

-- Every environment must have inhabited outputs on its enabled execution paths.
-- Keeping one environment throughout the traversal preserves correlated conditions.
def operationCompositeFieldTypesInhabited (schema : Schema) (operation : Operation)
    : Prop :=
  ∀ variableValues,
    selectionSetCompositeFieldTypesInhabited schema variableValues
      (operation.rootType schema) operation.selectionSet

-----------------------------------------------------------------------------------------
-- Required argument defaults in possible runtime types
-----------------------------------------------------------------------------------------

-- Operation validation checks supplied arguments at their declared field location.
-- A concrete implementation can omit a default from that location. For an omitted
-- non-null argument, execution then has no value to coerce, regardless of variables.
def omittedNonNullArgumentsHaveDefaults (definitions : List InputValueDefinition)
    (arguments : List Argument)
    : Prop :=
  ∀ definition,
    definition ∈ definitions
    -> definition.inputType.isNonNull = true
    -> Argument.lookupValue? arguments definition.name = none
    -> definition.defaultValue.isSome = true

def omittedNonNullArgumentsHaveDefaultsBool (definitions : List InputValueDefinition)
    (arguments : List Argument)
    : Bool :=
  definitions.all
    fun definition =>
      !definition.inputType.isNonNull
      || (Argument.lookupValue? arguments definition.name).isSome
      || definition.defaultValue.isSome

mutual
  def selectionCoercibleInPossibleTypes (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      : Selection -> Prop
    | .field _ fieldName arguments directives children =>
        selectionDirectivesAllowBool variableValues directives = true
        -> match schema.lookupField parentType fieldName with
            | none => True
            | some definition =>
                omittedNonNullArgumentsHaveDefaults definition.arguments arguments
                ∧ ∀ objectType,
                    objectType ∈ schema.getPossibleTypes definition.outputType.namedType
                    -> selectionSetCoercibleInPossibleTypes schema variableValues
                        objectType children
    | .inlineFragment none directives children =>
        selectionDirectivesAllowBool variableValues directives = true
        -> selectionSetCoercibleInPossibleTypes schema variableValues parentType children
    | .inlineFragment (some condition) directives children =>
        selectionDirectivesAllowBool variableValues directives = true
        -> schema.typeIncludesObjectBool condition parentType = true
        -> selectionSetCoercibleInPossibleTypes schema variableValues parentType children

  def selectionSetCoercibleInPossibleTypes (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      : List Selection -> Prop
    | [] => True
    | selection :: rest =>
        selectionCoercibleInPossibleTypes schema variableValues parentType selection
        ∧ selectionSetCoercibleInPossibleTypes schema variableValues parentType rest
end

-- Supplement to validation under a well-formed schema, sufficient for constructing
-- coercible, fully supplied environments. Only paths enabled in an environment impose
-- obligations; fragments retain the enclosing runtime object type.
-- Related spec issue: https://github.com/graphql/graphql-spec/issues/1121
def operationCoercibleInPossibleTypes (schema : Schema) (operation : Operation) : Prop :=
  ∀ variableValues,
    selectionSetCoercibleInPossibleTypes schema variableValues (operation.rootType schema)
      operation.selectionSet

-----------------------------------------------------------------------------------------
-- Semantic execution-readiness soundness
-----------------------------------------------------------------------------------------

-- A valid operation satisfying both readiness predicates admits a zero-error execution
-- under some supplied variables and resolver environment, with a root object, using
-- executeQuery's schema-aware fuel bound. This is an existential guarantee, not a claim
-- about arbitrary resolver results. Proof witness: `GraphQL.executionReadiness_sound`
-- in `Proofs/GraphQL/Theories/ExecutionReadiness/SemanticSoundness.lean`.
def ExecutionReadinessSound (schema : Schema) (operation : Operation) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> operationCompositeFieldTypesInhabited schema operation
  -> operationCoercibleInPossibleTypes schema operation
  -> ∃ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
        (variableValues : VariableValues) (rootRef : ObjectRef),
      (executeQuery schema resolvers variableValues operation
        (.object (operation.rootType schema) rootRef)).errors
      = 0

-- Each readiness premise is indispensable to the general existence guarantee. These
-- statements assert counterexamples to dropping one premise while retaining the other;
-- they do not claim that either predicate is necessary for every individual operation
-- to have some zero-error execution, since a configuration can avoid a failing branch.
-- Proof witness: `GraphQL.executionReadiness_needsInhabitedOutputs`
-- in `Proofs/GraphQL/Theories/ExecutionReadiness/Necessity.lean`.
def ExecutionReadinessNeedsInhabitedOutputs : Prop :=
  ∃ (schema : Schema) (operation : Operation),
    SchemaWellFormedness.schemaWellFormed schema
    ∧ Validation.operationDefinitionValid schema operation
    ∧ operationCoercibleInPossibleTypes schema operation
    ∧ ¬ operationCompositeFieldTypesInhabited schema operation
    ∧ ∀ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
        (variableValues : VariableValues) (rootRef : ObjectRef),
        (executeQuery schema resolvers variableValues operation
          (.object (operation.rootType schema) rootRef)).errors
        ≠ 0

-- Proof witness: `GraphQL.executionReadiness_needsCoercibleArguments`
-- in `Proofs/GraphQL/Theories/ExecutionReadiness/Necessity.lean`.
def ExecutionReadinessNeedsCoercibleArguments : Prop :=
  ∃ (schema : Schema) (operation : Operation),
    SchemaWellFormedness.schemaWellFormed schema
    ∧ Validation.operationDefinitionValid schema operation
    ∧ operationCompositeFieldTypesInhabited schema operation
    ∧ ¬ operationCoercibleInPossibleTypes schema operation
    ∧ ∀ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
        (variableValues : VariableValues) (rootRef : ObjectRef),
        (executeQuery schema resolvers variableValues operation
          (.object (operation.rootType schema) rootRef)).errors
        ≠ 0

-----------------------------------------------------------------------------------------
-- Static execution-error checker
-----------------------------------------------------------------------------------------

namespace ExecutionReadiness

-- Counts failed local obligations, once per field occurrence and feasible runtime
-- object scope. They are diagnostic counts, not the error count of a response.
-- Distinct source branches and object implementations are counted separately.
structure Result where
  argumentDefaultErrors : Nat := 0
  uninhabitedOutputErrors : Nat := 0
deriving Repr, BEq, DecidableEq

namespace Result

def errorCount (result : Result) : Nat :=
  result.argumentDefaultErrors + result.uninhabitedOutputErrors

def isSuccess (result : Result) : Bool :=
  result.errorCount == 0

def add (left right : Result) : Result :=
  {
    argumentDefaultErrors := left.argumentDefaultErrors + right.argumentDefaultErrors
    uninhabitedOutputErrors :=
      left.uninhabitedOutputErrors + right.uninhabitedOutputErrors
  }

end Result

def nonNullNonListOutputTypeInhabitedBool (schema : Schema) : TypeRef -> Bool
  | .nonNull (.named typeName) => !(schema.getPossibleTypes typeName).isEmpty
  | .nonNull (.nonNull inner) =>
      nonNullNonListOutputTypeInhabitedBool schema (.nonNull inner)
  | _ => true

-- A conjunction of signed variables suffices for modeled skip/include directives.
-- Conditions are inherited across field boundaries; sibling branches remain independent.
def withDirectives? (condition : List SelectionConditions.BooleanLiteral)
    (directives : List DirectiveApplication)
    : Option (List SelectionConditions.BooleanLiteral) := do
  let literals ← SelectionConditions.literalsForDirectives directives
  SelectionConditions.canonicalBooleanCondition (condition ++ literals)

mutual
  def checkSelection (schema : Schema)
      (runtimeType : Name) (condition : List SelectionConditions.BooleanLiteral)
      : Selection -> Result
    | .field _ fieldName arguments directives children =>
        match withDirectives? condition directives with
        | none => {}
        | some nextCondition =>
            match schema.lookupField runtimeType fieldName with
            | none => {}
            | some definition =>
                let localErrors : Result :=
                  {
                    argumentDefaultErrors :=
                      if omittedNonNullArgumentsHaveDefaultsBool definition.arguments
                          arguments then
                        0
                      else
                        1
                    uninhabitedOutputErrors :=
                      if definition.outputType.isCompositeBool schema
                          && !nonNullNonListOutputTypeInhabitedBool schema
                                definition.outputType then
                        1
                      else
                        0
                  }
                (schema.getPossibleTypes definition.outputType.namedType).foldl
                  (fun errors childType =>
                    errors.add
                      (checkSelectionSet schema childType nextCondition children))
                  localErrors
    | .inlineFragment typeCondition directives children =>
        if typeCondition.any
            (fun typeName =>
              !schema.typeIncludesObjectBool typeName runtimeType) then
          {}
        else
          match withDirectives? condition directives with
          | none => {}
          | some nextCondition =>
              checkSelectionSet schema runtimeType nextCondition children

  def checkSelectionSet (schema : Schema)
      (runtimeType : Name) (condition : List SelectionConditions.BooleanLiteral)
      : List Selection -> Result
    | [] => {}
    | selection :: rest =>
        (checkSelection schema runtimeType condition selection).add
          (checkSelectionSet schema runtimeType condition rest)
end

end ExecutionReadiness

-- Static checks corresponding to concrete argument defaults and composite-output
-- inhabitance, with infeasible type and Boolean branches pruned. Intended for validated
-- operations under well-formed schemas. No supplied values, resolvers, or Boolean-case
-- enumeration are needed. An omitted non-null argument validated at an interface must
-- have a default there; this checks that its concrete implementation also has one.
-- Supplied arguments are already validated and need no default check. Variable defaults
-- do not fix Boolean feasibility, since callers can override them. Nullable and list
-- returns do not suppress feasible descendants. Counts describe errors on feasible
-- branches, not a guarantee that every execution reaches those branches.
def checkExecutionError (schema : Schema) (operation : Operation)
    : ExecutionReadiness.Result :=
  ExecutionReadiness.checkSelectionSet schema
    (operation.rootType schema) [] operation.selectionSet

-----------------------------------------------------------------------------------------
-- Checker correctness
-----------------------------------------------------------------------------------------

-- Zero diagnostic counts certify both readiness predicates on feasible paths.
def CheckExecutionErrorSound (schema : Schema) (operation : Operation) : Prop :=
  (checkExecutionError schema operation).errorCount = 0
  -> operationCompositeFieldTypesInhabited schema operation
      ∧ operationCoercibleInPossibleTypes schema operation

-- Operations satisfying both predicates have no checker errors.
def CheckExecutionErrorComplete (schema : Schema) (operation : Operation) : Prop :=
  operationCompositeFieldTypesInhabited schema operation
    ∧ operationCoercibleInPossibleTypes schema operation
  -> (checkExecutionError schema operation).errorCount = 0

-----------------------------------------------------------------------------------------
-- Proposed schema constraints for error-free execution
-----------------------------------------------------------------------------------------

-- Proposed strengthening of schema validation, separate from September 2026
-- schemaWellFormed. An implementation preserves the presence of interface argument
-- defaults; their values may differ. This applies to nullable and non-null arguments.
-- Related proposal: https://github.com/graphql/graphql-spec/issues/1121 (option 3).
def argumentDefaultsPreserved (implementation expected : List InputValueDefinition)
    : Prop :=
  ∀ expectedDefinition,
    expectedDefinition ∈ expected
    -> expectedDefinition.defaultValue.isSome = true
    -> ∃ implementationDefinition,
        Schema.lookupArgumentDefinition implementation expectedDefinition.name
          = some implementationDefinition
        ∧ implementationDefinition.defaultValue.isSome = true

def fieldsPreserveInterfaceArgumentDefaults (schema : Schema)
    (implementationFields : List FieldDefinition) (interfaceName : Name)
    : Prop :=
  ∀ interfaceType,
    schema.lookupInterface interfaceName = some interfaceType
    -> ∀ interfaceField,
        interfaceField ∈ interfaceType.fields
        -> ∃ implementationField,
            Schema.lookupFieldDefinition implementationFields interfaceField.name
              = some implementationField
            ∧ argumentDefaultsPreserved implementationField.arguments
                interfaceField.arguments

-- Both object and interface implementations must preserve interface argument defaults.
-- Under schema and operation validity, this implies operationCoercibleInPossibleTypes.
def schemaInterfaceArgumentDefaultsPreserved (schema : Schema) : Prop :=
  ∀ definition,
    definition ∈ schema.types
    -> match definition with
        | .object objectType =>
            ∀ interfaceName,
              interfaceName ∈ objectType.interfaces
              -> fieldsPreserveInterfaceArgumentDefaults schema objectType.fields
                  interfaceName
        | .interface interfaceType =>
            ∀ interfaceName,
              interfaceName ∈ interfaceType.interfaces
              -> fieldsPreserveInterfaceArgumentDefaults schema interfaceType.fields
                  interfaceName
        | _ => True

-- Proposed schema-wide restriction on output field types. Uninhabited interfaces may
-- still be declared and used as nullable or list outputs: Empty, [Empty!], and [Empty!]!
-- are allowed, but singular Empty! is rejected. Non-null scalar and enum outputs are
-- unaffected. This implies operationCompositeFieldTypesInhabited for every operation.
def schemaCompositeFieldTypesInhabited (schema : Schema) : Prop :=
  ∀ definition,
    definition ∈ schema.types
    -> ∀ fields,
        definition.fields? = some fields
        -> ∀ field,
            field ∈ fields
            -> field.outputType.isCompositeBool schema = true
            -> nonNullNonListOutputTypeInhabited schema field.outputType

-- Proposed schema-level soundness statement: every valid operation admits some
-- zero-error executeQuery configuration, without separate operation-readiness premises.
-- Resolver and variable witnesses may depend on the operation. The schema constraints
-- remain proposed extensions of September 2026 schema validation.
-- Proof witness: `GraphQL.schemaExecution_sound`
-- in `Proofs/GraphQL/Theories/ExecutionReadiness/SchemaConstraints.lean`.
def SchemaExecutionSound (schema : Schema) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> schemaInterfaceArgumentDefaultsPreserved schema
  -> schemaCompositeFieldTypesInhabited schema
  -> ∀ operation,
      Validation.operationDefinitionValid schema operation
      -> ∃ (ObjectRef : Type) (resolvers : Resolvers ObjectRef)
            (variableValues : VariableValues) (rootRef : ObjectRef),
          (executeQuery schema resolvers variableValues operation
            (.object (operation.rootType schema) rootRef)).errors
          = 0

-----------------------------------------------------------------------------------------
-- Null variables at non-null locations
-----------------------------------------------------------------------------------------

-- Spec 6.4.1 coerces a variable's value at the input location where the variable
-- appears. `InputValueVariableUse schema value locationType name useType` says that
-- coercing `value` at `locationType` reads variable `name` at `useType`.
inductive InputValueVariableUse (schema : Schema)
    : InputValue -> TypeRef -> Name -> TypeRef -> Prop where
  | «variable» (name : Name) (locationType : TypeRef)
    : InputValueVariableUse schema (.variable name) locationType name locationType
  | nonNull (value : InputValue) (inner : TypeRef) (name : Name) (useType : TypeRef)
    (hnotVariable : ∀ variableName, value ≠ .variable variableName)
    (hinner : InputValueVariableUse schema value inner name useType)
    : InputValueVariableUse schema value (.nonNull inner) name useType
  | listItem (items : List InputValue) (inner : TypeRef) (item : InputValue)
    (name : Name) (useType : TypeRef)
    (hmem : item ∈ items)
    (hitem : InputValueVariableUse schema item inner name useType)
    : InputValueVariableUse schema (.list items) (.list inner) name useType
  | singletonItem (value : InputValue) (inner : TypeRef) (name : Name) (useType : TypeRef)
    (hnotList : ∀ items, value ≠ .list items)
    (hnotVariable : ∀ variableName, value ≠ .variable variableName)
    (hinner : InputValueVariableUse schema value inner name useType)
    : InputValueVariableUse schema value (.list inner) name useType
  | objectField (fields : List (Name × InputValue)) (typeName : Name)
    (inputObject : InputObjectType) (definition : InputValueDefinition)
    (fieldValue : InputValue) (name : Name) (useType : TypeRef)
    (hlookup : schema.lookupInputObject typeName = some inputObject)
    (hdefinition : definition ∈ inputObject.inputFields)
    (hfield : lookupInputObjectFieldValue? fields definition.name = some fieldValue)
    (hvalue : InputValueVariableUse schema fieldValue definition.inputType name useType)
    : InputValueVariableUse schema (.object fields) (.named typeName) name useType

-- No variable bound to `null` is read at a non-null location of `value`. Spec 5.8.5
-- admits a nullable variable at a non-null location backed by a default, but spec 6.4.1
-- still rejects a `null` value there.
def inputValueNullVariablesAtNullable (schema : Schema) (variableValues : VariableValues)
    (value : InputValue) (locationType : TypeRef)
    : Prop :=
  ∀ name useType,
    InputValueVariableUse schema value locationType name useType
    -> lookupVariableValue? variableValues name = some .null
    -> useType.isNonNull = false

-- Each supplied argument meets the null-variable condition at its declared input type.
def argumentsNullVariablesAtNullable (schema : Schema) (variableValues : VariableValues)
    (definitions : List InputValueDefinition) (arguments : List Argument)
    : Prop :=
  ∀ definition value,
    definition ∈ definitions
    -> Argument.lookupValue? arguments definition.name = some value
    -> inputValueNullVariablesAtNullable schema variableValues value definition.inputType

-- Every enabled field meets the null-variable condition at its runtime object type,
-- following the traversal of `selectionSetArgumentsCoercible`.
mutual
  def selectionNullVariablesAtNullable (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      : Selection -> Prop
    | .field _responseName fieldName arguments directives selectionSet =>
        selectionDirectivesAllowBool variableValues directives = true
        -> ∀ definition,
            schema.lookupField parentType fieldName = some definition
            -> argumentsNullVariablesAtNullable schema variableValues definition.arguments
                  arguments
                ∧ ∀ runtimeType,
                    schema.typeIncludesObjectBool definition.outputType.namedType
                        runtimeType
                      = true
                    -> selectionSetNullVariablesAtNullable schema variableValues
                        runtimeType selectionSet
    | .inlineFragment typeCondition directives selectionSet =>
        selectionDirectivesAllowBool variableValues directives = true
        -> (match typeCondition with
            | none => True
            | some condition =>
                schema.typeIncludesObjectBool condition parentType = true)
        -> selectionSetNullVariablesAtNullable schema variableValues parentType
            selectionSet

  def selectionSetNullVariablesAtNullable (schema : Schema)
      (variableValues : VariableValues) (parentType : Name)
      : List Selection -> Prop
    | [] => True
    | selection :: rest =>
        selectionNullVariablesAtNullable schema variableValues parentType selection
        ∧ selectionSetNullVariablesAtNullable schema variableValues parentType rest
end

-----------------------------------------------------------------------------------------
-- Coerced variable values
-----------------------------------------------------------------------------------------

-- With a valid operation and valid variable values, a variable bound to `null` read at a
-- non-null input location of an enabled field always fails argument coercion. Spec 5.8.5
-- admits a nullable variable there when the variable or the location has a default, and
-- spec 6.4.1 still rejects `null`; the `null` may be supplied by the request or be the
-- variable's own default.
-- Necessity: successful argument coercion reads no such `null`.
-- Sufficiency: when implementations keep interface argument defaults, no other failure
-- remains. Without that proposed rule, an argument default on an interface can admit an
-- omitted argument or an unbound nullable variable that the implementation's argument,
-- lacking the default, rejects with no `null` involved.
-- Proof witness: `GraphQL.ExecutionReadiness.coercedVariableArgumentsCoercible_holds`
-- in `Proofs/GraphQL/Theories/ExecutionReadiness/VariableValues.lean`.
def CoercedVariableArgumentsCoercible (schema : Schema) (operation : Operation) : Prop :=
  SchemaWellFormedness.schemaWellFormed schema
  -> Validation.operationDefinitionValid schema operation
  -> ∀ variableValues coercedValues,
      variableValuesValid schema operation variableValues
      -> coerceVariableValues operation variableValues = some coercedValues
      -> (selectionSetArgumentsCoercible schema coercedValues (operation.rootType schema)
              operation.selectionSet
            -> selectionSetNullVariablesAtNullable schema coercedValues
                (operation.rootType schema) operation.selectionSet)
          ∧ (schemaInterfaceArgumentDefaultsPreserved schema
              -> selectionSetNullVariablesAtNullable schema coercedValues
                  (operation.rootType schema) operation.selectionSet
              -> selectionSetArgumentsCoercible schema coercedValues
                  (operation.rootType schema) operation.selectionSet)

-- With a valid operation and valid variable values, every `@skip`/`@include` variable
-- resolves to a Boolean exactly when its coerced value is not `null`. Validation types
-- each such variable as `Boolean!`, or as `Boolean` with a non-null default (spec 5.8.5),
-- so it is never unbound after coercion; the request may still supply `null` for the
-- nullable form. Spec 6.3.2 does not coerce the `if` argument, so that condition is not
-- true and the model treats it as `false`.
-- Proof witness: `GraphQL.ExecutionReadiness.coercedVariableConditionsResolve_holds`
-- in `Proofs/GraphQL/Theories/ExecutionReadiness/ConditionVariables.lean`.
def CoercedVariableConditionsResolve (schema : Schema) (operation : Operation) : Prop :=
  Validation.operationDefinitionValid schema operation
  -> ∀ variableValues coercedValues,
      variableValuesValid schema operation variableValues
      -> coerceVariableValues operation variableValues = some coercedValues
      -> (operationBoolVarsComplete operation coercedValues
          ↔ ∀ name,
              name ∈ operationBoolVars operation
              -> lookupVariableValue? coercedValues name ≠ some .null)

end GraphQL
