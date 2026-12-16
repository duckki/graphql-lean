import GraphQL.IncrementalDelivery.Observation

/-! Correctness of incremental delivery relative to basic execution.
Shared finite observations and query-local conformance come from `Observation`.
Read in order: directive erasure, wire positions and ID lifecycle, response reconstruction,
then queue-quantified query statements. Wire definitions
do not depend on work admission or assume successful merging. Proof witnesses live
under Proofs/GraphQL/IncrementalDelivery/Correctness/.
-/

namespace GraphQL.IncrementalDelivery

-----------------------------------------------------------------------------------------
-- Incremental directive-freeness
-----------------------------------------------------------------------------------------

/-- Recognize defer/stream regardless of their activation conditions. -/
def DirectiveApplication.isIncremental : DirectiveApplication → Bool
  | .defer .. | .stream .. => true
  | .skip .. | .include .. => false

mutual
  /-- Inspect a selection's directives and all nested selections. -/
  def Selection.hasIncrementalDirectives : Selection → Bool
    | .field _ _ _ directives children | .inlineFragment _ directives children =>
        directives.any DirectiveApplication.isIncremental
        || SelectionSet.hasIncrementalDirectives children

  /-- A selection set is incremental when any selection contains defer/stream. -/
  def SelectionSet.hasIncrementalDirectives : List Selection → Bool
    | [] => false
    | selection :: rest =>
        selection.hasIncrementalDirectives || SelectionSet.hasIncrementalDirectives rest
end

/-- This is syntactic absence, including nested and inactive selections. @skip and
@include are allowed; even a disabled @defer or @stream violates this predicate.
-/
def Operation.incrementalDirectiveFree (operation : Operation) : Prop :=
  SelectionSet.hasIncrementalDirectives operation.selectionSet = false

instance (operation : Operation) : Decidable operation.incrementalDirectiveFree :=
  inferInstanceAs
    (Decidable (SelectionSet.hasIncrementalDirectives operation.selectionSet = false))

-----------------------------------------------------------------------------------------
-- Narrow version of operation validity for `@stream`'s `initialCount` argument
-----------------------------------------------------------------------------------------

/-- Exclude the modeled @stream argument-error branch. Only an explicitly false condition
disables the count check; otherwise the resolved count must be a nonnegative integer.
Other directives have no incremental argument-error branch in this model.
-/
def DirectiveApplication.hasValidIncrementalArguments
    (variables : Execution.VariableValues)
    : DirectiveApplication → Bool
  | .stream condition _ count =>
      Execution.inputValueBoolean? variables condition == some false
      || (Execution.streamInitialCount? variables count).isSome
  | _ => true

mutual
  /-- Check every directive and nested selection, including skipped/unreachable syntax.
  This conservative check does not validate directive placement, conditions, or labels.
  -/
  def Selection.hasValidIncrementalArguments (variables : Execution.VariableValues)
      : Selection → Bool
    | .field _ _ _ directives children | .inlineFragment _ directives children =>
        directives.all (DirectiveApplication.hasValidIncrementalArguments variables)
        && SelectionSet.hasValidIncrementalArguments variables children

  /-- Check all selections using the same prepared variable bindings. -/
  def SelectionSet.hasValidIncrementalArguments (variables : Execution.VariableValues)
      : List Selection → Bool
    | [] => true
    | selection :: rest =>
        selection.hasValidIncrementalArguments variables
        && SelectionSet.hasValidIncrementalArguments variables rest
end

/-- A narrow correctness input premise, not full incremental validation: enabled stream
counts cannot produce an argument error. Check under the coerced variables; missing count
variables use the modeled directive default, while explicit null is invalid. A variable
request error leaves nothing to check.
-/
def Operation.incrementalArgumentsValid (operation : Operation)
    (variables : Execution.VariableValues)
    : Prop :=
  ∀ coercedVariables,
    Execution.coerceVariableValues operation variables = some coercedVariables
    → SelectionSet.hasValidIncrementalArguments coercedVariables operation.selectionSet
      = true

instance (operation : Operation) (variables : Execution.VariableValues)
    : Decidable (operation.incrementalArgumentsValid variables) :=
  match coerces : Execution.coerceVariableValues operation variables with
  | none =>
      isTrue fun _ other => nomatch coerces.symm.trans other
  | some coercedVariables =>
      if valid
          : SelectionSet.hasValidIncrementalArguments coercedVariables
              operation.selectionSet
            = true then
        isTrue fun _ other => Option.some.inj (coerces.symm.trans other) ▸ valid
      else
        isFalse fun holds => valid (holds coercedVariables coerces)

-----------------------------------------------------------------------------------------
-- Removing incremental directives
-----------------------------------------------------------------------------------------

/-- Preserve the basic directives, including their original condition expressions. -/
def DirectiveApplication.eraseIncremental?
    : DirectiveApplication → Option GraphQL.DirectiveApplication
  | .skip condition => some (.skip condition)
  | .include condition => some (.include condition)
  | .defer .. | .stream .. => none

mutual
  /-- Erase defer/stream while preserving the selection and its basic directives. -/
  def Selection.eraseIncrementalDirectives : Selection → GraphQL.Selection
    | .field responseName fieldName arguments directives children =>
        .field responseName fieldName arguments
          (directives.filterMap DirectiveApplication.eraseIncremental?)
          (SelectionSet.eraseIncrementalDirectives children)
    | .inlineFragment condition directives children =>
        .inlineFragment condition
          (directives.filterMap DirectiveApplication.eraseIncremental?)
          (SelectionSet.eraseIncrementalDirectives children)

  /-- Erase incremental directives recursively, preserving selection order. -/
  def SelectionSet.eraseIncrementalDirectives : List Selection → List GraphQL.Selection
    | [] => []
    | selection :: rest =>
        selection.eraseIncrementalDirectives
        :: SelectionSet.eraseIncrementalDirectives rest
end

/-- Explicit translation to the basic syntax. Preserve aliases, field/selection order,
arguments, type conditions, and variable definitions/defaults, even if erasure makes a
variable unused. Execution does not perform the unused-variable validation check.
-/
def Operation.eraseIncrementalDirectives (operation : Operation) : GraphQL.Operation :=
  {
    name := operation.name
    operationType := operation.operationType
    variableDefinitions := operation.variableDefinitions
    selectionSet := SelectionSet.eraseIncrementalDirectives operation.selectionSet
  }

namespace Execution

/-- Recognize an existing null position in a response, following aliases and list indices.
Missing paths and paths descending through null return false. This distinguishes an
error-bubbled ancestor from an unrelated missing field when comparing failure scopes.
Defined on the underlying response value so receiver notation also works for the shared
incremental response-value abbreviation.
-/
def _root_.GraphQL.Execution.ResponseValue.isNullAt : ResponseValue → ResponsePath → Bool
  | .null, [] => true
  | .object data, .field name :: rest =>
      match data.find? (fun field => field.1 == name) with
      | some field => field.2.isNullAt rest
      | none => false
  | .list data, .index index :: rest =>
      match data[index]? with
      | some item => item.isNullAt rest
      | none => false
  | _, _ => false

-----------------------------------------------------------------------------------------
-- Response positions
-----------------------------------------------------------------------------------------

namespace ResponsePositions

mutual
  /-- Absolute paths use response aliases and zero-based indices. Container roots are
  optional; without them only scalar/null leaves are included.
  -/
  def value (containers : Bool) (path : ResponsePath) : ResponseValue → List ResponsePath
    | .null | .scalar _ => [path]
    | .object data => (if containers then [path] else []) ++ fields containers path data
    | .list data => (if containers then [path] else []) ++ items containers path 0 data

  /-- Field contributions omit the enclosing object, which is already present. -/
  def fields (containers : Bool) (path : ResponsePath)
      : List (Name × ResponseValue) → List ResponsePath
    | [] => []
    | (name, data) :: rest =>
        value containers (path ++ [.field name]) data ++ fields containers path rest

  /-- List contributions begin at the supplied append index and omit the parent list. -/
  def items (containers : Bool) (path : ResponsePath) (index : Nat)
      : List ResponseValue → List ResponsePath
    | [] => []
    | data :: rest =>
        value containers (path ++ [.index index]) data
        ++ items containers path (index + 1) rest
end

-----------------------------------------------------------------------------------------
-- Stream position cursors
-----------------------------------------------------------------------------------------

/-- The next append index of every list introduced by the observed payloads. New entries
precede old ones, so later payloads replace a previous cursor at the same path. This
tracks wire positions without assuming successful merging. Cursors are historical
observations, not validation of current attachment shapes.
-/
abbrev Cursors := List (ResponsePath × Nat)

/-- Read the newest cursor for a list path. -/
def cursorAt (cursors : Cursors) (path : ResponsePath) : Option Nat :=
  (cursors.find? (fun entry => entry.1 == path)).map Prod.snd

mutual
  /-- Each list introduces its current length and the cursors nested inside it. -/
  def listCursors (path : ResponsePath) : ResponseValue → Cursors
    | .null | .scalar _ => []
    | .object data => fieldCursors path data
    | .list data => (path, data.length) :: itemCursors path 0 data

  /-- Collect cursors introduced by object fields at their absolute paths. -/
  def fieldCursors (path : ResponsePath) : List (Name × ResponseValue) → Cursors
    | [] => []
    | (name, data) :: rest =>
        listCursors (path ++ [.field name]) data ++ fieldCursors path rest

  /-- Collect nested cursors from list items beginning at the supplied append index. -/
  def itemCursors (path : ResponsePath) (index : Nat) : List ResponseValue → Cursors
    | [] => []
    | data :: rest =>
        listCursors (path ++ [.index index]) data ++ itemCursors path (index + 1) rest
end

end ResponsePositions

-----------------------------------------------------------------------------------------
-- Wire delivery slices
-----------------------------------------------------------------------------------------

/-- The one notified owner ID of a payload, not all defer IDs sharing its selection. -/
def IncrementalResult.id : IncrementalResult → String
  | .object id _ _ _ | .list id _ _ => id

/-- Count the errors carried by this payload. -/
def IncrementalResult.errors : IncrementalResult → Nat
  | .object _ _ errors _ | .list _ _ errors => errors

namespace DeliveryTrace

open ResponsePositions

/-- Decode one payload using an already available owner notice. Stream indices start at
the current observed list length, not zero or initialCount, and advance per received item.
Missing owners or stream cursors return none; lifecycle and attachment are not checked.
-/
def decodePatch (containers : Bool) (notices : List IncrementalPendingNotice)
    (cursors : Cursors) (patch : IncrementalResult)
    : Option (List ResponsePath × Cursors) := do
  let notice ← notices.find? (fun notice => notice.id == patch.id)
  match patch with
  | .object _ data _ subPath =>
      return (
        fields containers (notice.path ++ subPath) data,
        fieldCursors (notice.path ++ subPath) data ++ cursors
      )
  | .list _ data _ =>
      let index ← cursorAt cursors notice.path
      return (
        items containers notice.path index data,
        (notice.path, index + data.length) :: itemCursors notice.path index data
        ++ cursors
      )

/-- Decode supplied patches in order, retaining one slice per payload and threading
cursors.
-/
def decodePatches (containers : Bool) (notices : List IncrementalPendingNotice)
    (cursors : Cursors)
    : List IncrementalResult → Option (List (List ResponsePath) × Cursors)
  | [] => some ([], cursors)
  | patch :: rest => do
      let (head, middle) ← decodePatch containers notices cursors patch
      let (tail, final) ← decodePatches containers notices middle rest
      return (head :: tail, final)

/-- Decode supplied updates using only earlier or same-update notices. Future updates
cannot resolve an earlier payload's missing owner or cursor.
-/
def decodeUpdates (containers : Bool) (notices : List IncrementalPendingNotice)
    (cursors : Cursors)
    : List IncrementalStreamUpdateResult → Option (List (List ResponsePath) × Cursors)
  | [] => some ([], cursors)
  | update :: rest => do
      let available := notices ++ update.pending
      let (head, middle) ← decodePatches containers available cursors update.incremental
      let (tail, final) ← decodeUpdates containers available middle rest
      return (head ++ tail, final)

end DeliveryTrace

/-- Decode initial data and observed payloads into delivery slices. This deterministic
replay neither selects future events nor validates lifecycle or successful merging.
-/
def ExecutionObservation.decodeSlices (containers : Bool)
    : ExecutionObservation → Option (List (List ResponsePath))
  | .single response => some [ResponsePositions.value containers [] response.data]
  | .incremental initial subsequent => do
      let (tail, _) ←
        DeliveryTrace.decodeUpdates containers initial.pending
          (ResponsePositions.listCursors [] initial.data) subsequent
      return ResponsePositions.value containers [] initial.data :: tail

/-- Delivery slices are exactly the successful output of the causal wire decoder.
No work history, future notice, lifecycle predicate, or merge premise is inspected.
-/
def ExecutionObservation.DeliversSlices (result : ExecutionObservation)
    (containers : Bool) (slices : List (List ResponsePath))
    : Prop :=
  result.decodeSlices containers = some slices

-----------------------------------------------------------------------------------------
-- Wire IDs, causal references, and liveness
-----------------------------------------------------------------------------------------

namespace DeliveryTrace

/-- All announcements in response order, retaining duplicate occurrences. -/
def pendingIDs (updates : List IncrementalStreamUpdateResult) : List String :=
  updates.flatMap (fun update => update.pending.map IncrementalPendingNotice.id)

/-- All completion notices in response order, including distinct IDs sharing data. -/
def completedIDs (updates : List IncrementalStreamUpdateResult) : List String :=
  updates.flatMap (fun update => update.completed.map IncrementalCompletionNotice.id)

/-- Causal ID resolution only: an announcement must be in an earlier or the same update.
This does not assert that the ID is still open or its path can be merged.
-/
def patchesAnnounced (prior : List String) : List IncrementalStreamUpdateResult → Prop
  | [] => True
  | update :: rest =>
      let available := prior ++ update.pending.map IncrementalPendingNotice.id
      (∀ patch ∈ update.incremental, patch.id ∈ available)
      ∧ patchesAnnounced available rest

/-- A completion before an announcement cannot discharge that announcement. -/
def announcementsEventuallyComplete : List IncrementalStreamUpdateResult → Prop
  | [] => True
  | update :: rest =>
      (∀ id ∈ update.pending.map IncrementalPendingNotice.id,
        id ∈ completedIDs (update :: rest))
      ∧ announcementsEventuallyComplete rest

/-- One ID-safety checker, shared by prefix safety and complete lifecycle validity.
Same-update announcements precede patches, which precede completions.
-/
def idUsageValid (seen active : List String) : List IncrementalStreamUpdateResult → Bool
  | [] => true
  | update :: rest =>
      let fresh := update.pending.map IncrementalPendingNotice.id
      let completed := update.completed.map IncrementalCompletionNotice.id
      let available := active ++ fresh
      fresh.all (fun id => !seen.contains id)
      && decide fresh.Nodup
      && decide completed.Nodup
      && completed.all available.contains
      && update.incremental.all (fun patch => available.contains patch.id)
      && idUsageValid (seen ++ fresh)
          (available.filter (fun id => !completed.contains id)) rest

/-- hasNext concerns later responses, independently of which IDs remain open. -/
def hasNextValid : List IncrementalStreamUpdateResult → Bool
  | [] => true
  | update :: rest => update.hasNext == !rest.isEmpty && hasNextValid rest

end DeliveryTrace

namespace ExecutionObservation

/-- Uniqueness is across the entire announcement history, including completed IDs. -/
def idsUnique : ExecutionObservation → Prop
  | .single _ => True
  | .incremental initial subsequent =>
      (initial.pending.map IncrementalPendingNotice.id
        ++ DeliveryTrace.pendingIDs subsequent).Nodup

/-- Every payload references an earlier or same-update announcement. -/
def patchesAnnounced : ExecutionObservation → Prop
  | .single _ => True
  | .incremental initial subsequent =>
      DeliveryTrace.patchesAnnounced
        (initial.pending.map IncrementalPendingNotice.id) subsequent

/-- Announcements are fresh, and payloads/completions refer only to open IDs. -/
def idUsageValid : ExecutionObservation → Prop
  | .single _ => True
  | .incremental initial subsequent =>
      let ids := initial.pending.map IncrementalPendingNotice.id
      ids.Nodup ∧ DeliveryTrace.idUsageValid ids ids subsequent = true

/-- Count completion notices, not payloads: shared data may notify several distinct IDs.
-/
def idsCompleteExactlyOnce : ExecutionObservation → Prop
  | .single _ => True
  | .incremental initial subsequent =>
      ∀ id ∈
        initial.pending.map IncrementalPendingNotice.id
        ++ DeliveryTrace.pendingIDs subsequent,
        (DeliveryTrace.completedIDs subsequent).count id = 1

/-- Eventual completion is weaker than full lifecycle validity: it does not assert unique
IDs/completions, open-ID patch legality, or correct hasNext bookkeeping.
-/
def idsEventuallyComplete : ExecutionObservation → Prop
  | .single _ => True
  | .incremental initial subsequent =>
      (∀ id ∈ initial.pending.map IncrementalPendingNotice.id,
        id ∈ DeliveryTrace.completedIDs subsequent)
      ∧ DeliveryTrace.announcementsEventuallyComplete subsequent

-----------------------------------------------------------------------------------------
-- Complete lifecycle validity and execution errors
-----------------------------------------------------------------------------------------

/-- A valid complete lifecycle combines ID safety, closure of every announcement, and
the response-continuation flags. Execution errors are permitted, as is a termination-only
final response. For prefix safety without completion, use `idUsageValid`.
-/
def lifecycleValid : ExecutionObservation → Bool
  | .single _ => true
  | .incremental initial subsequent =>
      let ids := initial.pending.map IncrementalPendingNotice.id
      !ids.isEmpty
      && decide ids.Nodup
      && DeliveryTrace.idUsageValid ids ids subsequent
      && (ids ++ DeliveryTrace.pendingIDs subsequent).all
          (DeliveryTrace.completedIDs subsequent).contains
      && initial.hasNext == !subsequent.isEmpty
      && DeliveryTrace.hasNextValid subsequent

/-- Count errors from every envelope, patch, and completion notice. Failed shared groups
can report errors under multiple IDs; no error-identity deduplication exists in this
count-only model.
-/
def totalErrors : ExecutionObservation → Nat
  | .single response => response.errors
  | .incremental initial subsequent =>
      initial.errors
      + (subsequent.map
          (fun update =>
            (update.incremental.map IncrementalResult.errors).sum
            + (update.completed.map IncrementalCompletionNotice.errors).sum)).sum

/-- Successful complete delivery: the lifecycle closes and no execution error is counted.
Closing IDs alone permits discarded fields/items or cancelled work. Zero errors also
excludes reported fuel exhaustion. Merge success, response equivalence, and parent-before-
child attachment are conclusions of the correctness proofs, not premises here.
-/
def completedWithoutErrors (result : ExecutionObservation) : Prop :=
  result.lifecycleValid = true ∧ result.totalErrors = 0

end ExecutionObservation

instance (result : ExecutionObservation) : Decidable result.completedWithoutErrors :=
  inferInstanceAs (Decidable (result.lifecycleValid = true ∧ result.totalErrors = 0))

-----------------------------------------------------------------------------------------
-- Observable failure scopes and response-position coverage
-----------------------------------------------------------------------------------------

namespace DeliveryTrace

/-- Resolve error-bearing completion IDs to their earlier or same-update pending paths.
Successful or error-free completions add no failure scope. Missing announcements return
none; future notices cannot justify an earlier completion. No internal work or failure
witness is inspected.
-/
def collectFailureScopes (notices : List IncrementalPendingNotice)
    : List IncrementalStreamUpdateResult → Option (List ResponsePath)
  | [] => some []
  | update :: rest => do
      let available := notices ++ update.pending
      let scopes ←
        (update.completed.filter (fun completion => completion.errors > 0)).mapM
          fun completion => do
            let notice ← available.find? (fun notice => notice.id == completion.id)
            return notice.path
      let subsequent ← collectFailureScopes available rest
      return scopes ++ subsequent

end DeliveryTrace

/-- Errors in the ordinary response or initial incremental envelope, before any updates.
The count-only model cannot localize these errors to a smaller response region.
-/
def ExecutionObservation.initialErrors : ExecutionObservation → Nat
  | .single response => response.errors
  | .incremental initial _ => initial.errors

/-- Observable failed-delivery scopes, collected from completion IDs with positive
error counts and their pending paths. Ordinary responses have no incremental scopes.
Errors attached to data patches are not failure scopes: those patches deliver data,
including explicit nulls. Propagated cancellations may instead be covered by an earlier
failed scope. This does not enumerate the precise failing or cancelled fields.
-/
def ExecutionObservation.collectFailureScopes
    : ExecutionObservation → Option (List ResponsePath)
  | .single _ => some []
  | .incremental initial subsequent =>
      DeliveryTrace.collectFailureScopes initial.pending subsequent

/-- Every position in the reference response is delivered or covered by an observable
failed-delivery scope. Descendants of a failed scope may be missing; a null reference
ancestor may also be explained by a failure below it, reflecting ordinary null bubbling.
Other ancestors and unrelated branches are not covered by that descendant failure.
Coverage is conservative, not a claim that every position in a failed scope is missing,
and uses no internal cancellation evidence or global total-error shortcut.
-/
def ExecutionObservation.AddressesResponsePositions (result : ExecutionObservation)
    (containers : Bool) (reference : ResponseValue)
    : Prop :=
  ∃ slices scopes,
    result.DeliversSlices containers slices
    ∧ result.collectFailureScopes = some scopes
    ∧ ∀ path ∈ ResponsePositions.value containers [] reference,
        path ∈ slices.flatten
        ∨ ∃ scope ∈ scopes,
            scope.IsPrefix path ∨ reference.isNullAt path = true ∧ path.IsPrefix scope

-----------------------------------------------------------------------------------------
-- Response reconstruction
-----------------------------------------------------------------------------------------

namespace ResponseMerging

/-- Traverse response aliases and list indices. A patch cannot create a missing parent or
descend through null; such a trace cannot be reconstructed by this merger.
-/
def modifyAtPath (path : ResponsePath) (modify : ResponseValue → Option ResponseValue)
    (value : ResponseValue)
    : Option ResponseValue :=
  match path, value with
  | [], value => modify value
  | .field name :: rest, .object fields => do
      let field ← fields.find? (fun field => field.fst == name)
      let updated ← modifyAtPath rest modify field.snd
      return .object
        (fields.map
          (fun field =>
            if field.fst == name then (name, updated) else field))
  | .index index :: rest, .list items => do
      let item ← items[index]?
      let updated ← modifyAtPath rest modify item
      return .list (items.set index updated)
  | _, _ => none

/-- Object payloads supply fields at their resolved path; other fields remain present.
Nested deferred payloads target their own paths rather than replacing ancestors.
-/
def putFields (fields incoming : List (Name × ResponseValue))
    : List (Name × ResponseValue) :=
  incoming.foldl
    (fun current field =>
      if current.any (fun existing => existing.fst == field.fst) then
        current.map
          (fun existing => if existing.fst == field.fst then field else existing)
      else
        current ++ [field])
    fields

/-- Resolve the owner ID, then insert object fields or append stream items at its path. -/
def applyPatch (notices : List IncrementalPendingNotice) (value : ResponseValue)
    (patch : IncrementalResult)
    : Option ResponseValue := do
  let notice ← notices.find? (fun notice => notice.id == patch.id)
  match patch with
  | .object _ fields _ subPath =>
      modifyAtPath (notice.path ++ subPath)
        (fun value =>
          match value with
          | .object existing => some (.object (putFields existing fields))
          | _ => none) value
  | .list _ items _ =>
      modifyAtPath notice.path
        (fun value =>
          match value with
          | .list existing => some (.list (existing ++ items))
          | _ => none) value

/-- Notices resolve paths; ID safety is checked separately. Reconstruction changes only
data. All envelope/patch/completion errors are counted once by totalErrors.
-/
def applyUpdate (state : ResponseValue × List IncrementalPendingNotice)
    (update : IncrementalStreamUpdateResult)
    : Option (ResponseValue × List IncrementalPendingNotice) := do
  let notices := state.2 ++ update.pending
  let data ← update.incremental.foldlM (applyPatch notices) state.1
  return (data, notices)

end ResponseMerging

/-- Reconstruct data in delivery order using IDs as path references, not fragment
membership. Reject unfinished/malformed lifecycles and patches at invalid paths. Failed
deliveries may still merge to partial data with errors; merging does not undo already
delivered data or simulate basic execution's different null bubbling.
-/
def mergeExecutionObservation (result : ExecutionObservation) : Option Response :=
  if !result.lifecycleValid then
    none
  else
    match result with
    | .single response => some response
    | .incremental initial subsequent => do
        let (data, _) ←
          subsequent.foldlM ResponseMerging.applyUpdate (initial.data, initial.pending)
        return { data, errors := result.totalErrors }

end Execution

namespace Correctness

open GraphQL.IncrementalDelivery.Execution (
  Resolvers ResolverValue VariableValues ExecutionObservation
)

-----------------------------------------------------------------------------------------
-- Correctness statements: defer/stream-free operation
-----------------------------------------------------------------------------------------

/-- Ordinary execution is independent of the queue constructor, even before conformance.
Witness: incrementalDirectiveFreeExecutionEquivalentToBasic_holds in Correctness/Query,
via work-free execution.
-/
def incrementalDirectiveFreeExecutionEquivalentToBasic (schema : Schema)
    (operation : Operation)
    : Prop :=
  operation.incrementalDirectiveFree
  → ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
      variables fuel (source : ResolverValue ObjectRef)
      (createWorkQueue : Execution.Work → Execution.WorkQueue),
      Execution.executeQueryWithFuel createWorkQueue schema resolvers variables operation
        fuel source
      = .single
          (GraphQL.Execution.executeQueryWithFuel schema resolvers variables
            operation.eraseIncrementalDirectives fuel source)

-----------------------------------------------------------------------------------------
-- Correctness statements: all observed prefixes
-----------------------------------------------------------------------------------------

/-- Every observed prefix has unique IDs. Witness: deliveryIDsUnique_holds in
Correctness/QueryIdentity, via ref uniqueness and injective stable allocation.
-/
def deliveryIDsUnique (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryObservation createWorkQueue schema resolvers variables operation fuel source
        result
    → result.idsUnique

/-- Patches refer to announced IDs. Witness: deliveryPatchesAnnounced_holds in
Correctness/QueryIDUsage, derived from the stronger open-ID safety statement.
-/
def deliveryPatchesAnnounced (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryObservation createWorkQueue schema resolvers variables operation fuel source
        result
    → result.patchesAnnounced

/-- Prefixes obey open-ID safety. Witness: deliveryIDUsageValid_holds in
Correctness/QueryIDUsage, via work references, stable allocation, and batching.
-/
def deliveryIDUsageValid (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryObservation createWorkQueue schema resolvers variables operation fuel source
        result
    → result.idUsageValid

/-- All delivered paths are globally unique: each slice is internally unique and
distinct slices do not overlap.
Witness: deliverySlicesDisjoint_holds in Correctness/QueryDisjointness, from source
ownership, causal stream cursors, stable IDs, and batching preservation.
-/
def deliverySlicesDisjoint (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef) variables fuel
    (source : ResolverValue ObjectRef)
    createWorkQueue result (containers : Bool),
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryObservation createWorkQueue schema resolvers variables operation fuel source
        result
    → ∃ slices, result.DeliversSlices containers slices ∧ slices.flatten.Nodup

-----------------------------------------------------------------------------------------
-- Correctness statements: complete finite runs
-----------------------------------------------------------------------------------------

/-- Every modeled query has a conforming queue constructor and some complete finite outcome,
including failures and exhausted fuel. This does not require every admitted prefix or every
conforming source to complete.
Witness: queryOutcomeExists_holds in Correctness/QueryOutcomeExistence, via generated-work
progress and actual response realization. No queue or successful-run premise is used.
-/
def queryOutcomeExists (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef),
    ∃ result createWorkQueue,
      queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
        source
      ∧ queryOutcome createWorkQueue schema resolvers variables operation fuel source
          result

/-- Liveness is conditional on a complete finite work run. It does not assert that an
arbitrary asynchronous resolver or host event source eventually produces such a run.
Witness: deliveryIDsEventuallyComplete_holds in Correctness/QueryIdentity.
-/
def deliveryIDsEventuallyComplete (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryOutcome createWorkQueue schema resolvers variables operation fuel source result
    → result.idsEventuallyComplete

/-- Each announced ID completes exactly once in terminal observations. Witness:
deliveryIDsCompleteExactlyOnce_holds in Correctness/QueryIdentity, by uniqueness/liveness.
-/
def deliveryIDsCompleteExactlyOnce (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryOutcome createWorkQueue schema resolvers variables operation fuel source result
    → result.idsCompleteExactlyOnce

/-- Complete runs satisfy the whole lifecycle checker. Witness:
deliveryLifecycleValid_holds in Correctness/QueryLifecycle, via safety and final-marker
control independent of the number of open IDs.
-/
def deliveryLifecycleValid (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryOutcome createWorkQueue schema resolvers variables operation fuel source result
    → result.lifecycleValid = true

-----------------------------------------------------------------------------------------
-- Correctness statements: error-aware complete execution
-----------------------------------------------------------------------------------------

/-- With valid modeled incremental arguments and an error-free initial response, every
ordinary response position is delivered or covered by a failed completion's announced scope.
The comparison uses directive-erased execution with the same inputs and fuel; it does
not enumerate syntactically possible fields or an unknown stream tail. Null reference
ancestors may be explained by a failed scope below them. Completion scopes are coarse
because errors are counts, not error paths; a root-scoped failure remains root-scoped.
Neither later errors nor internal failure witnesses alone excuse a missing position.
Witness: `ResponsePositionsDeliveredOrFailed_holds` in `RecursiveValueCoverage`
combines pure mixed-execution coverage with terminal failure-scope reporting. This is a
conclusion of the independent queue contract, not an additional conformance premise.
-/
def ResponsePositionsDeliveredOrFailed (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    operation.incrementalArgumentsValid variables
    → queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
        source
    → queryOutcome createWorkQueue schema resolvers variables operation fuel source result
    → result.initialErrors = 0
    → ∀ containers,
        result.AddressesResponsePositions containers
          (GraphQL.Execution.executeQueryWithFuel schema resolvers variables
            operation.eraseIncrementalDirectives fuel source).data

-----------------------------------------------------------------------------------------
-- Correctness statements: successful complete execution
-----------------------------------------------------------------------------------------

/-- Successful complete outcomes merge to the ordinary directive-erased response.
Beyond queue conformance and queryOutcome, only zero errors is assumed; delivery lifecycle
validity is proved.
Witness: mergedExecutionEquivalentToBasic_holds in Correctness/QueryReconstruction,
via causal attachments, actual wire merging, and typed source equivalence. Correctness
quantifies over the independent queue contract; it is not an admission condition.
-/
def mergedExecutionEquivalentToBasic (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryOutcome createWorkQueue schema resolvers variables operation fuel source result
    → result.totalErrors = 0
    → ∃ response,
        Execution.mergeExecutionObservation result = some response
        ∧ GraphQL.Execution.Response.semanticEquivalent response
            (GraphQL.Execution.executeQueryWithFuel schema resolvers variables
              operation.eraseIncrementalDirectives fuel source)

/-- Successful complete outcomes deliver exactly the ordinary execution's positions.
Beyond queue conformance and queryOutcome, only zero errors is assumed; delivery lifecycle
validity is proved.
Witness: deliveredResponsePositionsEquivalentToBasic_holds in Correctness/QueryCoverage,
via typed source reconstruction and schedule-independent full wire coverage.
-/
def deliveredResponsePositionsEquivalentToBasic (schema : Schema) (operation : Operation)
    : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryOutcome createWorkQueue schema resolvers variables operation fuel source result
    → result.totalErrors = 0
    → ∀ containers,
        ∃ slices,
          result.DeliversSlices containers slices
          ∧ slices.flatten.Perm
              (Execution.ResponsePositions.value containers []
                (GraphQL.Execution.executeQueryWithFuel schema resolvers variables
                  operation.eraseIncrementalDirectives fuel source).data)

/-- Every ordinary scalar/null leaf occurs exactly once in successful complete delivery.
Beyond queue conformance and queryOutcome, only zero errors is assumed; delivery lifecycle
validity is proved.
Witness: basicLeavesDeliveredExactlyOnce_holds in Correctness/QueryCoverage, by position
coverage and ordinary response-path uniqueness.
-/
def basicLeavesDeliveredExactlyOnce (schema : Schema) (operation : Operation) : Prop :=
  ∀ {ObjectRef : Type} (resolvers : Resolvers ObjectRef)
    variables fuel (source : ResolverValue ObjectRef)
    createWorkQueue result,
    queryWorkQueueConforms createWorkQueue schema resolvers variables operation fuel
      source
    → queryOutcome createWorkQueue schema resolvers variables operation fuel source result
    → result.totalErrors = 0
    → ∃ slices,
        result.DeliversSlices false slices
        ∧ ∀ path ∈
            Execution.ResponsePositions.value false []
              (GraphQL.Execution.executeQueryWithFuel schema resolvers variables
                operation.eraseIncrementalDirectives fuel source).data,
            slices.flatten.count path = 1

end Correctness
end GraphQL.IncrementalDelivery
