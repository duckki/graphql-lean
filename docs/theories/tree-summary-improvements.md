# Deferred Tree-Summary Improvements

This page records known ways to improve the tree-summary analyses, mainly the StaticCost
estimate, that are deferred. None is implemented. Each section states the current
behavior, the proposed change, and the proof work it would need. The current design is
described in [tree summaries](tree-summary.md) and [static cost](static-cost.md).

The first two items make the analysis faster without changing any result. The next two
make bounds tighter. The last section lists related open work outside the analysis
itself.

Tabulated summaries are the natural first step: they are the only item that addresses
work growing exponentially with depth, and they leave every public theorem statement
unchanged.

## Same results, less work

### Tabulated summaries

A StaticCost summary is a function from an inherited sizing context and a parent runtime
type to a bound (`StaticCost.Summary`). The ExactCases evaluator never stores a
summary's values: evaluating a summary at one runtime type evaluates each field group's
child summary again at every possible type of the field's return type.

When a child selection set is shared by several parent runtime types, as when a field is
selected on an interface, it is re-evaluated for each of them. With `d` nested abstract
fields of `k` possible types each, every runtime type of the deepest child is evaluated
`k^(d-1)` times, once per combination of runtime types above it, although evaluations
with the same sizing context give the same bound. Selections split by type fragments do
not share a child and are not affected.

The change is to evaluate each summary once per runtime type and inherited sizing
context, and reuse the result. A child's sizing context comes from the parent field's
`@listSize` annotation, so it can differ by parent type and must be part of the key; in
the common case every parent type passes the same one. The work then becomes
proportional to the operation's size times the number of runtime types at each level.

The proof obligation is that the tabulated evaluator equals the current one pointwise.
Soundness, optimality, and monotonicity under inclusion would then carry over by
rewriting, without restating. MaxResponseSize's summary is a plain number, so it does
not need this change.

### Shared entries for equal-cost types

Tabulation still stores one entry per runtime type. Within a type region,
implementations often share every relevant weight and list size: the object weights,
and the costs and list sizes at each selected field coordinate. Such types always
receive the same bound, so one entry per class of equal-cost types would do, and a
region whose implementations share costs would need a single entry.

The classes depend on which fields a selection set selects and on its children's
classes, so they would be computed per summary node. The proof obligation is that every
member of a class gets its representative's bound. This builds on tabulation and is
only worth doing after it.

## Tighter bounds

### Paired type and field costs

A bound keeps type cost and field cost as separate maxima. For an abstract return type,
`StaticCost.Internal.returnedValueBound` takes the maximum type cost and the maximum
field cost over the possible types independently, and `join` does the same
componentwise. The reported pair can therefore combine one runtime type's type cost
with another's field cost. If implementation `A` contributes type cost 10 and field cost
0 and implementation `B` contributes 0 and 10, the bound is `(10, 10)`, while every
response totals at most 10.

For the componentwise order this is already the least bound:
`ExactCases.AnalysisWithVariablesOptimal` proves exactly that. The gap only matters to a
consumer that combines the two components, for example by checking their sum against a
single limit.

Closing it in general means replacing a bound with a set of mutually incomparable pairs.
Combining two sibling sets adds every pair of one to every pair of the other and prunes
dominated results, so the sets can grow with the number of runtime types. The bound type, its order, the soundness
relation, and the optimality statement would all change. A cheaper variant, if
consumers only use one fixed combination such as the sum, is to track the maximum of
that combination as a third component; type weights are signed and clamped at zero, so
that variant needs care. Neither has been analyzed in detail.

### Request-resolved conditions in Syntactic

Both backends remove selections whose `@skip` or `@include` condition the request makes
false. They differ on a condition whose variable has no supplied value or default, or is
null: ExactCases treats it as false, as execution does, while Syntactic treats it as
unknown and joins both branches. Syntactic's estimate can then be higher than
ExactCases's for the same request.

Syntactic's Boolean circuit already keeps only the matching alternative when a value is
supplied, so treating such a condition as false may be a small change to the values it
receives. Its soundness proof would need the execution fact that the condition behaves
like false. Whether this fits the factored traversal has not been checked.

A second Syntactic gap is structural: pieces of one response name selected in separate
syntax nodes remain separate contributions, which the [syntactic
backend](tree-summary.md#fast-syntactic-backend) trades for speed. Together, the two
gaps are why monotonicity under inclusion is stated for ExactCases only. Monotonicity
for Syntactic would need both closed.

## Related open work

- **Query inclusion with independent type pairs.** The query-inclusion search still
  doubles its work per independent pair of type levels; see [growing
  families](query-inclusion.md#growing-families).
- **Monotonicity with different requests.** `ExactCases.EstimateMonotoneUnderInclusion`
  estimates both queries for the same request. A wider statement would give each query
  its own request and require the two to agree on the variables both queries use. The
  per-level comparison in `Proofs.GraphQL.Theories.TreeSummary.StaticCost.Monotonicity`
  already takes separate variable values for the two sides; only the root step derives
  their agreement from the shared request.
- **Comparison with IBM's rule.** [Static cost](static-cost.md#per-runtime-type-bounds)
  argues that the per-runtime-type estimate is never above IBM's separately maximized
  rule. Proving it would mean defining that rule as a second algebra and comparing the
  two estimates.
