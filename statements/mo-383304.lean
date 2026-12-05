import Mathlib

/-! Source: https://mathoverflow.net/questions/383304 -/

namespace OMA.S_mo_383304

open Filter
open scoped Topology

/-- Sequences in the countable product that tend to its identity. -/
def nullSequences (G : Type) [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : AddSubgroup (ℕ → ℕ → G) where
  carrier := {a | Tendsto a atTop (𝓝 0)}
  zero_mem' := tendsto_const_nhds
  add_mem' {a b} ha hb := by
    change Tendsto (fun n => a n + b n) atTop (𝓝 0)
    simpa only [add_zero] using (show Tendsto a atTop (𝓝 0) from ha).add
      (show Tendsto b atTop (𝓝 0) from hb)
  neg_mem' {a} ha := by
    change Tendsto (fun n => -a n) atTop (𝓝 0)
    simpa only [neg_zero] using (show Tendsto a atTop (𝓝 0) from ha).neg

/-- The isomorphism gives a countable product of countable direct sums of copies of G. -/
theorem main : ∀ (G : Type) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G],
    Nonempty (nullSequences G ≃+ (ℕ → ℕ →₀ G)) := by sorry

end OMA.S_mo_383304
