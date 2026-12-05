import Mathlib

/-!
# Minimal growth condition for a rearrangement

Source: https://mathoverflow.net/questions/385731
Credit: @artnoage

The source asks: let `σ : ℕ → ℕ` be a bijection such that for some sequence `n_k`,
`|σ(n_k) - n_k| → ∞`. Is there a convergent series `∑ a_n` of reals such that the rearranged
series `∑ a_{σ(n)}` converges to a different sum? The remark in the source says that this
unbounded displacement is necessary and the question is whether it is also sufficient, so it is
read as a statement about all such bijections `σ` at once.

Modelling choices: series are indexed from `0`; convergence means convergence of the partial
sums `∑_{i<N}` in `ℝ`; the limits are named `L` (original series) and `L'` (rearranged series)
and required to differ. The hypothesis on `σ` is that there is a sequence `n` with
`|σ (n k) - n k| → ∞`, with the difference taken in `ℤ`. The positive claim is asserted;
the proof file proves its negation.
-/

namespace OMA.S_mo_385731

theorem main : ∀ σ : ℕ ≃ ℕ, ∀ n : ℕ → ℕ,
    Filter.Tendsto (fun k => |((σ (n k) : ℤ) - (n k : ℤ))|) Filter.atTop Filter.atTop →
    ∃ (a : ℕ → ℝ) (L L' : ℝ),
      Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, a i) Filter.atTop (nhds L) ∧
      Filter.Tendsto (fun N => ∑ i ∈ Finset.range N, a (σ i)) Filter.atTop (nhds L') ∧
      L ≠ L' := by
  sorry

end OMA.S_mo_385731
