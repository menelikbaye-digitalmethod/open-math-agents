import Mathlib

/-!
# A weighted Cesàro limit: `∑ aₖbₖ / ∑ aₖb → 1`

Source: https://arxiv.org/abs/2203.05234, Lemma `lem: a_k b_k` in the section on strong consistency (Pavel Kříž and
Jana Šnupárková, "Pathwise least-squares estimator for linear SPDEs with additive fractional
noise"): let `aₖ, bₖ ≥ 0` for `k = 1, 2, …`, `lim_{k→∞} bₖ = b ∈ (0, ∞)` and `∑_{k=1}^∞ aₖ = ∞`;
then `lim_{N→∞} (∑_{k=1}^N aₖbₖ) / (∑_{k=1}^N aₖ b) = 1`. The paper proves it as a consequence of
the Stolz–Cesàro theorem.

Conventions: the sequences are functions `ℕ → ℝ` whose values at `k ≥ 1` are used; the limit
`b` is written `L`; `∑_{k=1}^∞ aₖ = ∞` (for non-negative terms) is stated as the partial sums
`∑_{k=1}^N aₖ` tending to `+∞`. The quotient is Lean's real division (for the finitely many `N`
with a zero denominator it is `0`, which does not affect the limit).

Not stated: the paper's results on the least-squares estimator (existence, strong consistency)
and the conjecture in its abstract.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2203_05234

open Filter Topology

/-- If `aₖ, bₖ ≥ 0`, `bₖ → L > 0` and `∑ aₖ = ∞`, then `(∑_{k=1}^N aₖbₖ)/(∑_{k=1}^N aₖL) → 1`. -/
theorem main : ∀ (a b : ℕ → ℝ) (L : ℝ), (∀ k, 1 ≤ k → 0 ≤ a k) → (∀ k, 1 ≤ k → 0 ≤ b k) →
    Tendsto b atTop (𝓝 L) → 0 < L →
    Tendsto (fun N => ∑ k ∈ Finset.Icc 1 N, a k) atTop atTop →
    Tendsto (fun N => (∑ k ∈ Finset.Icc 1 N, a k * b k) / (∑ k ∈ Finset.Icc 1 N, a k * L))
      atTop (𝓝 1) := by
  sorry

end OMA.S_arxiv_2203_05234
