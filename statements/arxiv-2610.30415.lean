import Mathlib

/-!
# Thresholds for sums of fractional p-Laplacians

Leandro M. Del Pezzo, Bryan Pichucho and Alexander Quaas,
*The Serrin exponent for Lane-Emden inequalities driven by sums of fractional p-Laplacians*,
Lemma 4.1 (Thresholds).
https://arxiv.org/abs/2610.30415

The exponent comparison at the largest fundamental-solution decay exponent gives the
minimum of the barrier thresholds. Its minimizers are precisely the indices with
maximal decay exponent. A least-element predicate records the minimum and its attainment.
-/

namespace OMA.S_arxiv_2610_30415

theorem main : ∀ (N n : ℕ) (_hN : 2 ≤ N) [NeZero n] (p s : Fin n → ℝ)
    (hp : ∀ i, 1 < p i) (_hs : ∀ i, 0 < s i ∧ s i ≤ 1)
    (hsp : ∀ i, s i * p i < N),
    let κ : Fin n → ℝ := fun i => (N - s i * p i) / (p i - 1)
    let κmax := Finset.univ.sup' Finset.univ_nonempty κ
    let Q : Fin n → ℝ := fun i => p i - 1 + s i * p i / κmax
    (∀ i, κmax * Q i - N = (p i - 1) * (κmax - κ i) ∧
      0 ≤ κmax * Q i - N ∧ (κmax * Q i - N = 0 ↔ κ i = κmax)) ∧
    IsLeast (Set.range Q) ((N : ℝ) / κmax) ∧
    ∀ i, Q i = (N : ℝ) / κmax ↔ κ i = κmax := by
  sorry

end OMA.S_arxiv_2610_30415
