import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3
-- Credit: @chunter18

/-!
# Chowla for three or more points, split by the parity of the number of points

The step asks that `(1/N) ∑_{n ≤ N} λ(n) ∏_{i < k} λ(n + g i) → 0` for every `k ≥ 2` and
every strictly increasing tuple of positive shifts `g`: a correlation of `k + 1` values of the
Liouville function, with ordinary (Cesàro) averages. Both halves below are open. They are
separated because the literature treats them differently:

* `H1`, an odd number `k + 1 ≥ 3` of points (`k` even). With logarithmic averages this is a
  theorem of T. Tao and J. Teräväinen, *Odd order cases of the logarithmically averaged Chowla
  conjecture*, J. Théor. Nombres Bordeaux 30 (2018) 997–1015. With Cesàro averages they prove it
  for all scales `N` outside a set of logarithmic density zero: T. Tao and J. Teräväinen,
  *The structure of correlations of multiplicative functions at almost all scales, with
  applications to the Chowla and Elliott conjectures*, Algebra & Number Theory 13 (2019)
  2103–2150. The remaining difficulty is the exceptional scales.
* `H2`, an even number `k + 1 ≥ 4` of points (`k` odd). This is open even with logarithmic
  averages. In that form it is equivalent to the logarithmically averaged Sarnak conjecture
  (T. Tao, *Equivalence of the logarithmically averaged Chowla and Sarnak conjectures*, 2017).

Numerically (sieve to `3 · 10^8`) the sums for several 3-, 4- and 5-point tuples stay within a
small multiple of `√N`, consistent with square-root cancellation.

`main` is the case split on the parity of `k`.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1

/-- Chowla's conjecture for an odd number `k + 1 ≥ 3` of points, with Cesàro averages. -/
def H1 : Prop := ∀ k : ℕ, 2 ≤ k → Even k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0)

/-- Chowla's conjecture for an even number `k + 1 ≥ 4` of points, with Cesàro averages. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i, 0 < g i) →
    Filter.Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      Filter.atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1.H3 := by
  intro h1 h2 k hk g hg hpos
  rcases Nat.even_or_odd k with he | ho
  · exact h1 k hk he g hg hpos
  · have hk3 : 3 ≤ k := by
      obtain ⟨m, rfl⟩ := ho
      omega
    exact h2 k hk3 ho g hg hpos

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R1
