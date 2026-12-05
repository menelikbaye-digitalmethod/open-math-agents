import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1
import Mathlib

/-!
# Quasipolynomial bounds for all lengths at least five from arbitrarily long lengths

The step asks, for every length `k ≥ 5`, for a bound
`r k N ≤ N * exp (-c * (log log N) ^ A)` with `1 < A`. A set with no non-trivial `k`-term
progression has no non-trivial `k'`-term progression for any `k' ≥ k`, so `r k N ≤ r k' N`
whenever `2 ≤ k ≤ k'` (`H1`, proved in a companion pull request). Hence the bound at one
larger length `k'` gives the same bound (same `N`, same constants) at length `k`.
`H2` is the remaining core: such a bound holds for arbitrarily large lengths, which is
equivalent to the step given `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3

open Erdos142 Filter Real

/-- Monotonicity of `r k N` in the progression length `k`, for `2 ≤ k ≤ k'`. -/
def H1 : Prop :=
  ∀ k k' N : ℕ, 2 ≤ k → k ≤ k' → r k N ≤ r k' N

/-- The quasipolynomial bound holds for arbitrarily large lengths. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 5 ≤ k ∧ ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1.H2 := by
  intro hmono hcof k hk
  obtain ⟨k', hkk', _, A, c, hA, hc, hev⟩ := hcof k
  refine ⟨A, c, hA, hc, ?_⟩
  filter_upwards [hev] with N hN
  have hle : (r k N : ℝ) ≤ (r k' N : ℝ) := by
    exact_mod_cast hmono k k' N (by omega) hkk'
  exact hle.trans hN

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R3
