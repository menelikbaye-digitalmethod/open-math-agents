import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R6
import Mathlib

/-!
# Power saving for all lengths at least four from arbitrarily long lengths

The step asks, for every length `k ≥ 4`, for a saving of a power of `log N` beyond one
logarithm in `r k N`. A set with no non-trivial `k`-term progression has no non-trivial
`k'`-term progression for any `k' ≥ k`, so `r k N ≤ r k' N` whenever `2 ≤ k ≤ k'`
(`H1`, proved in a companion pull request). Hence a bound for `r k' N` at a single larger
length `k'` gives the same bound for `r k N`, at the same `N` and with the same exponent.
`H2` is the remaining core: such a power saving holds for arbitrarily large lengths
(cofinally many `k`), which is equivalent to the step given `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2

open Erdos142 Filter Real

/-- Monotonicity of `r k N` in the progression length `k`, for `2 ≤ k ≤ k'`. -/
def H1 : Prop :=
  ∀ k k' N : ℕ, 2 ≤ k → k ≤ k' → r k N ≤ r k' N

/-- The power saving beyond one logarithm holds for arbitrarily large lengths. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ N : ℕ in atTop,
    (r k N : ℝ) ≤ (N : ℝ) / log (N : ℝ) ^ (1 + ε)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6.H2 := by
  intro hmono hcof k hk
  obtain ⟨k', hkk', _, ε, hε, hev⟩ := hcof k
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hev] with N hN
  have hle : (r k N : ℝ) ≤ (r k' N : ℝ) := by
    exact_mod_cast hmono k k' N (by omega) hkk'
  exact hle.trans hN

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R6_H2_R2
