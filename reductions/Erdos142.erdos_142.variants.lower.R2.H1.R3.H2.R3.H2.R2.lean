import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3
import Mathlib

/-!
# Bounds at powers of three for all lengths at least four from arbitrarily long lengths

The step asks, for every length `k ≥ 4`, for a bound
`r k (3 ^ m) ≤ C * 3 ^ m / (m * log (m + 3) ^ 2)` for all large `m`. A set with no
non-trivial `k`-term progression has no non-trivial `k'`-term progression for any `k' ≥ k`,
so `r k N ≤ r k' N` whenever `2 ≤ k ≤ k'` (`H1`, proved in a companion pull request).
Applied at `N = 3 ^ m`, the bound at one larger length `k'` gives the same bound (same
constant `C`) at length `k`. `H2` is the remaining core: such a bound holds for arbitrarily
large lengths, which is equivalent to the step given `H1`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2

open Erdos142 Filter Real
open scoped Topology

/-- Monotonicity of `r k N` in the progression length `k`, for `2 ≤ k ≤ k'`. -/
def H1 : Prop :=
  ∀ k k' N : ℕ, 2 ≤ k → k ≤ k' → r k N ≤ r k' N

/-- The bound at powers of three holds for arbitrarily large lengths. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ 4 ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3.H2 := by
  intro hmono hcof k hk
  obtain ⟨k', hkk', _, C, hC, hev⟩ := hcof k
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with m hm
  have hle : (r k (3 ^ m) : ℝ) ≤ (r k' (3 ^ m) : ℝ) := by
    exact_mod_cast hmono k k' (3 ^ m) (by omega) hkk'
  exact hle.trans hm

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R2
