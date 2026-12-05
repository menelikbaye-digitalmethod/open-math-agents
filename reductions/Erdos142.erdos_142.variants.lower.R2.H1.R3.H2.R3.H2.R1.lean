import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3
import Mathlib

/-!
# Cofinal progression lengths suffice for the ternary-scale bound

We reduce `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3.H2` (for every `k ≥ 4`, the
ternary-scale bound `r k (3 ^ m) ≤ C * 3 ^ m / (m * (log (m + 3)) ^ 2)` holds eventually) into:

1. `H1` (monotonicity in the progression length): a set with no non-trivial `k`-term progression
   has no non-trivial `k'`-term progression for `2 ≤ k ≤ k'`, because the first `k` terms of a
   `k'`-term progression form a `k`-term progression. Hence `r k N ≤ r k' N`.
2. `H2` (cofinal lengths): for every bound `K` some length `k ≥ K` satisfies the ternary-scale
   bound. Only an unbounded set of lengths is required, not every `k ≥ 4`.

Given `k ≥ 4`, choose `k' ≥ k` from `H2` and transfer its bound to `k` through `H1`, with the
same constant.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1

open Erdos142 Filter Real

/-- The extremal function `r k N` is monotone in the progression length `k ≥ 2`. -/
def H1 : Prop :=
  ∀ k k' N : ℕ, 2 ≤ k → k ≤ k' → r k N ≤ r k' N

/-- The ternary-scale density bound holds for arbitrarily long progression lengths. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ m : ℕ in atTop,
    (r k (3 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m / ((m : ℝ) * Real.log ((m : ℝ) + 3) ^ 2)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3.H2 := by
  intro h1 h2 k hk
  obtain ⟨k', hkk', C, hC, hev⟩ := h2 k
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev] with m hm
  have hmono : (r k (3 ^ m) : ℝ) ≤ (r k' (3 ^ m) : ℝ) := by
    exact_mod_cast h1 k k' (3 ^ m) (by omega) hkk'
  exact hmono.trans hm

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R3_H2_R1
