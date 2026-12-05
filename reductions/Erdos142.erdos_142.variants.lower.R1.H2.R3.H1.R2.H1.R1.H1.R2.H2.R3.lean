import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2
import Mathlib

/-!
# Reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R3

Credit: @SSmurf

Splits the eventual stretched-exponential bound for `r 4 N` into
* `H1`: the same bound along the dyadic scales `N = 2 ^ j` only, in the form
  `r 4 (2 ^ j) ≤ 2 ^ j * exp (-c * j ^ ε)` for all large `j`;
* `H2`: the transfer from dyadic scales to all `N`, for any `k`: if `2 ^ j ≤ N < 2 ^ (j + 1)` then
  `r k N ≤ r k (2 ^ (j + 1)) ≤ 2 * N * exp (-c * (j + 1) ^ ε)` and `j + 1 ≥ log N`, since `log 2 < 1`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3

open Erdos142 Filter Real

/-- Stretched-exponential bound for `r 4` at the dyadic scales `2 ^ j`. -/
def H1 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ j : ℕ in atTop,
    (r 4 (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * exp (-c * (j : ℝ) ^ ε)

/-- Transfer of a dyadic stretched-exponential bound to all large `N`, for any `k`. -/
def H2 : Prop :=
  ∀ (k : ℕ) (c ε : ℝ), 0 < c → 0 < ε →
    (∀ᶠ j : ℕ in atTop, (r k (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * exp (-c * (j : ℝ) ^ ε)) →
    ∀ᶠ N : ℕ in atTop, (r k N : ℝ) ≤ 2 * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)

theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2.H2 := by
  rintro ⟨c, ε, hc, hε, hdy⟩ htr
  exact ⟨2, c, ε, by norm_num, hc, hε, htr 4 c ε hc hε hdy⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R3
