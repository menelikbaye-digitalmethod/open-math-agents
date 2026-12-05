import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4
import Mathlib

/-!
# Dyadic quasi-polynomial saving for long progressions, up to a constant factor

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R3.H2.R1.H2.R4.H2` (for every `k ≥ 5` some
`A > 1`, `c > 0` with `r k (2 ^ j) ≤ 2 ^ j * exp (-c * (log j) ^ A)` for all large `j`) to:

1. `H1` (absorbing the constant): for every real `C`, `c > 0` and `A > 0`, eventually in `j`,
   `C * 2 ^ j * exp (-c * (log j) ^ A) ≤ 2 ^ j * exp (-(c / 2) * (log j) ^ A)`, because
   `(log j) ^ A → ∞`, so `C * exp (-(c / 2) * (log j) ^ A) ≤ 1` eventually.
2. `H2` (the saving with an implied constant): for every `k ≥ 5` some `A > 1`, `c > 0` and `C`
   with `r k (2 ^ j) ≤ C * 2 ^ j * exp (-c * (log j) ^ A)` for all large `j`.

`main` takes `A` and `c / 2` and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1

open Erdos142 Filter Real

/-- A constant factor is absorbed by halving the constant in the exponent. -/
def H1 : Prop :=
  ∀ C c A : ℝ, 0 < c → 0 < A → ∀ᶠ j : ℕ in atTop,
    C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A) ≤
      (2 : ℝ) ^ j * Real.exp (-(c / 2) * Real.log (j : ℝ) ^ A)

/-- The dyadic quasi-polynomial saving with an implied constant. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ j : ℕ in atTop,
    (r k (2 ^ j) : ℝ) ≤ C * (2 : ℝ) ^ j * Real.exp (-c * Real.log (j : ℝ) ^ A)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4.H2 := by
  intro h1 h2 k hk
  obtain ⟨A, c, C, hA, hc, hev⟩ := h2 k hk
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  filter_upwards [hev, h1 C c A hc (by linarith)] with j hj hC
  exact hj.trans hC

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R3_H2_R1_H2_R4_H2_R1
