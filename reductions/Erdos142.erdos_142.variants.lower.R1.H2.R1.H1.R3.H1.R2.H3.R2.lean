import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2
import Mathlib

/-!
# A density threshold with an implied constant

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R2.H3` (a statement whose density threshold is `N * exp (-c * (log (log N)) ^ A)`)
to:

1. `H1` (absorbing the constant): for every real `C`, `c > 0` and `A > 0`, eventually
   `C * N * exp (-c * (log (log N)) ^ A) ≤ N * exp (-(c / 2) * (log (log N)) ^ A)`, because
   `(log (log N)) ^ A → ∞`.
2. `H2`: the same statement with the threshold `C * N * exp (-c * (log (log N)) ^ A)` for some
   real constant `C`.

`main` takes `A` and `c / 2`: a set above the new threshold is above the threshold of `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R2

open Filter Real Finset

/-- A constant factor in the density threshold is absorbed by halving the constant in the exponent. -/
def H1 : Prop :=
  ∀ C c A : ℝ, 0 < c → 0 < A → ∀ᶠ N : ℕ in atTop,
    C * (N : ℝ) * Real.exp (-c * Real.log (Real.log (N : ℝ)) ^ A) ≤
      (N : ℝ) * Real.exp (-(c / 2) * Real.log (Real.log (N : ℝ)) ^ A)

/-- The statement with an implied constant in the density threshold. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ A c C : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
      C * (N : ℝ) * exp (-c * log (log (N : ℝ)) ^ A) < (S.card : ℝ) →
      ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2.H3 := by
  intro h1 h2 k hk
  obtain ⟨A, c, C, hA, hc, hev⟩ := h2 k hk
  refine ⟨A, c / 2, hA, by positivity, ?_⟩
  filter_upwards [hev, h1 C c A hc (by linarith)] with N hN hC
  intro S hS hlt
  exact hN S hS (lt_of_le_of_lt hC hlt)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R3_H1_R2_H3_R2
