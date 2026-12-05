import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2
import Mathlib

/-!
# A density threshold with an implied constant

Reduces `Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R3.H2.R2.H2` (a statement with density threshold `p * exp (-c * (log p) ^ ε)`) to:

1. `H1` (absorbing the constant): for every real `C`, `c > 0` and `ε > 0`, eventually `C * N * exp (-c * (log N) ^ ε) ≤ N * exp (-(c / 2) * (log N) ^ ε)`, because `(log N) ^ ε → ∞`.
2. `H2`: the same statement with the threshold multiplied by some real constant `C`.

`main` halves the constant in the exponent: a set above the new threshold is above the
threshold of `H2`.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R2

open Filter Real Finset

/-- A constant factor in the density threshold is absorbed by halving the constant in the exponent. -/
def H1 : Prop :=
  ∀ C c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ N : ℕ in atTop,
    C * (N : ℝ) * Real.exp (-c * Real.log (N : ℝ) ^ ε) ≤
      (N : ℝ) * Real.exp (-(c / 2) * Real.log (N : ℝ) ^ ε)

/-- The statement with an implied constant in the density threshold. -/
def H2 : Prop :=
  ∃ c ε C : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      C * (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ ξ : ZMod p → ZMod p → ZMod p,
        (p : ℝ) ^ 4 * (α ^ 5 / 10) ^ 16 ≤
          ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
              Complex.exp (2 * π * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2.H2 := by
  intro h1 h2
  obtain ⟨c, ε, C, hc, hε, hε1, hev⟩ := h2
  refine ⟨c / 2, ε, by positivity, hε, hε1, ?_⟩
  filter_upwards [hev, h1 C c ε hc hε] with p hp hC
  intro _ E α f hlt
  exact hp E (lt_of_le_of_lt hC hlt)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R2
