import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2
import Mathlib

/-!
# Absorbing the implied constant into the exponent

Reduces `Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R2.H2.R2.H2` to:

1. `H1` (absorbing the constant): a constant factor is eventually absorbed by an extra power
   of the logarithmic quantity, since that quantity tends to infinity.
2. `H2`: the anchored prime-field bound for long progressions with an implied constant and exponent `1 + 2 δ`.

`main` takes the exponent from `H2` and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1

open Filter Real

/-- A constant factor is absorbed by an extra power `(log p) ^ δ`. -/
def H1 : Prop :=
  ∀ C δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ) ≤ (p : ℝ) / Real.log (p : ℝ) ^ (1 + δ)

/-- The bound with an implied constant and a doubled saving exponent. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p), (0 : ZMod p) ∈ E → (1 : ZMod p) ∈ E →
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ (1 + 2 * δ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2.H2 := by
  intro h1 h2 K
  obtain ⟨k, hK, δ, C, hδ, hev⟩ := h2 K
  refine ⟨k, hK, δ, hδ, ?_⟩
  filter_upwards [hev, h1 C δ hδ] with p hp hc hpr E h0 h1E hfree
  exact (hp hpr E h0 h1E hfree).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R2_H2_R2_H2_R1
