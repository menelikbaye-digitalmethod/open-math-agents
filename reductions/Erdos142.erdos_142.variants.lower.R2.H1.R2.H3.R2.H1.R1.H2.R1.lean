import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1
import Mathlib

/-!
# Absorbing the implied constant with one extra logarithm

Reduces `Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R2.H1.R1.H2` (some `C > 0` such that, for large primes `p`, every 4-AP-free `E ⊆ ZMod p`
with the stated Fourier and additive-energy witness has `|E| ≤ C * p / (log p) ^ 5`) to:

1. `H1` (absorbing the constant): for every real `C`, eventually
   `C * p / (log p) ^ 6 ≤ p / (log p) ^ 5`, since `log p → ∞`.
2. `H2`: the same statement with an arbitrary real constant and `(log p) ^ 6`.

`main` takes the constant `1` and combines the two eventual statements.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1

open Filter Real

/-- A constant factor is absorbed by one extra power of `log p`. -/
def H1 : Prop :=
  ∀ C : ℝ, ∀ᶠ p : ℕ in atTop,
    C * (p : ℝ) / Real.log (p : ℝ) ^ 6 ≤ (p : ℝ) / Real.log (p : ℝ) ^ 5

/-- The bound with one more logarithm and an arbitrary constant. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      (∃ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        (p : ℝ) ^ 3 * (α ^ 4 / 6) ^ 32 ≤
          (((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ)) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 6

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨C, hev⟩ := h2
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hev, h1 C] with p hp hc
  intro _ E α f hfree hxi
  rw [one_mul]
  exact (hp E hfree hxi).trans hc

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H1_R1_H2_R1
