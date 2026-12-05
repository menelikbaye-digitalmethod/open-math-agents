import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2
import Mathlib

/-!
# Popular-pair extraction and Gowers U^4 bilinear additive energy for 5-APs in ZMod p

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2.H2` (`U^4` derivative
Fourier spectrum `ξ : ZMod p → ZMod p → ZMod p` to 5-AP existence in `ZMod p`) into:
- `H1`: Markov popular-pair extraction `H ⊆ ZMod p × ZMod p` with pointwise Fourier correlation.
- `H2`: Gowers (2001) fiberwise Cauchy-Schwarz and Parseval bilinear additive energy lower bound
  `p ^ 4 * η ^ 4 ≤ ∑ h₁, E(ξ h₁)`.
- `H3`: Gowers `U^4` inverse theorem and 5-AP extraction from `(ξ, H, ∑ h₁, E(ξ h₁))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R1

open Filter Real Finset

/-- Markov popular-pair extraction for large `U^4` derivative Fourier energy. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    ∃ H : Finset (ZMod q × ZMod q),
      (q : ℝ) ^ 2 * η / 2 ≤ (H.card : ℝ) ∧
      ∀ p ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
        ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Gowers (2001) fiberwise Cauchy-Schwarz and Parseval bilinear additive energy of `ξ`. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    (q : ℝ) ^ 4 * η ^ 4 ≤
      ∑ h₁ : ZMod q,
        ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)

/-- Gowers `U^4` inverse theorem and 5-AP extraction in `ZMod p` from `(ξ, H, ∑ h₁, E(ξ h₁))`. -/
def H3 : Prop :=
  ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 5 / 10) ^ 16
      (p : ℝ) * exp (-c * log (p : ℝ) ^ ε) < (E.card : ℝ) →
      (∃ (ξ : ZMod p → ZMod p → ZMod p) (H : Finset (ZMod p × ZMod p)),
        (p : ℝ) ^ 2 * η / 2 ≤ (H.card : ℝ) ∧
        (∀ q ∈ H, (p : ℝ) ^ 2 * η / 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + q.1) * f (x + q.2) * f (x + q.1 + q.2) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ q.1 q.2).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (p : ℝ) ^ 4 * η ^ 4 ≤
          ∑ h₁ : ZMod p,
            ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
              (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
                ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E

lemma balanced_abs_le_one (q : ℕ) [NeZero q] (E : Finset (ZMod q)) (x : ZMod q) :
    |(if x ∈ E then (1 : ℝ) else 0) - (E.card : ℝ) / (q : ℝ)| ≤ 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hcard : (E.card : ℝ) ≤ (q : ℝ) := by
    have hle : E.card ≤ Fintype.card (ZMod q) := Finset.card_le_univ E
    rw [ZMod.card] at hle
    exact_mod_cast hle
  have hδ0 : 0 ≤ (E.card : ℝ) / (q : ℝ) := div_nonneg (Nat.cast_nonneg _) hqpos.le
  have hδ1 : (E.card : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hqpos).mpr hcard
  by_cases hx : x ∈ E
  · simp only [hx, ite_true]
    rw [abs_le]
    constructor <;> linarith
  · simp only [hx, ite_false, zero_sub, abs_neg, abs_of_nonneg hδ0]
    exact hδ1

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2.H2 := by
  intro hPop hEnergy hCore
  obtain ⟨c, ε, hc, hε0, hε1, hEv⟩ := hCore
  refine ⟨c, ε, hc, hε0, hε1, ?_⟩
  filter_upwards [hEv] with p hp hPrime E α f hcard hspec
  haveI : NeZero p := ⟨hPrime.out.ne_zero⟩
  refine hp E hcard ?_
  obtain ⟨ξ, hS⟩ := hspec
  let η : ℝ := (α ^ 5 / 10) ^ 16
  have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
  have hη : 0 ≤ η := by positivity
  obtain ⟨H, hHcard, hHpt⟩ := hPop p f ξ η hf hη hS
  have hE := hEnergy p f ξ η hf hη hS
  exact ⟨ξ, H, hHcard, hHpt, hE⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R3_H2_R2_H2_R1
