import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1
import Mathlib

/-!
# Gowers U^3 derivative spectrum, popular-shift extraction, and additive energy for 4-APs in ZMod p

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1.H2` (`U^3` non-uniformity
to 4-AP existence in `ZMod p` above `C p / (log p)^5`) into the classical Gowers (1998) stages:
- `H1`: Gowers `U^3` Parseval derivative-spectrum extraction `ξ : ZMod p → ZMod p`.
- `H2`: Markov popular-shift extraction `H ⊆ ZMod p` with pointwise derivative Fourier bias.
- `H3`: Gowers (1998) two-fold Cauchy-Schwarz and Parseval additive-quadruple energy lower bound
  `p ^ 3 * η ^ 4 ≤ E(ξ)`.
- `H4`: Gowers `U^3` inverse theorem and 4-AP extraction from `(ξ, H, E(ξ))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1_H2_R1

open Filter Real Finset

/-- Gowers `U^3` Parseval derivative-spectrum extraction on `ZMod q`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q,
      ∑ x : ZMod q, ∑ u1 : ZMod q, ∑ u2 : ZMod q, ∑ u3 : ZMod q,
        f x * f (x + u1) * f (x + u2) * f (x + u3) *
          f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3) ≤
      (q : ℝ) * ∑ h₁ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Markov popular-shift extraction for large `U^3` derivative Fourier energy. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    ∃ H : Finset (ZMod q),
      (q : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Gowers (1998) Cauchy-Schwarz and Parseval additive-quadruple energy of `ξ`. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    (q : ℝ) ^ 3 * η ^ 4 ≤
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

/-- Gowers `U^3` inverse theorem and 4-AP extraction in `ZMod p` from `(ξ, H, E(ξ))`. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let η : ℝ := (α ^ 4 / 30) ^ 8
      C * (p : ℝ) / Real.log (p : ℝ) ^ 5 < (E.card : ℝ) →
      (∃ (ξ : ZMod p → ZMod p) (H : Finset (ZMod p)),
        (p : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
        (∀ h ∈ H, (p : ℝ) ^ 2 * η / 2 ≤
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ∧
        (p : ℝ) ^ 3 * η ^ 4 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1.H2 := by
  intro hParseval hPop hEnergy hCore
  obtain ⟨C, hC, hEv⟩ := hCore
  refine ⟨C, hC, ?_⟩
  filter_upwards [hEv] with p hp hPrime E α f hcard hu3
  haveI : NeZero p := ⟨hPrime.out.ne_zero⟩
  refine hp E hcard ?_
  let η : ℝ := (α ^ 4 / 30) ^ 8
  have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
  have hη : 0 ≤ η := by positivity
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hPrime.out.pos
  obtain ⟨ξ, hξ⟩ := hParseval p f hf
  have hS3 : (p : ℝ) ^ 3 * η ≤ ∑ h : ZMod p,
      ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hmul : (p : ℝ) * ((p : ℝ) ^ 3 * η) ≤ (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      calc (p : ℝ) * ((p : ℝ) ^ 3 * η) = η * (p : ℝ) ^ 4 := by ring
        _ ≤ ∑ x : ZMod p, ∑ u1 : ZMod p, ∑ u2 : ZMod p, ∑ u3 : ZMod p,
              f x * f (x + u1) * f (x + u2) * f (x + u3) *
                f (x + u1 + u2) * f (x + u1 + u3) * f (x + u2 + u3) * f (x + u1 + u2 + u3) := hu3
        _ ≤ (p : ℝ) * ∑ h₁ : ZMod p,
              ‖∑ x : ZMod p, ((f x * f (x + h₁) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := hξ
    exact le_of_mul_le_mul_left hmul hppos
  obtain ⟨H, hHcard, hHpt⟩ := hPop p f ξ η hf hη hS3
  have hE := hEnergy p f ξ η hf hη hS3
  exact ⟨ξ, H, hHcard, hHpt, hE⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R1_H1_R1_H2_R1
