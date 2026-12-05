import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1
import Mathlib

/-!
# Gowers U^4 derivative spectrum, popular-pair extraction, and bilinear additive energy

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1.H2` (`U^4`
non-uniformity to halving density increment for `k = 5`) along the Gowers (2001) harmonic pipeline:
- `H1`: Fiberwise `U^4` Parseval derivative-spectrum extraction `ξ : ZMod q → ZMod q → ZMod q`.
- `H2`: Markov popular-pair extraction `H ⊆ ZMod q × ZMod q` with pointwise Fourier correlation.
- `H3`: Gowers (2001) fiberwise Cauchy-Schwarz and Parseval bilinear additive energy lower bound
  `q ^ 4 * η ^ 4 ≤ ∑ h₁, E(ξ h₁)`.
- `H4`: Gowers `U^4` inverse theorem and halving density increment from `(ξ, H, ∑ h₁, E(ξ h₁))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1

open Filter Real Finset

/-- Fiberwise Gowers `U^4` Parseval derivative-spectrum extraction on `ZMod q`. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q → ZMod q,
      ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) ≤
      (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

/-- Markov popular-pair extraction for large `U^4` derivative Fourier energy. -/
def H2 : Prop :=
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
def H3 : Prop :=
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

/-- Gowers `U^4` inverse theorem and halving density increment from `(ξ, H, ∑ h₁, E(ξ h₁))`. -/
def H4 : Prop :=
  ∃ D L₀ T₀ : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    let p := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * Real.sqrt p ≤ Real.log (Real.log (N : ℝ)) →
    (∃ (q : ℕ) (_ : Fact q.Prime) (ξ : ZMod q → ZMod q → ZMod q) (H : Finset (ZMod q × ZMod q)),
      2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      let δ : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
      let η : ℝ := (δ ^ 5 / 10) ^ 16
      (q : ℝ) ^ 2 * η / 2 ≤ (H.card : ℝ) ∧
      (∀ p ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
        ‖∑ x : ZMod q, ((f x * f (x + p.1) * f (x + p.2) * f (x + p.1 + p.2) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ p.1 p.2).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
      (q : ℝ) ^ 4 * η ^ 4 ≤
        ∑ h₁ : ZMod q,
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
    ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
      (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * r ∈ Finset.Icc 1 N) ∧
      let U := ((Finset.Icc 1 M).image (fun i => a + (i - 1) * r)) ∩ S
      let p' := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧
        Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (M : ℝ)) + D * Real.sqrt p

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1.H2 := by
  intro hParseval hPop hEnergy hCore
  obtain ⟨D, L₀, T₀, hD, hstep⟩ := hCore
  refine ⟨D, L₀, T₀, hD, ?_⟩
  intro N S hN hS hSpos p hT hbudget hU4
  refine hstep N S hN hS hSpos hT hbudget ?_
  obtain ⟨q, hqPrime, hq1, hq2, hu4⟩ := hU4
  haveI : Fact q.Prime := hqPrime
  haveI : NeZero q := ⟨hqPrime.out.ne_zero⟩
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  let δ : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
  let η : ℝ := (δ ^ 5 / 10) ^ 16
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := fun x => balanced_abs_le_one q E x
  have hη : 0 ≤ η := by positivity
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hqPrime.out.pos
  obtain ⟨ξ, hξ⟩ := hParseval q f hf
  have hS4 : (q : ℝ) ^ 4 * η ≤ ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    have hmul : (q : ℝ) * ((q : ℝ) ^ 4 * η) ≤ (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
      calc (q : ℝ) * ((q : ℝ) ^ 4 * η) = (q : ℝ) ^ 5 * η := by ring
        _ ≤ ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
              (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
              (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
              ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
              (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) := hu4
        _ ≤ (q : ℝ) * ∑ h₁ : ZMod q, ∑ h₂ : ZMod q,
              ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := hξ
    exact le_of_mul_le_mul_left hmul hqpos
  obtain ⟨H, hHcard, hHpt⟩ := hPop q f ξ η hf hη hS4
  have hE := hEnergy q f ξ η hf hη hS4
  exact ⟨q, hqPrime, ξ, H, hq1, hq2, hHcard, hHpt, hE⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R2_H2_R1_H2_R1
