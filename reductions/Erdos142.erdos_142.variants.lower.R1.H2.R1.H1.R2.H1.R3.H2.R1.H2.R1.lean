import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1
import Mathlib

/-!
# Popular-pair extraction and Gowers U^4 bilinear additive energy for halving density increment

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1.H2` (`U^4`
derivative Fourier spectrum `ξ : ZMod q → ZMod q → ZMod q` to halving density increment) into:
- `H1`: Markov popular-pair extraction `H ⊆ ZMod q × ZMod q` with pointwise Fourier correlation.
- `H2`: Gowers (2001) fiberwise Cauchy-Schwarz and Parseval bilinear additive energy lower bound
  `q ^ 4 * η ^ 4 ≤ ∑ h₁, E(ξ h₁)`.
- `H3`: Gowers `U^4` inverse theorem and halving density increment from `(ξ, H, ∑ h₁, E(ξ h₁))`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1_H2_R1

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

/-- Gowers `U^4` inverse theorem and halving density increment from `(ξ, H, ∑ h₁, E(ξ h₁))`. -/
def H3 : Prop :=
  ∃ D L₀ T₀ : ℝ, 0 < D ∧ ∀ (N : ℕ) (S : Finset ℕ),
    2 ≤ N → S ⊆ Finset.Icc 1 N → 0 < S.card →
    let p := max 2 (log (2 * (N : ℝ) / (S.card : ℝ)))
    T₀ < p → L₀ * sqrt p ≤ log (log (N : ℝ)) →
    (∃ (q : ℕ) (_ : Fact q.Prime) (ξ : ZMod q → ZMod q → ZMod q) (H : Finset (ZMod q × ZMod q)),
      2 * N < q ∧ q ≤ 4 * N ∧
      let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
      let δ : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
      let η : ℝ := (δ ^ 5 / 10) ^ 16
      (q : ℝ) ^ 2 * η / 2 ≤ (H.card : ℝ) ∧
      (∀ t ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
        ‖∑ x : ZMod q, ((f x * f (x + t.1) * f (x + t.2) * f (x + t.1 + t.2) : ℝ) : ℂ) *
          Complex.exp (2 * π * Complex.I * (((x * ξ t.1 t.2).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ∧
      (q : ℝ) ^ 4 * η ^ 4 ≤
        ∑ h₁ : ZMod q,
          ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
    ∃ a r M : ℕ, 0 < r ∧ 2 ≤ M ∧
      (∀ i ∈ Icc 1 M, a + (i - 1) * r ∈ Icc 1 N) ∧
      let U := ((Icc 1 M).image (fun i => a + (i - 1) * r)) ∩ S
      let p' := max 2 (log (2 * (M : ℝ) / (U.card : ℝ)))
      0 < U.card ∧ p' ≤ p / 2 ∧ log (log (N : ℝ)) ≤ log (log (M : ℝ)) + D * sqrt p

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

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1.H2 := by
  intro hPop hEnergy hCore
  obtain ⟨D, L₀, T₀, hD, hstep⟩ := hCore
  refine ⟨D, L₀, T₀, hD, ?_⟩
  intro N S hN hS hSpos p hT hbudget hspec
  refine hstep N S hN hS hSpos hT hbudget ?_
  obtain ⟨q, hqPrime, ξ, hq1, hq2, hS4⟩ := hspec
  haveI : Fact q.Prime := hqPrime
  haveI : NeZero q := ⟨hqPrime.out.ne_zero⟩
  let E : Finset (ZMod q) := S.image (fun x : ℕ => (x : ZMod q))
  let δ : ℝ := (E.card : ℝ) / (q : ℝ)
  let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - δ
  let η : ℝ := (δ ^ 5 / 10) ^ 16
  have hf : ∀ x : ZMod q, |f x| ≤ 1 := fun x => balanced_abs_le_one q E x
  have hη : 0 ≤ η := by positivity
  obtain ⟨H, hHcard, hHpt⟩ := hPop q f ξ η hf hη hS4
  have hE := hEnergy q f ξ η hf hη hS4
  exact ⟨q, hqPrime, ξ, H, hq1, hq2, hHcard, hHpt, hE⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R2_H1_R3_H2_R1_H2_R1
