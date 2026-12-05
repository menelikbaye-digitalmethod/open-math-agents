import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1
import Mathlib

/-!
# Block Bound and Unconditional U^4 Bilinear Spectral Energy for Existential k >= 5 Density Increment
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1_H2_R1

open Filter Real Finset Erdos142
open scoped Classical

def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 5 →
    5 * S.card ≤ 4 * (N + 4) ∧
    ∃ p : ℕ, p.Prime ∧ 3 * N < p ∧ p ≤ 6 * N ∧
      (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p))

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 7 ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ((E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2) ^ 16 ≤
      (4 : ℝ) ^ 16 * (p : ℝ) ^ 27 *
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

def H3 : Prop :=
  ∀ (p : ℕ) [NeZero p] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p → ZMod p,
      (∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
      (∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ^ 4 ≤
      (p : ℝ) ^ 12 * ∑ h₁ : ZMod p,
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)

def H4 : Prop :=
  (∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N →
      (S : Set ℕ).IsAPOfLengthFree 5 → 0 < S.card → 5 * S.card ≤ 4 * (N + 4) →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p → ZMod p),
      3 * N < p ∧ p ≤ 6 * N ∧
      let E := S.image (fun x : ℕ => (x : ZMod p))
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Sp : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      E.card = S.card ∧
      ((E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2) ^ 16 ≤ (4 : ℝ) ^ 16 * (p : ℝ) ^ 28 * Sp ∧
      Sp ^ 4 ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p,
        ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧ (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤ ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ)) ∧
  (∀ K : ℕ, 6 ≤ K → ∃ k : ℕ, K ≤ k ∧ 5 ≤ k ∧ ∃ A B c0 : ℝ, 1 ≤ A ∧ 1 ≤ B ∧ 0 < c0 ∧
    ∀ (N : ℕ) (S : Finset ℕ), 2 ≤ N → S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree k → 0 < S.card →
      Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (N : ℝ) →
      ∃ a d M : ℕ, 0 < d ∧ 1 ≤ M ∧ (∀ j ∈ Finset.Icc 1 M, a + d * j ∈ Finset.Icc 1 N) ∧
        (N : ℝ) / Real.exp (A * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ^ B) ≤ (M : ℝ) ∧
        (1 + c0) * ((S.card : ℝ) / (N : ℝ)) * (M : ℝ) ≤ ((((Finset.Icc 1 M).image (fun j => a + d * j)) ∩ S).card : ℝ))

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
  · simp only [hx, ite_true]; rw [abs_le]; constructor <;> linarith
  · simp only [hx, ite_false, zero_sub, abs_neg, abs_of_nonneg hδ0]; exact hδ1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1.H2 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨⟨A, B, c0, hA, hB, hc0, h5⟩, h6⟩ := hCore
  intro K
  by_cases hK : K ≤ 5
  · refine ⟨5, hK, by omega, A, B, c0, hA, hB, hc0, fun N S hN hS hfree hSpos hexp => ?_⟩
    obtain ⟨hBlk, p, hp, hp3N, hp6N, hEcard, hEfree⟩ := hEmbed N hN S hS hfree
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
    have hvn := hVN p (by omega) E hEfree
    obtain ⟨ξ, hPar, hEn⟩ := hGowers p f hf
    have hcomb : ((E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2) ^ 16 ≤ (4 : ℝ) ^ 16 * (p : ℝ) ^ 28 *
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      calc ((E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2) ^ 16
          ≤ (4 : ℝ) ^ 16 * (p : ℝ) ^ 27 * _ := hvn
        _ ≤ (4 : ℝ) ^ 16 * (p : ℝ) ^ 27 * ((p : ℝ) * _) :=
            mul_le_mul_of_nonneg_left hPar (by positivity)
        _ = (4 : ℝ) ^ 16 * (p : ℝ) ^ 28 * _ := by ring
    exact h5 N S hN hS hfree hSpos hBlk hexp ⟨p, ⟨hp⟩, ξ, hp3N, hp6N, hEcard, hcomb, hEn⟩
  · exact h6 K (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R2_H2_R1_H2_R1
