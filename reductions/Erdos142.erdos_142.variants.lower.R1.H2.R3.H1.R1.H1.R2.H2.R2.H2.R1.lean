import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2
import Mathlib

/-!
# Bertrand Embedding and Unconditional Gowers U^4 Bilinear Spectral Energy for k >= 5 Density Increment
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R1

open Filter Real Finset

def H1 : Prop :=
  ∀ k N : ℕ, 5 ≤ k → 3 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))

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
  (∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → 0 < A.card →
      let L := 2 + log ((N : ℝ) / (A.card : ℝ))
      C * L ^ B ≤ log (N : ℝ) → (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p → ZMod p),
      2 * N < p ∧ p ≤ 4 * N ∧
      let E := A.image (fun x : ℕ => (x : ZMod p))
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Sp : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      E.card = A.card ∧
      ((E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2) ^ 16 ≤ (4 : ℝ) ^ 16 * (p : ℝ) ^ 28 * Sp ∧
      Sp ^ 4 ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p,
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        log (N : ℝ) - C * L ^ B ≤ log (N' : ℝ) ∧
        (1 + c / L ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
          (((range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)) ∧
  (∀ k : ℕ, 6 ≤ k →
    ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → 0 < A.card →
        let L := 2 + log ((N : ℝ) / (A.card : ℝ))
        C * L ^ B ≤ log (N : ℝ) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
          log (N : ℝ) - C * L ^ B ≤ log (N' : ℝ) ∧
          (1 + c / L ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ))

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2.H2 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨⟨C, c, B, q, hC, hc, hc1, hB, h5⟩, h6⟩ := hCore
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hk6
  · refine ⟨C, c, B, q, hC, hc, hc1, hB, fun N A hA hApos hlog hfree => ?_⟩
    have hN3 : 3 ≤ N := by
      have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
        have := Finset.card_le_card hA; rw [Finset.card_range] at this; exact_mod_cast this
      have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
      have hdiv1 : 1 ≤ (N : ℝ) / (A.card : ℝ) := (one_le_div hAposR).mpr hcard_le
      have hlog0 : 0 ≤ Real.log ((N : ℝ) / (A.card : ℝ)) := Real.log_nonneg hdiv1
      have hpow2 : (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
          _ ≤ (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B := pow_le_pow_left₀ (by norm_num) (by linarith) B
      have hlogN2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by nlinarith
      by_contra hlt
      have hNle : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
      have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
      have hexp2 : Real.exp 2 ≤ (N : ℝ) := by
        calc Real.exp 2 ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hlogN2
          _ = (N : ℝ) := Real.exp_log hNpos
      have hexp1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hexp12 : Real.exp 1 < Real.exp 2 := Real.exp_lt_exp.mpr (by norm_num)
      linarith
    obtain ⟨p, hp, hp2N, hp4N, hEcard, hEfree⟩ := hEmbed 5 N (by omega) hN3 A hA hfree
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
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
    exact h5 N A hA hApos hlog ⟨p, ⟨hp⟩, ξ, hp2N, hp4N, hEcard, hcomb, hEn⟩
  · exact h6 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H2_R1
