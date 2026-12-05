import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1
import Mathlib

/-!
# Direct Gowers U^3 Parseval, Popular-Shift, and Additive Energy on ZMod (6*N+1)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1

open Filter Real Finset Erdos142

def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q,
      (∑ x : ZMod q, ∑ u : ZMod q, ∑ v : ZMod q, ∑ w : ZMod q,
        f x * f (x + u) * f (x + v) * f (x + w) *
          f (x + u + v) * f (x + u + w) * f (x + v + w) * f (x + u + v + w)) ≤
      (q : ℝ) * ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q) (η : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (q : ℝ) ^ 3 * η ≤ ∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 →
    ∃ H : Finset (ZMod q), (q : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
      ∀ h ∈ H, (q : ℝ) ^ 2 * η / 2 ≤
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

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

def H4 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
    ∀ (N : ℕ) (A : Finset ℕ), A ⊆ range N → 0 < A.card →
      let L := 2 + log ((N : ℝ) / (A.card : ℝ))
      C * L ^ B ≤ log (N : ℝ) → (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
      let m := 6 * N + 1
      let f : ZMod m → ℝ := fun x => (if x.val ∈ A then 1 else 0) - (if x.val < N then (A.card : ℝ) / N else 0)
      let η : ℝ := (A.card : ℝ) ^ 32 / (M * (N : ℝ) ^ 28 * (m : ℝ) ^ 4)
      (∃ (ξ : ZMod m → ZMod m) (H : Finset (ZMod m)),
        (m : ℝ) * η / 2 ≤ (H.card : ℝ) ∧
        (∀ h ∈ H, (m : ℝ) ^ 2 * η / 2 ≤
          ‖∑ x : ZMod m, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (m : ℂ))‖ ^ 2) ∧
        (m : ℝ) ^ 3 * η ^ 4 ≤
          ((((univ : Finset (ZMod m × ZMod m × ZMod m × ZMod m)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧ a + (N' - 1) * d < N ∧
        log (N : ℝ) - C * L ^ B ≤ log (N' : ℝ) ∧
        (1 + c / L ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤ (((range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1.H1 := by
  intro hPar hPop hEn hCore M hM
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hStep⟩ := hCore M hM
  refine ⟨C, c, B, q, hC, hc, hc1, hB, fun N A hA hApos hlog hfree hu3 => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have hcard_le : A.card ≤ N := by have := Finset.card_le_card hA; rwa [Finset.card_range] at this
    exact Nat.cast_pos.mpr (by omega)
  let m : ℕ := 6 * N + 1
  have : NeZero m := ⟨by dsimp [m]; omega⟩
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by dsimp [m]; omega)
  let f : ZMod m → ℝ := fun x => (if x.val ∈ A then 1 else 0) - (if x.val < N then (A.card : ℝ) / N else 0)
  have hf : ∀ x : ZMod m, |f x| ≤ 1 := fun x => by
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hA; rw [Finset.card_range] at this; exact_mod_cast this
    have hα0 : 0 ≤ (A.card : ℝ) / (N : ℝ) := div_nonneg (Nat.cast_nonneg _) hNpos.le
    have hα1 : (A.card : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr hcard_le
    dsimp only [f]
    by_cases h1 : x.val ∈ A <;> by_cases h2 : x.val < N <;> simp only [h1, h2, ite_true, ite_false]
    · rw [abs_le]; constructor <;> linarith
    · norm_num
    · rw [zero_sub, abs_neg, abs_of_nonneg hα0]; exact hα1
    · norm_num
  obtain ⟨ξ, hP⟩ := hPar m f hf
  let η : ℝ := (A.card : ℝ) ^ 32 / (M * (N : ℝ) ^ 28 * (m : ℝ) ^ 4)
  have hη : 0 ≤ η := div_nonneg (pow_nonneg (Nat.cast_nonneg _) 32)
    (mul_nonneg (mul_nonneg hM.le (pow_nonneg hNpos.le 28)) (pow_nonneg hmpos.le 4))
  have hS3 : (m : ℝ) ^ 3 * η ≤ ∑ h : ZMod m,
      ‖∑ x : ZMod m, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (m : ℂ))‖ ^ 2 := by
    have hden_pos : (0 : ℝ) < M * (N : ℝ) ^ 28 := mul_pos hM (pow_pos hNpos 28)
    have hmul : (M * (N : ℝ) ^ 28) * ((m : ℝ) * ((m : ℝ) ^ 3 * η)) ≤
        (M * (N : ℝ) ^ 28) * ((m : ℝ) * ∑ h : ZMod m,
          ‖∑ x : ZMod m, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (m : ℂ))‖ ^ 2) := by
      have hlhs : (M * (N : ℝ) ^ 28) * ((m : ℝ) * ((m : ℝ) ^ 3 * η)) = (A.card : ℝ) ^ 32 := by
        dsimp only [η]; field_simp [hM.ne', hNpos.ne', hmpos.ne']
      rw [hlhs]
      calc (A.card : ℝ) ^ 32
          ≤ M * (N : ℝ) ^ 28 * _ := hu3
        _ ≤ M * (N : ℝ) ^ 28 * ((m : ℝ) * _) := mul_le_mul_of_nonneg_left hP hden_pos.le
    exact le_of_mul_le_mul_left (le_of_mul_le_mul_left hmul hden_pos) hmpos
  obtain ⟨H, hHcard, hHpt⟩ := hPop m f ξ η hf hη hS3
  have hE3 := hEn m f ξ η hf hη hS3
  exact hStep N A hA hApos hlog hfree ⟨ξ, H, hHcard, hHpt, hE3⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1
