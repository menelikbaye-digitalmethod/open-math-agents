import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Unconditional Polynomial Gowers U^3 GenVN, Parseval, and Additive Energy on ZMod p
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R3

open Filter Real Finset Erdos142

def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤
      (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod q → ZMod q,
      (∑ x : ZMod q, ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) ≤
      (q : ℝ) * ∑ h : ZMod q,
        ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2

def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (ξ : ZMod q → ZMod q),
    (∀ x, |f x| ≤ 1) →
    (∑ h : ZMod q,
      ‖∑ x : ZMod q, ((f x * f (x + h) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2) ^ 4 ≤
    (q : ℝ) ^ 9 *
      ((((Finset.univ : Finset (ZMod q × ZMod q × ZMod q × ZMod q)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

def H4 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧ ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (∃ ξ : ZMod p → ZMod p,
        let Sp : ℝ := ∑ h : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
        ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Sp ∧
        Sp ^ 4 ≤ (p : ℝ) ^ 9 *
          ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1.H1 := by
  intro hVN hPar hEn hCore
  obtain ⟨C, c, ε, hC, hc, hε, hstep⟩ := hCore
  let c' : ℝ := min c (1 / 3)
  let ε' : ℝ := min ε 1
  let C' : ℝ := max C 4
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hε' : 0 < ε' := lt_min hε zero_lt_one
  have hC' : 0 < C' := lt_of_lt_of_le hC (le_max_left C 4)
  refine ⟨C', c', ε', hC', hc', hε', fun p hp hp3 E hfree => ?_⟩
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hlog1 : (1 : ℝ) ≤ Real.log (p : ℝ) := by
    have hp3R : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hexp : Real.exp 1 < (p : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact ((Real.lt_log_iff_exp_lt hppos).mpr hexp).le
  by_cases hp5 : 5 ≤ p
  · let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
    have hvn := hVN p hp5 E hfree
    obtain ⟨ξ, hP⟩ := hPar p f hf
    have hE := hEn p f ξ hf
    have hcomb : ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 *
        ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      calc ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8
          ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 * _ := hvn
        _ ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) * _) := mul_le_mul_of_nonneg_left hP (by positivity)
        _ = (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * _ := by ring
    have hbd := hstep p hp5 E hfree ⟨ξ, hcomb, hE⟩
    have hrpow : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) ^ ε :=
      Real.rpow_le_rpow_of_exponent_le hlog1 (min_le_left ε 1)
    have hexp : Real.exp (-c * Real.log (p : ℝ) ^ ε) ≤ Real.exp (-c' * Real.log (p : ℝ) ^ ε') := by
      apply Real.exp_le_exp.mpr
      have h1 : c' * Real.log (p : ℝ) ^ ε' ≤ c * Real.log (p : ℝ) ^ ε' :=
        mul_le_mul_of_nonneg_right (min_le_left c (1 / 3)) (Real.rpow_nonneg (by linarith) _)
      have h2 : c * Real.log (p : ℝ) ^ ε' ≤ c * Real.log (p : ℝ) ^ ε :=
        mul_le_mul_of_nonneg_left hrpow hc.le
      linarith
    calc (E.card : ℝ) ≤ C * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := hbd
      _ ≤ C' * (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) := by gcongr; exact le_max_left C 4
      _ ≤ C' * (p : ℝ) * Real.exp (-c' * Real.log (p : ℝ) ^ ε') := by gcongr
  · have hcard : (E.card : ℝ) ≤ (p : ℝ) := by
      have hle : E.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ E
      rw [ZMod.card] at hle; exact_mod_cast hle
    have hp4 : (p : ℝ) ≤ 4 := by exact_mod_cast (show p ≤ 4 by omega)
    have hlog3 : Real.log (p : ℝ) ≤ 3 := by linarith [Real.log_le_sub_one_of_pos hppos]
    have hrpow : Real.log (p : ℝ) ^ ε' ≤ Real.log (p : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hlog1 (min_le_right ε 1)
    have harg : c' * Real.log (p : ℝ) ^ ε' ≤ 1 := by
      have : c' ≤ 1 / 3 := min_le_right c (1 / 3)
      have : 0 ≤ Real.log (p : ℝ) ^ ε' := Real.rpow_nonneg (by linarith) _
      nlinarith
    have hexp_ge : (1 / 3 : ℝ) ≤ Real.exp (-c' * Real.log (p : ℝ) ^ ε') := by
      have h1 : Real.exp (-(1 : ℝ)) ≤ Real.exp (-c' * Real.log (p : ℝ) ^ ε') :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (1 : ℝ) ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have hinv : (1 / 3 : ℝ) ≤ Real.exp (-(1 : ℝ)) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos _) h2
      linarith
    have hC4 : (4 : ℝ) ≤ C' := le_max_right C 4
    have hprod : 1 ≤ C' * Real.exp (-c' * Real.log (p : ℝ) ^ ε') := by nlinarith
    calc (E.card : ℝ) ≤ (p : ℝ) := hcard
      _ = (p : ℝ) * 1 := (mul_one _).symm
      _ ≤ (p : ℝ) * (C' * Real.exp (-c' * Real.log (p : ℝ) ^ ε')) := mul_le_mul_of_nonneg_left hprod hppos.le
      _ = C' * (p : ℝ) * Real.exp (-c' * Real.log (p : ℝ) ^ ε') := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R1_H1_R3
