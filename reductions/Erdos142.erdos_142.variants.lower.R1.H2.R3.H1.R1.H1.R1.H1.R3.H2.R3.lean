import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3
import Mathlib

/-!
# Subadditivity and Unconditional U^3 Spectral Energy for Dyadic r(k, 2^m)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R3

open Filter Real Finset Erdos142
open scoped Classical

def H1 : Prop :=
  (∀ m n : ℕ, Erdos142.r 4 (m + n) ≤ Erdos142.r 4 m + Erdos142.r 4 n) ∧
  (∀ N : ℕ, 2 ≤ N → ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
    ∃ E : Finset (ZMod p), E.card = Erdos142.r 4 N ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E)

def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ E : Finset (ZMod p),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤
      (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 *
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

def H3 : Prop :=
  ∀ (p : ℕ) [NeZero p] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p,
      (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
      (∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) ^ 4 ≤
      (p : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)

def H4 : Prop :=
  (∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ((∀ a b : ℕ, Erdos142.r 4 (a + b) ≤ Erdos142.r 4 a + Erdos142.r 4 b) →
    ∀ m : ℕ, 1 ≤ m →
      (∃ (p : ℕ) (_ : Fact p.Prime) (E : Finset (ZMod p)) (ξ : ZMod p → ZMod p),
      2 * (2 ^ m) < p ∧ p ≤ 4 * (2 ^ m) ∧ E.card = Erdos142.r 4 (2 ^ m) ∧
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Sp : ℝ := ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Sp ∧
      Sp ^ 4 ≤ (p : ℝ) ^ 9 *
        ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      (r 4 (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε))) ∧
  (∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ m : ℕ, 1 ≤ m → (r k (2 ^ m) : ℝ) ≤ C * (2 : ℝ) ^ m * exp (-c * (m : ℝ) ^ ε))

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3.H2 := by
  intro hSub hVN hGowers hCore
  obtain ⟨⟨C, c, ε, hC, hc, hε, h4⟩, h5⟩ := hCore
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · refine ⟨C, c, ε, hC, hc, hε, fun m hm => ?_⟩
    have h2m : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    obtain ⟨p, hp, hp2N, hp4N, E, hEcard, hEfree⟩ := hSub.2 (2 ^ m) h2m
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    have hf : ∀ x : ZMod p, |f x| ≤ 1 := fun x => balanced_abs_le_one p E x
    have hvn := hVN p (by omega) E hEfree
    obtain ⟨ξ, hPar, hEn⟩ := hGowers p f hf
    have hcomb : ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 *
        ∑ h : ZMod p, ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
      calc ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8
          ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 * _ := hvn
        _ ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 12 * ((p : ℝ) * _) :=
            mul_le_mul_of_nonneg_left hPar (by positivity)
        _ = (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * _ := by ring
    exact h4 hSub.1 m hm ⟨p, ⟨hp⟩, E, ξ, hp2N, hp4N, hEcard, hcomb, hEn⟩
  · exact h5 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3_H2_R3
