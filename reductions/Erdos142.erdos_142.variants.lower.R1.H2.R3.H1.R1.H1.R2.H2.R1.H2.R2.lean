import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1
import Mathlib

/-!
# Subadditivity, Maximizer Embedding, and Gowers U^4 Spectral Energy for r_k(N) with 1/D Exponent
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R2

open Filter Real Finset Erdos142

def H1 : Prop :=
  (∀ m n : ℕ, Erdos142.r 5 (m + n) ≤ Erdos142.r 5 m + Erdos142.r 5 n) ∧
  (∀ N : ℕ, 2 ≤ N → ∃ p : ℕ, p.Prime ∧ 3 * N < p ∧ p ≤ 6 * N ∧
    ∃ E : Finset (ZMod p), E.card = Erdos142.r 5 N ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E)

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
  ((∀ m n : ℕ, r 5 (m + n) ≤ r 5 m + r 5 n) →
    ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
      (∃ (p : ℕ) (_ : Fact p.Prime) (E : Finset (ZMod p)) (ξ : ZMod p → ZMod p → ZMod p),
      3 * N < p ∧ p ≤ 6 * N ∧ E.card = Erdos142.r 5 N ∧
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Sp : ℝ := ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      ((E.card : ℝ) - α ^ 5 * (p : ℝ) ^ 2) ^ 16 ≤ (4 : ℝ) ^ 16 * (p : ℝ) ^ 28 * Sp ∧
      Sp ^ 4 ≤ (p : ℝ) ^ 12 * ∑ h₁ : ZMod p,
        ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ)) → (r 5 N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ (1 / (D : ℝ)))) ∧
  (∀ k : ℕ, 6 ≤ k → ∃ (C c : ℝ) (D : ℕ), 0 < C ∧ 0 < c ∧ 0 < D ∧ ∀ N : ℕ, 2 ≤ N →
    (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ (1 / (D : ℝ))))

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1.H2 := by
  intro hSubMax hVN hGowers hCore k hk
  obtain ⟨hSub, hMax⟩ := hSubMax
  obtain ⟨h5, h6⟩ := hCore
  rcases eq_or_lt_of_le hk with rfl | hk6
  · obtain ⟨C, c, D, hC, hc, hD, hStep⟩ := h5 hSub
    refine ⟨C, c, D, hC, hc, hD, fun N hN2 => ?_⟩
    obtain ⟨p, hp, hp3, hp6, E, hEcard, hEfree⟩ := hMax N hN2
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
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
    exact hStep N hN2 ⟨p, ⟨hp⟩, E, ξ, hp3, hp6, hEcard, hcomb, hEn⟩
  · exact h6 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R1_H2_R2
