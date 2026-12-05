import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1
import Mathlib

/-!
# Additive Energy and Unconditional U^3 Spectral Energy for Dyadic Regular 4-AP Extraction
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R2

open Filter Real Finset Erdos142
open scoped Classical

def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ A : Finset ℕ, A ⊆ Finset.range N →
    (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
    A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ∧
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (A.image (fun x : ℕ => (x : ZMod p))).card = A.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ A.image (fun x : ℕ => (x : ZMod p))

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
  (∃ D : ℕ, 0 < D ∧ ∀ i n : ℕ, ((i : ℝ) + 2) ^ D ≤ log (n : ℝ) →
    ∀ B : Finset ℕ, B ⊆ range n → n ≤ 2 ^ i * B.card →
      (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Icc t (t + M)).card ≤ 2 * M) →
      B.card ^ 4 ≤ ((B ×ˢ B).image (fun p => p.1 + p.2)).card *
        (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card →
      (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p),
      2 * n < p ∧ p ≤ 4 * n ∧
      let E := B.image (fun x : ℕ => (x : ZMod p))
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Sp : ℝ := ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      E.card = B.card ∧
      ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Sp ∧
      Sp ^ 4 ≤ (p : ℝ) ^ 9 *
        ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin 4, a + j.val * d ∈ B) ∧
  (∀ k : ℕ, 5 ≤ k → ∃ D : ℕ, ∀ i n : ℕ, ((i : ℝ) + 2) ^ D ≤ log (n : ℝ) →
    ∀ B : Finset ℕ, B ⊆ range n → n ≤ 2 ^ i * B.card →
      (∀ t M : ℕ, n ≤ 2 * 2 ^ i * M → 2 ^ i * (B ∩ Icc t (t + M)).card ≤ 2 * M) →
      ∃ a d : ℕ, 0 < d ∧ ∀ j : Fin k, a + j.val * d ∈ B)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1.H1 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨⟨D, hD, h4⟩, h5⟩ := hCore
  intro k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · refine ⟨D, fun i n hlog B hB hcard hreg => ?_⟩
    by_contra hno
    have hn2 : 2 ≤ n := by
      have hpow2 : (2 : ℝ) ≤ ((i : ℝ) + 2) ^ D := by
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
          _ ≤ (2 : ℝ) ^ D := pow_le_pow_right₀ (by norm_num) hD
          _ ≤ ((i : ℝ) + 2) ^ D := pow_le_pow_left₀ (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) i]) D
      have hlog2 : (2 : ℝ) ≤ Real.log (n : ℝ) := le_trans hpow2 hlog
      by_contra hlt
      have hlogle : Real.log (n : ℝ) ≤ 0 := by
        rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hpos
        · have : n = 0 := by omega
          subst this; simp
        · have hn1 : n = 1 := by omega
          subst hn1; simp
      linarith
    obtain ⟨hCS, p, hp, hp2n, hp4n, hEcard, hEfree⟩ := hEmbed n hn2 B hB hno
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    let E : Finset (ZMod p) := B.image (fun x : ℕ => (x : ZMod p))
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
    exact hno (h4 i n hlog B hB hcard hreg hCS ⟨p, ⟨hp⟩, ξ, hp2n, hp4n, hEcard, hcomb, hEn⟩)
  · exact h5 k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H2_R1_H1_R2
