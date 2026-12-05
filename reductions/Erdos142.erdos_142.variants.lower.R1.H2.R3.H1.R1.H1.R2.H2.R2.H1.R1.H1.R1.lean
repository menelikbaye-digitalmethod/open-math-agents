import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1
import Mathlib

/-!
# Tao-Vu Energy, Bertrand Embedding, and Gowers U^3 Spectral Energy for Quadratic Phase Correlation
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1

open Filter Real Finset Erdos142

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
  ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧ ∀ (N : ℕ) (A : Finset ℕ),
    A ⊆ range N → 0 < A.card →
    let L := 2 + log ((N : ℝ) / A.card)
    C * L ^ B ≤ log N → (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin 4, a + i.val * d ∈ A) →
    A.card ^ 4 ≤ ((A ×ˢ A).image (fun p => p.1 + p.2)).card *
      (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card →
    (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p),
      2 * N < p ∧ p ≤ 4 * N ∧
      let E := A.image (fun x : ℕ => (x : ZMod p))
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Sp : ℝ := ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      E.card = A.card ∧
      ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Sp ∧
      Sp ^ 4 ≤ (p : ℝ) ^ 9 *
        ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
    let α := (A.card : ℝ) / N; let η := c / L ^ q
    let f := fun x : ℕ => (if x ∈ A then (1 : ℝ) else 0) - α
    ∃ (θ φ : ℝ), let ψ := fun x : ℕ => Complex.exp (2 * Real.pi * Complex.I * ((θ * (x : ℝ) ^ 2 + φ * x : ℝ) : ℂ))
      3 * η * A.card < ‖∑ x ∈ range N, (f x : ℂ) * ψ x‖ ∧
      ∃ (m : ℕ) (p : ℕ → Option (Fin m)) (z : Option (Fin m) → ℂ),
        (∀ i, ‖z i‖ ≤ 1) ∧ 2 * (((range N).filter (fun x => p x = none)).card : ℝ) + ∑ x ∈ range N, ‖ψ x - z (p x)‖ ≤ η * A.card ∧
        ∀ i : Fin m, ∃ a d l : ℕ, 0 < d ∧ 0 < l ∧ a + (l - 1) * d < N ∧
          log (N : ℝ) - C * L ^ B ≤ log l ∧ (range N).filter (fun x => p x = some i) = (range l).image (fun j => a + j * d)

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨C, c, B, q, hC, hc, hc1, hB, hStep⟩ := hCore
  refine ⟨C, c, B, q, hC, hc, hc1, hB, fun N A hA hApos hlog hfree => ?_⟩
  have hN2 : 2 ≤ N := by
    have hcard_le : (A.card : ℝ) ≤ (N : ℝ) := by
      have := Finset.card_le_card hA; rw [Finset.card_range] at this; exact_mod_cast this
    have hAposR : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hApos
    have hlog0 : 0 ≤ Real.log ((N : ℝ) / (A.card : ℝ)) := Real.log_nonneg ((one_le_div hAposR).mpr hcard_le)
    have hpow2 : (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B := by
      calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℕ) := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ B := pow_le_pow_right₀ (by norm_num) hB
        _ ≤ (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B := pow_le_pow_left₀ (by norm_num) (by linarith) B
    have hlogN2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by nlinarith
    by_contra hlt
    rcases (by omega : N = 0 ∨ N = 1) with rfl | rfl <;> simp at hlogN2 <;> linarith
  obtain ⟨hCS, p, hp, hp2N, hp4N, hEcard, hEfree⟩ := hEmbed N hN2 A hA hfree
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := A.image (fun x : ℕ => (x : ZMod p))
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
  exact hStep N A hA hApos hlog hfree hCS ⟨p, ⟨hp⟩, ξ, hp2N, hp4N, hEcard, hcomb, hEn⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1_H1_R1
