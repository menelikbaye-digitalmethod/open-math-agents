import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2
import Mathlib

/-!
# Unconditional Bertrand Embedding and Gowers U^3 Spectral Energy for 3-AP-Free Covers of 4-AP-Free Sets

Decomposes `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2` (covering dense
4-AP-free sets with `q` 3-AP-free subsets satisfying `q^2 * |S| ≤ D^3 * N`) via the unconditional
polynomial Gowers (1998) harmonic-analysis pipeline:
- `H1`: Bertrand prime wraparound-free cyclic embedding of 4-AP-free `S ⊆ Icc 1 N` into `ZMod p`.
- `H2`: Unconditional Generalized von Neumann `U^3` 4-AP counting bound on `ZMod p` (`p ≥ 5` prime).
- `H3`: Unconditional Gowers (1998) `U^3` Parseval derivative-spectrum and additive-quadruple energy bound.
- `H4`: 3-AP-free covering construction from `(p, ξ)` satisfying the polynomial `U^3` counting and energy bounds.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2

open Filter Real Finset
open scoped Classical

/-- Bertrand prime wraparound-free cyclic embedding of 4-AP-free `S ⊆ Icc 1 N` into `ZMod p`. -/
def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 N →
    (S : Set ℕ).IsAPOfLengthFree 4 →
    ∃ p : ℕ, p.Prime ∧ 2 * N < p ∧ p ≤ 4 * N ∧
      (S.image (fun x : ℕ => (x : ZMod p))).card = S.card ∧
      ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 →
        a + (i : ZMod p) * d ∈ S.image (fun x : ℕ => (x : ZMod p))

/-- Unconditional Generalized von Neumann `U^3` 4-AP counting inequality on `ZMod p` (`p ≥ 5` prime). -/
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

/-- Unconditional Gowers (1998) `U^3` Parseval spectrum and additive-quadruple energy inequality. -/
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

/-- 3-AP-free cover construction from Bertrand embedding and Gowers `U^3` spectral energy. -/
def H4 : Prop :=
  ∃ D : ℝ, 2 ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ,
    S ⊆ Finset.Icc 1 N → (S : Set ℕ).IsAPOfLengthFree 4 → N < S.card ^ 2 →
    N ^ 2 < ((S.powersetCard 3).filter (fun A => ∃ a d : ℕ, 0 < d ∧ A = {a, a + d, a + 2 * d})).card * S.card ^ 2 →
    (∃ (p : ℕ) (_ : Fact p.Prime) (ξ : ZMod p → ZMod p),
      2 * N < p ∧ p ≤ 4 * N ∧
      let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let Spec : ℝ := ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2
      E.card = S.card ∧
      ((E.card : ℝ) - α ^ 4 * (p : ℝ) ^ 2) ^ 8 ≤ (3 : ℝ) ^ 8 * (p : ℝ) ^ 13 * Spec ∧
      Spec ^ 4 ≤ (p : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
    ∃ (q : ℕ) (B : Fin q → Finset ℕ), S ⊆ Finset.univ.biUnion B ∧
      (∀ i, B i ⊆ Finset.Icc 1 N ∧ ((B i : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3) ∧
      (q : ℝ) ^ 2 * S.card ≤ D ^ 3 * N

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

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2.H2 := by
  intro hEmbed hVN hGowers hCore
  obtain ⟨D, hD, hEv⟩ := hCore
  refine ⟨D, hD, ?_⟩
  filter_upwards [hEv, eventually_ge_atTop (3 : ℕ)] with N hN hN3 S hS hfree hcard htri
  obtain ⟨p, hp, hp2N, hp4N, hEcard, hEfree⟩ := hEmbed N (by omega) S hS hfree
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let E : Finset (ZMod p) := S.image (fun x : ℕ => (x : ZMod p))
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
  exact hN S hS hfree hcard htri ⟨p, ⟨hp⟩, ξ, hp2N, hp4N, hEcard, hcomb, hEn⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R2
