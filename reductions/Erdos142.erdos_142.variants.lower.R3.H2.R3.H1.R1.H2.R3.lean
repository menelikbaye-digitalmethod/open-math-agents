import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers U^3 + Parseval + additive-quadruple energy reduction (TestD3R3H2R3H1R1H2R3)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R3

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Gowers `U^3` non-uniformity of 4-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 3 * (p : ℝ) →
    (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)

/-- Gowers `U^3` Parseval derivative-spectrum extraction on `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    ∃ ξ : ZMod p → ZMod p,
      ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2

/-- Gowers Cauchy-Schwarz additive-quadruple energy of the derivative spectrum `ξ`. -/
def H3 : Prop :=
  ∃ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ ∧
    ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (α : ℝ),
      (∀ x, |f x| ≤ 1) → 0 < α →
      ∀ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
        c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
              ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℕ) : ℝ)

/-- 4-AP existence at `δ / log p` density from `U^3` non-uniformity and Parseval additive-quadruple energy. -/
def H4 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ → ∀ δ : ℝ, 0 < δ → ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      δ * (p : ℝ) / Real.log (p : ℝ) < (E.card : ℝ) →
      (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 ≤
        ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) →
      (∃ ξ : ZMod p → ZMod p,
        (p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8 ≤
          ∑ h : ZMod p,
            ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 ∧
        c₁ * α ^ K₁ * (p : ℝ) ^ 3 ≤
          ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ)) →
      ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a + (i : ZMod p) * d ∈ E


lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma log_cube_dense {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p : ℕ in Filter.atTop,
      2 < p ∧ 2 ≤ (δ / Real.log (p : ℝ)) ^ 3 * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog_top.eventually_ge_atTop (max 1 (48 / δ ^ 3)), eventually_gt_atTop 16] with p hlog hp16
  refine ⟨by omega, ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlog1 : 1 ≤ Real.log (p : ℝ) := le_trans (le_max_left _ _) hlog
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith
  have hfac : Real.log (p : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp (Real.log (p : ℝ)) :=
    Real.pow_div_factorial_le_exp (Real.log (p : ℝ)) hlog_pos.le 4
  rw [Real.exp_log hp_pos] at hfac
  have hfac24 : Real.log (p : ℝ) ^ 4 ≤ 24 * (p : ℝ) := by
    norm_num [Nat.factorial] at hfac; linarith
  have h48 : 48 / δ ^ 3 ≤ Real.log (p : ℝ) := le_trans (le_max_right _ _) hlog
  have h48' : 48 ≤ δ ^ 3 * Real.log (p : ℝ) := by
    have h1 := (div_le_iff₀ (pow_pos hδ 3)).mp h48; linarith
  have h2cube : 2 * Real.log (p : ℝ) ^ 3 ≤ δ ^ 3 * (p : ℝ) := by
    have h1 : 48 * Real.log (p : ℝ) ^ 3 ≤ δ ^ 3 * Real.log (p : ℝ) ^ 4 := by
      have hmul := mul_le_mul_of_nonneg_right h48' (pow_nonneg hlog_pos.le 3)
      have hpow : δ ^ 3 * Real.log (p : ℝ) * Real.log (p : ℝ) ^ 3 = δ ^ 3 * Real.log (p : ℝ) ^ 4 := by ring
      linarith
    have h2 : δ ^ 3 * Real.log (p : ℝ) ^ 4 ≤ δ ^ 3 * (24 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_left hfac24 (pow_nonneg hδ.le 3)
    linarith
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog_pos 3)]
  linarith


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1.H2 := by
  intro hvn hpars henergy hinv δ hδ
  obtain ⟨c₁, K₁, hc₁, hEn⟩ := henergy
  filter_upwards [hinv c₁ K₁ hc₁ δ hδ, log_cube_dense hδ] with p hp ⟨hp2, hdens⟩ hp_prime E α f hdense _
  by_contra hfree
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hα_gt : δ / Real.log (p : ℝ) < α := by
    dsimp only [α]
    rw [lt_div_iff₀ hp_pos]
    have hmul : δ / Real.log (p : ℝ) * (p : ℝ) = δ * (p : ℝ) / Real.log (p : ℝ) := by ring
    linarith
  have hα_pos : 0 < α := lt_trans (div_pos hδ hlogp_pos) hα_gt
  have hα3 : (δ / Real.log (p : ℝ)) ^ 3 ≤ α ^ 3 :=
    pow_le_pow_left₀ (div_pos hδ hlogp_pos).le hα_gt.le 3
  have hd2 : 2 ≤ α ^ 3 * (p : ℝ) := hdens.trans (mul_le_mul_of_nonneg_right hα3 hp_pos.le)
  have hu3 := hvn p E hfree hd2
  obtain ⟨ξ', hξ'⟩ := hpars p f (balanced_abs_le_one E)
  have hmul : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) ≤
      (p : ℝ) * ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ' h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
    have hpow : (p : ℝ) * ((p : ℝ) ^ 3 * (α ^ 4 / 8) ^ 8) = (p : ℝ) ^ 4 * (α ^ 4 / 8) ^ 8 := by ring
    rw [hpow]; exact hu3.trans hξ'
  have hcorr := le_of_mul_le_mul_left hmul hp_pos
  have he := hEn p f α (balanced_abs_le_one E) hα_pos ξ' hcorr
  exact hfree (hp E hdense hu3 ⟨ξ', hcorr, he⟩)

end OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R3
