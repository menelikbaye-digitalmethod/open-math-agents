import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers U^3 + Parseval + additive-quadruple energy reduction (TestD4R1H2R3H1R3H1R1H2R3)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R3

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

/-- 4-AP existence at stretched-exponential density from `U^3` non-uniformity and Parseval additive-quadruple energy. -/
def H4 : Prop :=
  ∀ (c₁ : ℝ) (K₁ : ℕ), 0 < c₁ → ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ε < 1 ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime],
    ∀ E : Finset (ZMod p),
      let α : ℝ := (E.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (p : ℝ) * Real.exp (-c * Real.log (p : ℝ) ^ ε) < (E.card : ℝ) →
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

lemma exp_stretched_dense {ε c : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      (2 : ℝ) < (p : ℝ) ∧ 2 ≤ Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow_top : Tendsto (fun p : ℕ => Real.log (p : ℝ) ^ (1 - ε)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : (0 : ℝ) < 1 - ε)).comp hlog_top
  let K : ℝ := (m : ℝ) * c
  filter_upwards [hpow_top.eventually_ge_atTop (2 * K),
    hlog_top.eventually_ge_atTop (max 2 (2 * Real.log 2)), eventually_gt_atTop 16] with p hpow hlog hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (p : ℝ) := by linarith [le_max_left 2 (2 * Real.log 2)]
  refine ⟨hp_gt2, ?_⟩
  have hsplit : Real.log (p : ℝ) ^ ε * Real.log (p : ℝ) ^ (1 - ε) = Real.log (p : ℝ) := by
    rw [← Real.rpow_add hlog_pos]
    have : ε + (1 - ε) = 1 := by ring
    rw [this, Real.rpow_one]
  have h1_le : K * Real.log (p : ℝ) ^ ε ≤ (1 / 2) * Real.log (p : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hlog_pos.le ε)
    linarith
  have h2_le : Real.log 2 ≤ (1 / 2) * Real.log (p : ℝ) := by
    have := le_trans (le_max_right 2 (2 * Real.log 2)) hlog; linarith
  have hsum : K * Real.log (p : ℝ) ^ ε + Real.log 2 ≤ Real.log (p : ℝ) := by linarith
  have hexp_le_p : Real.exp (K * Real.log (p : ℝ) ^ ε + Real.log 2) ≤ (p : ℝ) :=
    (Real.le_log_iff_exp_le hp_pos).mp hsum
  have h2mul : Real.exp (K * Real.log (p : ℝ) ^ ε + Real.log 2) = 2 * Real.exp (K * Real.log (p : ℝ) ^ ε) := by
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
  rw [h2mul] at hexp_le_p
  have hprod : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * Real.exp (K * Real.log (p : ℝ) ^ ε) = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    have : (m : ℝ) * (-c * Real.log (p : ℝ) ^ ε) + K * Real.log (p : ℝ) ^ ε = 0 := by dsimp only [K]; ring
    rw [this, Real.exp_zero]
  calc (2 : ℝ) = Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (2 * Real.exp (K * Real.log (p : ℝ) ^ ε)) := by
        have : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (2 * Real.exp (K * Real.log (p : ℝ) ^ ε)) =
            2 * (Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * Real.exp (K * Real.log (p : ℝ) ^ ε)) := by ring
        rw [this, hprod, mul_one]
    _ ≤ Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ m * (p : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_le_p (pow_nonneg (Real.exp_pos _).le m)


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1.H2 := by
  intro hvn hpars henergy hinv
  obtain ⟨c₁, K₁, hc₁, hEn⟩ := henergy
  obtain ⟨c, ε, hc, hε0, hε1, hP⟩ := hinv c₁ K₁ hc₁
  refine ⟨c, ε, hc, hε0, hε1, ?_⟩
  filter_upwards [hP, exp_stretched_dense hε0 hε1 hc 3] with p hp ⟨hp2, hdens⟩ hp_prime E α f hdense _
  by_contra hfree
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hα_gt : Real.exp (-c * Real.log (p : ℝ) ^ ε) < α := by
    dsimp only [α]; rw [lt_div_iff₀ hp_pos, mul_comm]; exact hdense
  have hα_pos : 0 < α := lt_trans (Real.exp_pos _) hα_gt
  have hα3 : Real.exp (-c * Real.log (p : ℝ) ^ ε) ^ 3 ≤ α ^ 3 :=
    pow_le_pow_left₀ (Real.exp_pos _).le hα_gt.le 3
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

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H1_R1_H2_R3
