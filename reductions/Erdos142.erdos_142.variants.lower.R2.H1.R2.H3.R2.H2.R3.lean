import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.ZMod.Basic
import Mathlib

/-!
# Gowers inverse reduction (TestD3R2H1R2H3R2H2R3)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3

open Filter Real Finset Erdos142
open scoped BigOperators

/-- Gowers `U^4` non-uniformity of 5-AP-free subsets of `ZMod p`. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))

/-- Gowers `U^5` non-uniformity of 6-AP-free subsets of `ZMod p`. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (p : ℝ) →
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅)

/-- Super-polylogarithmic 5-AP from `U^4`, 6-AP from `U^5`, and `k ≥ 7` cyclic `(log p)^5` bound. -/
def H3 : Prop :=
(  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) ∧
(  ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) ∧
(  ∀ k : ℕ, 7 ≤ k → ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
    ∀ E : Finset (ZMod p),
      (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → a + (i : ZMod p) * d ∈ E) →
      (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5)

lemma balanced_abs_le_one {p : ℕ} [Fact p.Prime] (S : Finset (ZMod p)) (x : ZMod p) :
    |(if x ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / (p : ℝ)| ≤ 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ (S.card : ℝ) / (p : ℝ) := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : (S.card : ℝ) / (p : ℝ) ≤ 1 := by
    rw [div_le_one hp_pos]
    exact_mod_cast (Finset.card_le_univ S).trans_eq (ZMod.card p)
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

lemma log_pow5_vs_superpolylog {A c : ℝ} (hA : 1 < A) (hc : 0 < c) (m : ℕ) :
    ∀ᶠ p : ℕ in atTop,
      2 < (p : ℝ) ∧
      (p : ℝ) * Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < (p : ℝ) / Real.log (p : ℝ) ^ 5 ∧
      2 ≤ (1 / Real.log (p : ℝ) ^ 5) ^ m * (p : ℝ) := by
  have hlog_top : Tendsto (fun p : ℕ => Real.log (p : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog_top : Tendsto (fun p : ℕ => Real.log (Real.log (p : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog_top
  have h1 : ∀ᶠ p : ℕ in atTop, 5 * Real.log (Real.log (p : ℝ)) < c * Real.log (Real.log (p : ℝ)) ^ A := by
    have hpow : Tendsto (fun t : ℝ => t ^ (A - 1)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have hev : ∀ᶠ t : ℝ in atTop, 1 < t ∧ 5 / c < t ^ (A - 1) :=
      (eventually_gt_atTop (1 : ℝ)).and (hpow.eventually_gt_atTop (5 / c))
    filter_upwards [hloglog_top.eventually hev] with p ⟨ht1, hgt⟩
    have ht0 : 0 < Real.log (Real.log (p : ℝ)) := by linarith
    have hmul : 5 < c * Real.log (Real.log (p : ℝ)) ^ (A - 1) := by
      have := mul_lt_mul_of_pos_left hgt hc
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    have hmul2 := mul_lt_mul_of_pos_right hmul ht0
    have hpow_eq : Real.log (Real.log (p : ℝ)) ^ (A - 1) * Real.log (Real.log (p : ℝ)) =
        Real.log (Real.log (p : ℝ)) ^ A := by
      conv_lhs => rhs; rw [← Real.rpow_one (Real.log (Real.log (p : ℝ)))]
      rw [← Real.rpow_add ht0]; congr 1; ring
    linarith [show c * Real.log (Real.log (p : ℝ)) ^ (A - 1) * Real.log (Real.log (p : ℝ)) =
      c * Real.log (Real.log (p : ℝ)) ^ A by rw [mul_assoc, hpow_eq]]
  have h2 : ∀ᶠ p : ℕ in atTop, 2 * Real.log (p : ℝ) ^ (5 * m) ≤ (p : ℝ) := by
    have hlim := Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 (5 * m) one_ne_zero
    have hev := (hlim.comp tendsto_natCast_atTop_atTop).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
    filter_upwards [hev, eventually_gt_atTop 2] with p hp hpgt
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    simp only [Function.comp_apply, one_mul, add_zero] at hp
    have := (div_lt_iff₀ hp_pos).mp hp
    linarith
  filter_upwards [h1, h2, eventually_gt_atTop 16] with p h1p h2p hp16
  have hp_gt2 : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (show 2 < p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  refine ⟨hp_gt2, ?_, ?_⟩
  · have h5eq : Real.exp (-(5 * Real.log (Real.log (p : ℝ)))) = 1 / Real.log (p : ℝ) ^ 5 := by
      rw [Real.exp_neg, show (5 : ℝ) * Real.log (Real.log (p : ℝ)) = ((5 : ℕ) : ℝ) * Real.log (Real.log (p : ℝ)) by norm_num,
        Real.exp_nat_mul, Real.exp_log hlogp_pos, one_div]
    have hexp_lt : Real.exp (-c * Real.log (Real.log (p : ℝ)) ^ A) < 1 / Real.log (p : ℝ) ^ 5 := by
      rw [← h5eq]; apply Real.exp_lt_exp.mpr; linarith
    have hmul := mul_lt_mul_of_pos_left hexp_lt hp_pos
    rwa [mul_one_div] at hmul
  · have hpow_eq : (1 / Real.log (p : ℝ) ^ 5) ^ m = 1 / Real.log (p : ℝ) ^ (5 * m) := by
      rw [one_div_pow, ← pow_mul]
    rw [hpow_eq, one_div, inv_mul_eq_div, le_div_iff₀ (pow_pos hlogp_pos (5 * m))]
    exact h2p

lemma cyclic_5_bound_of_u4
    (hvn :   ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    2 ≤ α ^ 4 * (p : ℝ) →
    (p : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ x : ZMod p,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))))
    (hinv :   ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 5 * (α ^ 5 / 10) ^ 16 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄))) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod q) * d ∈ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 5 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by
  obtain ⟨A, c, hA1, hc, hP⟩ := hinv
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hP, log_pow5_vs_superpolylog hA1 hc 4] with p hp_inv ⟨hp2, hlt, hdens⟩ hp_prime E hfree
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hgt
  push Not at hgt
  rw [one_mul] at hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_gt : 1 / Real.log (p : ℝ) ^ 5 < α := by
    dsimp only [α]; rw [div_lt_div_iff₀ (pow_pos hlogp_pos 5) hp_pos]; rw [one_mul]
    have := (div_lt_iff₀ (pow_pos hlogp_pos 5)).mp hgt; linarith
  have hα4 : (1 / Real.log (p : ℝ) ^ 5) ^ 4 ≤ α ^ 4 :=
    pow_le_pow_left₀ (div_nonneg zero_le_one (pow_nonneg hlogp_pos.le 5)) hα_gt.le 4
  have hdense : 2 ≤ α ^ 4 * (p : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα4 hp_pos.le)
  exact hfree (hp_inv E (hlt.trans hgt) (hvn p E hfree hdense))

lemma cyclic_6_bound_of_u5
    (hvn :   ∀ (p : ℕ) [Fact p.Prime] (E : Finset (ZMod p)),
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    2 ≤ α ^ 5 * (p : ℝ) →
    (p : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅))
    (hinv :   ∃ A c : ℝ, 1 < A ∧ 0 < c ∧ ∀ᶠ q : ℕ in atTop, ∀ [Fact q.Prime],
    ∀ E : Finset (ZMod q),
      let α : ℝ := (E.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
      let g1 : ZMod q → ZMod q → ℝ := fun h₁ x => f x * f (x + h₁)
      let g2 : ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
      let g3 : ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
      let g4 : ZMod q → ZMod q → ZMod q → ZMod q → ZMod q → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
      (q : ℝ) * exp (-c * log (log (q : ℝ)) ^ A) < (E.card : ℝ) →
      (q : ℝ) ^ 6 * (α ^ 6 / 12) ^ 32 ≤
        ∑ h₁ : ZMod q, ∑ h₂ : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ h₅ : ZMod q, ∑ x : ZMod q,
          g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) →
      ∃ a d : ZMod q, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod q) * d ∈ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ E : Finset (ZMod p),
        (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 6 → a + (i : ZMod p) * d ∈ E) →
        (E.card : ℝ) ≤ C * (p : ℝ) / Real.log (p : ℝ) ^ 5 := by
  obtain ⟨A, c, hA1, hc, hP⟩ := hinv
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [hP, log_pow5_vs_superpolylog hA1 hc 5] with p hp_inv ⟨hp2, hlt, hdens⟩ hp_prime E hfree
  have : Fact p.Prime := ⟨hp_prime⟩
  by_contra hgt
  push Not at hgt
  rw [one_mul] at hgt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hlogp_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  set α : ℝ := (E.card : ℝ) / (p : ℝ)
  have hα_gt : 1 / Real.log (p : ℝ) ^ 5 < α := by
    dsimp only [α]; rw [div_lt_div_iff₀ (pow_pos hlogp_pos 5) hp_pos]; rw [one_mul]
    have := (div_lt_iff₀ (pow_pos hlogp_pos 5)).mp hgt; linarith
  have hα5 : (1 / Real.log (p : ℝ) ^ 5) ^ 5 ≤ α ^ 5 :=
    pow_le_pow_left₀ (div_nonneg zero_le_one (pow_nonneg hlogp_pos.le 5)) hα_gt.le 5
  have hdense : 2 ≤ α ^ 5 * (p : ℝ) :=
    hdens.trans (mul_le_mul_of_nonneg_right hα5 hp_pos.le)
  exact hfree (hp_inv E (hlt.trans hgt) (hvn p E hfree hdense))

theorem main : H1 → H2 → H3 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2.H2 := by
  intro hvn4 hvn5 ⟨h5, h6, hhi⟩ k hk
  by_cases hk5 : k = 5
  · subst hk5; exact cyclic_5_bound_of_u4 hvn4 h5
  · by_cases hk6 : k = 6
    · subst hk6; exact cyclic_6_bound_of_u5 hvn5 h6
    · exact hhi k (by omega)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R2_H3_R2_H2_R3
