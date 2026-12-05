import OMAStatements.S_oeis_a350249
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A Gaussian asymptotic for ternary square-weight sums

Source: https://oeis.org/A350249 (Vaclav Kotesovec).

Fourier inversion identifies the constant coefficient with the integral of
prod ((1 + 2 cos(k^2 t))/3). At scale n^(5/2), a fourth-order Taylor bound
and the exact fourth-power sum give the Gaussian exp(-u^2/15).

For uniform domination, quadratic phase differences reduce to a linear
trigonometric sum. An adaptive integer shift controls the small-frequency
tail, shift one controls the middle, and odd differences control the region
near pi. These estimates give an integrable Gaussian bound in the expanding
central interval and an exponentially small bound everywhere else.
Dominated convergence and the Gaussian integral give the exact stated constant.
-/

section

open scoped BigOperators Topology
open Filter MeasureTheory

namespace OEISA350249Proof

noncomputable def scale (n : ℕ) : ℝ := (n : ℝ)^2 * Real.sqrt n

noncomputable def tri (t : ℝ) : ℝ := (1 + 2 * Real.cos t) / 3

noncomputable def charProd (n : ℕ) (t : ℝ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, tri ((k : ℝ)^2 * t)

theorem continuous_tri : Continuous tri := by
  unfold tri
  fun_prop

theorem continuous_charProd (n : ℕ) : Continuous (charProd n) := by
  unfold charProd
  exact continuous_finset_prod _ (fun k _ => continuous_tri.comp (by fun_prop))

theorem norm_tri_le_one (t : ℝ) : ‖tri t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> unfold tri
  · linarith [Real.neg_one_le_cos t]
  · linarith [Real.cos_le_one t]

theorem norm_charProd_le_one (n : ℕ) (t : ℝ) : ‖charProd n t‖ ≤ 1 := by
  rw [charProd, norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun k _ => norm_tri_le_one _)

end OEISA350249Proof

end

section

open scoped BigOperators

namespace OEISA350249Proof

noncomputable def cosLoss (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (1 - Real.cos (((k : ℝ) + 1)^2 * t))

lemma cosLoss_nonneg (n : ℕ) (t : ℝ) : 0 ≤ cosLoss n t := by
  exact Finset.sum_nonneg (fun k _ => sub_nonneg.mpr (Real.cos_le_one _))

lemma cosLoss_eq_Icc (n : ℕ) (t : ℝ) :
    cosLoss n t = ∑ k ∈ Finset.Icc 1 n, (1 - Real.cos ((k : ℝ)^2 * t)) := by
  rw [cosLoss, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  apply Finset.sum_congr rfl
  intro k hk
  congr 3
  ring

lemma cosLoss_abs (n : ℕ) (t : ℝ) : cosLoss n |t| = cosLoss n t := by
  unfold cosLoss
  apply Finset.sum_congr rfl
  intro k hk
  congr 1
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
  · rw [abs_of_neg (lt_of_not_ge ht), mul_neg, Real.cos_neg]

lemma dom_cos_le_one_sub_sq_div_four {x : ℝ} (hx : |x| ≤ 1) :
    Real.cos x ≤ 1 - x ^ 2 / 4 := by
  have h := (abs_le.mp (Real.cos_bound hx)).2
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have ha4 : |x| ^ 4 = x ^ 4 := by
    calc
      _ = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = _ := by ring
  rw [ha4] at h
  have hx4 : x ^ 4 ≤ x ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)]
  nlinarith [sq_nonneg x]

lemma dom_cos_nonneg_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    0 ≤ Real.cos x := by
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [sq_abs x, abs_nonneg x]
  have h := Real.one_sub_sq_div_two_le_cos (x := x)
  linarith

lemma dom_abs_sin_ge_half {t : ℝ} (ht : |t| ≤ Real.pi / 2) :
    |t| / 2 ≤ |Real.sin t| := by
  have hc : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
    apply (le_div_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_le_four]
  have h := mul_le_mul_of_nonneg_right hc (abs_nonneg t)
  exact (by nlinarith : |t| / 2 ≤ 2 / Real.pi * |t|).trans
    (Real.mul_abs_le_abs_sin ht)

lemma dom_abs_sin_ge_cutoff {n : ℕ} {t : ℝ}
    (ht : |t| ≤ Real.pi) (ht0 : 8 / (n : ℝ) ≤ |t|)
    (htpi : 8 / (n : ℝ) ≤ Real.pi - |t|) :
    4 / (n : ℝ) ≤ |Real.sin t| := by
  have hdiv : 8 / (n : ℝ) = 2 * (4 / (n : ℝ)) := by ring
  rw [hdiv] at ht0 htpi
  by_cases hh : |t| ≤ Real.pi / 2
  · have h := dom_abs_sin_ge_half hh
    linarith
  · have hx : 0 ≤ Real.pi - |t| := by linarith
    have hx' : abs (Real.pi - |t|) ≤ Real.pi / 2 := by
      rw [abs_of_nonneg hx]
      linarith
    have h := dom_abs_sin_ge_half hx'
    rw [abs_of_nonneg hx, Real.sin_pi_sub,
      ← Real.abs_sin_eq_sin_abs_of_abs_le_pi ht, abs_abs] at h
    linarith

lemma norm_tri_le_exp (t : ℝ) :
    ‖tri t‖ ≤ Real.exp (-(2 / 9 : ℝ) * (1 - Real.cos t)) := by
  have hc0 := Real.neg_one_le_cos t
  have hc1 := Real.cos_le_one t
  have hs : (tri t)^2 ≤ 1 - (4 / 9 : ℝ) * (1 - Real.cos t) := by
    unfold tri
    nlinarith [mul_nonneg (sub_nonneg.mpr hc1) (by linarith : 0 ≤ Real.cos t + 1)]
  have he := Real.add_one_le_exp (-(4 / 9 : ℝ) * (1 - Real.cos t))
  have heq : Real.exp (-(4 / 9 : ℝ) * (1 - Real.cos t)) =
      (Real.exp (-(2 / 9 : ℝ) * (1 - Real.cos t)))^2 := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at he
  rw [Real.norm_eq_abs]
  have hsq := sq_abs (tri t)
  nlinarith [abs_nonneg (tri t), Real.exp_pos (-(2 / 9 : ℝ) * (1 - Real.cos t))]

lemma norm_charProd_le_exp_loss (n : ℕ) (t : ℝ) :
    ‖charProd n t‖ ≤ Real.exp (-(2 / 9 : ℝ) * cosLoss n t) := by
  rw [charProd, norm_prod]
  calc
    _ ≤ ∏ k ∈ Finset.Icc 1 n,
        Real.exp (-(2 / 9 : ℝ) * (1 - Real.cos ((k : ℝ)^2 * t))) := by
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun k _ => norm_tri_le_exp _)
    _ = _ := by
      rw [← Real.exp_sum, ← Finset.mul_sum, cosLoss_eq_Icc]

lemma dom_scale_sq (n : ℕ) : (scale n)^2 = (n : ℝ)^5 := by
  unfold scale
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

end OEISA350249Proof

end

section

open scoped BigOperators

namespace OEISA350249Proof

lemma cosLoss_block_lower {n m : ℕ} (hm : 1 ≤ m) (hmn : 2 * m ≤ n)
    {t : ℝ} (ht : (2 * (m : ℝ))^2 * |t| ≤ 1) :
    (m : ℝ)^5 * t^2 / 4 ≤ cosLoss n t := by
  have hsub : Finset.Icc (m + 1) (2 * m) ⊆ Finset.Icc 1 n := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hcard : (Finset.Icc (m + 1) (2 * m)).card = m := by
    rw [Nat.card_Icc]
    omega
  have hsum : (m : ℝ)^5 * t^2 / 4 ≤
      ∑ k ∈ Finset.Icc (m + 1) (2 * m), (1 - Real.cos ((k : ℝ)^2 * t)) := by
    calc
      _ = ∑ _k ∈ Finset.Icc (m + 1) (2 * m), (m : ℝ)^4 * t^2 / 4 := by
        simp only [Finset.sum_const, hcard, nsmul_eq_mul]
        ring
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro k hk
        have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
        have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
        have hkm : (m : ℝ) ≤ (k : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : m ≤ k)
        have hkn : (k : ℝ) ≤ 2 * (m : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hk).2
        have hkabs : |(k : ℝ)^2 * t| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          calc
            _ ≤ (2 * (m : ℝ))^2 * |t| := by gcongr
            _ ≤ 1 := ht
        have hcos := dom_cos_le_one_sub_sq_div_four hkabs
        have hp : (m : ℝ)^4 * t^2 ≤ (k : ℝ)^4 * t^2 := by gcongr
        nlinarith
  rw [cosLoss_eq_Icc]
  exact hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun k _ _ => sub_nonneg.mpr (Real.cos_le_one _)))

lemma cosLoss_core_lower {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (ht : |t| ≤ 16 / (n : ℝ)^2) :
    (n : ℝ)^5 * t^2 / (2^24 : ℝ) ≤ cosLoss n t := by
  let m := n / 8
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmn : 2 * m ≤ n := by dsimp [m]; omega
  have h8m : 8 * m ≤ n := by dsimp [m]; omega
  have hn16m : n ≤ 16 * m := by dsimp [m]; omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn0sq : 0 < (n : ℝ)^2 := sq_pos_of_pos hn0
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have h8mR : 8 * (m : ℝ) ≤ n := by exact_mod_cast h8m
  have hn16mR : (n : ℝ) ≤ 16 * (m : ℝ) := by exact_mod_cast hn16m
  have ht' : |t| * (n : ℝ)^2 ≤ 16 := (le_div_iff₀ hn0sq).mp ht
  have hblock : (2 * (m : ℝ))^2 * |t| ≤ 1 := by
    have hp : (8 * (m : ℝ))^2 ≤ (n : ℝ)^2 := by gcongr
    have hp' := mul_le_mul_of_nonneg_right hp (abs_nonneg t)
    nlinarith
  have hl := cosLoss_block_lower hm hmn hblock
  have hp : (n : ℝ)^5 ≤ (16 * (m : ℝ))^5 := by gcongr
  have hp' := mul_le_mul_of_nonneg_right hp (sq_nonneg t)
  have hmnonneg : 0 ≤ (m : ℝ)^5 * t^2 := by positivity
  nlinarith

theorem norm_charProd_core {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (ht : |t| ≤ 16 / (n : ℝ)^2) :
    ‖charProd n t‖ ≤ Real.exp (-(scale n * t)^2 / (2^28 : ℝ)) := by
  have hl := cosLoss_core_lower hn ht
  apply (norm_charProd_le_exp_loss n t).trans
  apply Real.exp_le_exp.mpr
  rw [mul_pow, dom_scale_sq]
  nlinarith [cosLoss_nonneg n t]

end OEISA350249Proof

end

section

namespace OEISA350249Proof

lemma dom_shift_exists {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (ht0 : 16 / (n : ℝ)^2 ≤ t) (ht1 : t ≤ 8 / (n : ℝ)) :
    ∃ h : ℕ, h ≤ n ∧ (h : ℝ) ≤ (n : ℝ) / 2 + 1 ∧
      8 / (n : ℝ) ≤ (h : ℝ) * t ∧ (h : ℝ) * t ≤ 16 / (n : ℝ) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht0
  let h := ⌈8 / ((n : ℝ) * t)⌉₊
  have hl : 8 / ((n : ℝ) * t) ≤ (h : ℝ) := Nat.le_ceil _
  have hu : (h : ℝ) < 8 / ((n : ℝ) * t) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hden : 0 < (n : ℝ) * t := mul_pos hn0 htpos
  have ht0' : 16 ≤ t * (n : ℝ)^2 := (div_le_iff₀ (sq_pos_of_pos hn0)).mp ht0
  have hq : 8 / ((n : ℝ) * t) ≤ (n : ℝ) / 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hbound : (h : ℝ) ≤ (n : ℝ) / 2 + 1 := by linarith
  have hhn : h ≤ n := by
    exact_mod_cast (by linarith : (h : ℝ) ≤ n)
  refine ⟨h, hhn, hbound, ?_, ?_⟩
  · have hh := mul_le_mul_of_nonneg_right hl htpos.le
    have heq : 8 / ((n : ℝ) * t) * t = 8 / (n : ℝ) := by
      field_simp
    rwa [heq] at hh
  · have hh := mul_le_mul_of_nonneg_right hu.le htpos.le
    have heq : (8 / ((n : ℝ) * t) + 1) * t = 8 / (n : ℝ) + t := by
      field_simp
      <;> ring
    rw [heq] at hh
    have hdiv : 16 / (n : ℝ) = 2 * (8 / (n : ℝ)) := by ring
    rw [hdiv]
    linarith

end OEISA350249Proof

end

section

open scoped BigOperators

namespace OEISA350249Proof

theorem one_sub_cos_sub_le (x y : ℝ) :
    1 - Real.cos (x - y) ≤ 2 * ((1 - Real.cos x) + (1 - Real.cos y)) := by
  rw [Real.cos_sub]
  nlinarith [sq_nonneg (Real.cos x + Real.cos y - 2),
    sq_nonneg (Real.sin x + Real.sin y), Real.sin_sq_add_cos_sq x,
    Real.sin_sq_add_cos_sq y]

theorem cosLoss_mono {m n : ℕ} (hmn : m ≤ n) (t : ℝ) :
    cosLoss m t ≤ cosLoss n t := by
  unfold cosLoss
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
    (fun _ _ _ => sub_nonneg.mpr (Real.cos_le_one _))

theorem shifted_cosLoss_le {n h : ℕ} (hh : h ≤ n) (t : ℝ) :
    (∑ k ∈ Finset.range (n - h),
      (1 - Real.cos (((k : ℝ) + h + 1)^2 * t))) ≤ cosLoss n t := by
  have he := Finset.sum_range_add
    (fun k : ℕ => 1 - Real.cos (((k : ℝ) + 1)^2 * t)) h (n-h)
  rw [Nat.add_sub_of_le hh] at he
  have hsum : (∑ k ∈ Finset.range (n - h),
      (1 - Real.cos (((k : ℝ) + h + 1)^2 * t))) =
      ∑ k ∈ Finset.range (n-h),
        (1 - Real.cos ((((h+k : ℕ) : ℝ)+1)^2 * t)) := by
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Nat.cast_add]
    congr 3
    ring
  rw [hsum]
  change cosLoss n t = cosLoss h t + _ at he
  linarith [cosLoss_nonneg h t]

theorem difference_cosLoss_le {n h : ℕ} (hh : h ≤ n) (t : ℝ) :
    (∑ k ∈ Finset.range (n-h),
      (1 - Real.cos ((2*(h : ℝ)*((k : ℝ)+1)+(h : ℝ)^2)*t))) ≤ 4 * cosLoss n t := by
  have hpoint (k : ℕ) :
      1 - Real.cos ((2*(h : ℝ)*((k : ℝ)+1)+(h : ℝ)^2)*t) ≤
        2 * ((1 - Real.cos (((k : ℝ)+h+1)^2*t)) +
          (1 - Real.cos (((k : ℝ)+1)^2*t))) := by
    convert one_sub_cos_sub_le (((k : ℝ)+h+1)^2*t) (((k : ℝ)+1)^2*t) using 1
    congr 2
    ring
  have hsum := Finset.sum_le_sum (s := Finset.range (n-h)) (fun k _ => hpoint k)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  have hfirst := shifted_cosLoss_le hh t
  have hsecond := cosLoss_mono (Nat.sub_le n h) t
  change (∑ k ∈ Finset.range (n-h),
    (1 - Real.cos (((k : ℝ)+1)^2*t))) ≤ cosLoss n t at hsecond
  linarith

theorem abs_sum_cos_progression_le (n : ℕ) (a b : ℝ)
    (ha : Real.sin (a/2) ≠ 0) :
    |∑ k ∈ Finset.range n, Real.cos (a*(k : ℝ)+b)| ≤ 1 / |Real.sin (a/2)| := by
  apply (le_div_iff₀ (abs_pos.mpr ha)).mpr
  calc
    _ = |Real.sin (a/2) * ∑ k ∈ Finset.range n, Real.cos (a*(k : ℝ)+b)| := by
      rw [abs_mul, mul_comm]
    _ = |Real.sin ((n : ℝ)*a/2) * Real.cos (((n : ℝ)-1)*a/2+b)| := by
      rw [Real.sin_mul_sum_cos]
    _ ≤ 1 := by
      rw [abs_mul]
      simpa using mul_le_mul (Real.abs_sin_le_one ((n : ℝ)*a/2))
        (Real.abs_cos_le_one (((n : ℝ)-1)*a/2+b)) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

theorem cosLoss_lower_of_sin {n h : ℕ} (hh : h ≤ n) {t : ℝ}
    (hs : Real.sin ((h : ℝ)*t) ≠ 0) :
    ((n-h : ℕ) : ℝ) - 1 / |Real.sin ((h : ℝ)*t)| ≤ 4 * cosLoss n t := by
  have hsin : Real.sin ((2*(h : ℝ)*t)/2) ≠ 0 := by
    rw [show (2*(h : ℝ)*t)/2 = (h : ℝ)*t by ring]
    exact hs
  have hg := abs_sum_cos_progression_le (n-h) (2*(h : ℝ)*t)
    ((2*(h : ℝ)+(h : ℝ)^2)*t) hsin
  have he : (∑ k ∈ Finset.range (n-h),
      Real.cos ((2*(h : ℝ)*((k : ℝ)+1)+(h : ℝ)^2)*t)) =
      ∑ k ∈ Finset.range (n-h),
        Real.cos ((2*(h : ℝ)*t)*(k : ℝ)+(2*(h : ℝ)+(h : ℝ)^2)*t) := by
    apply Finset.sum_congr rfl
    intro k hk
    congr 1
    ring
  rw [← he, show 2*(h : ℝ)*t/2 = (h : ℝ)*t by ring] at hg
  have hd := difference_cosLoss_le hh t
  rw [Finset.sum_sub_distrib] at hd
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hd
  have hsum := le_abs_self
    (∑ k ∈ Finset.range (n-h), Real.cos ((2*(h : ℝ)*((k : ℝ)+1)+(h : ℝ)^2)*t))
  linarith

end OEISA350249Proof

end

section

open scoped BigOperators

namespace OEISA350249Proof

private lemma cos_odd_pi_complement (k : ℕ) (t : ℝ) :
    Real.cos ((2*((k : ℝ)+1)+1)*t) =
      -Real.cos ((2*((k : ℝ)+1)+1)*(Real.pi-t)) := by
  have heq : (2*((k : ℝ)+1)+1)*t =
      (Real.pi-(2*((k : ℝ)+1)+1)*(Real.pi-t)) + (k+1:ℕ)*(2*Real.pi) := by
    push_cast
    ring
  rw [heq, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]

lemma pi_prefix_loss_lower {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (htpi : t ≤ Real.pi) (hnear : Real.pi - 8/(n : ℝ) ≤ t) :
    (n : ℝ)/64 ≤ ∑ k ∈ Finset.range (n/32),
      (1-Real.cos ((2*((k : ℝ)+1)+1)*t)) := by
  let m := n/32
  have hm_mul : 32*m ≤ n := by dsimp [m]; omega
  have hm_lo : n ≤ 64*m := by dsimp [m]; omega
  have hm_mulR : 32*(m : ℝ) ≤ n := by exact_mod_cast hm_mul
  have hm_loR : (n : ℝ) ≤ 64*(m : ℝ) := by exact_mod_cast hm_lo
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hn64 : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hs0 : 0 ≤ Real.pi-t := by linarith
  have hs : Real.pi-t ≤ 8/(n : ℝ) := by linarith
  have hterm : ∀ k ∈ Finset.range m,
      (1 : ℝ) ≤ 1-Real.cos ((2*((k : ℝ)+1)+1)*t) := by
    intro k hk
    have hkm : k+1 ≤ m := by have := Finset.mem_range.mp hk; omega
    have hkmR : (k : ℝ)+1 ≤ m := by exact_mod_cast hkm
    have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    have hodd0 : 0 ≤ 2*((k : ℝ)+1)+1 := by positivity
    have hodd : (2*((k : ℝ)+1)+1)*8 ≤ n := by linarith
    have habs : |(2*((k : ℝ)+1)+1)*(Real.pi-t)| ≤ 1 := by
      rw [abs_of_nonneg (mul_nonneg hodd0 hs0)]
      calc
        _ ≤ (2*((k : ℝ)+1)+1)*(8/(n : ℝ)) :=
          mul_le_mul_of_nonneg_left hs hodd0
        _ ≤ 1 := by
          rw [← mul_div_assoc]
          exact (div_le_iff₀ hnR).2 (by simpa using hodd)
    have hc := dom_cos_nonneg_of_abs_le_one habs
    rw [cos_odd_pi_complement]
    linarith
  have hsum : (m : ℝ) ≤ ∑ k ∈ Finset.range m,
      (1-Real.cos ((2*((k : ℝ)+1)+1)*t)) := by
    calc
      _ = ∑ _k ∈ Finset.range m, (1 : ℝ) := by simp
      _ ≤ _ := Finset.sum_le_sum hterm
  change (n : ℝ)/64 ≤ ∑ k ∈ Finset.range m, _
  exact (by linarith : (n : ℝ)/64 ≤ m).trans hsum

lemma cosLoss_pi_lower {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (_ht : 0 ≤ t) (htpi : t ≤ Real.pi) (hnear : Real.pi - 8/(n : ℝ) ≤ t) :
    (n : ℝ)/256 ≤ cosLoss n t := by
  have hp := pi_prefix_loss_lower hn htpi hnear
  have hd := difference_cosLoss_le (n := n/32+1) (h := 1) (by omega) t
  simp only [Nat.add_sub_cancel, Nat.cast_one, one_pow, mul_one] at hd
  have hm := cosLoss_mono (show n/32+1 ≤ n by omega) t
  linarith

end OEISA350249Proof

end

section

namespace OEISA350249Proof

lemma cosLoss_intermediate_lower {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (ht0 : 16 / (n : ℝ)^2 ≤ t) (ht1 : t ≤ 8 / (n : ℝ)) :
    (n : ℝ) / 32 ≤ cosLoss n t := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨h, hhn, hbound, hlo, hhi⟩ := dom_shift_exists hn ht0 ht1
  have hpos : 0 < (h : ℝ) * t := lt_of_lt_of_le (by positivity) hlo
  have h16 : 16 / (n : ℝ) ≤ (1 : ℝ) / 4 := by
    apply (div_le_iff₀ hn0).mpr
    linarith
  have hhalf : |(h : ℝ) * t| ≤ Real.pi / 2 := by
    rw [abs_of_pos hpos]
    linarith [Real.two_le_pi]
  have hsin := dom_abs_sin_ge_half hhalf
  rw [abs_of_pos hpos] at hsin
  have hsinlo : 4 / (n : ℝ) ≤ |Real.sin ((h : ℝ) * t)| := by
    have hdiv : 8 / (n : ℝ) = 2 * (4 / (n : ℝ)) := by ring
    rw [hdiv] at hlo
    linarith
  have hsinpos : 0 < |Real.sin ((h : ℝ) * t)| :=
    lt_of_lt_of_le (by positivity) hsinlo
  have hsinne : Real.sin ((h : ℝ) * t) ≠ 0 := abs_pos.mp hsinpos
  have hinv : 1 / |Real.sin ((h : ℝ) * t)| ≤ (n : ℝ) / 4 := by
    apply (div_le_iff₀ hsinpos).mpr
    have hs := (div_le_iff₀ hn0).mp hsinlo
    nlinarith
  have hl := cosLoss_lower_of_sin (t := t) hhn hsinne
  rw [Nat.cast_sub hhn] at hl
  nlinarith

lemma cosLoss_middle_lower {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (ht0 : 8 / (n : ℝ) ≤ t) (ht1 : t ≤ Real.pi - 8 / (n : ℝ)) :
    (n : ℝ) / 8 ≤ cosLoss n t := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht0
  have htpi : |t| ≤ Real.pi := by rw [abs_of_pos htpos]; linarith [show 0 < 8 / (n : ℝ) by positivity]
  have hsinlo := dom_abs_sin_ge_cutoff htpi
    (by rwa [abs_of_pos htpos]) (by rw [abs_of_pos htpos]; linarith)
  have hsinpos : 0 < |Real.sin t| := lt_of_lt_of_le (by positivity) hsinlo
  have hinv : 1 / |Real.sin t| ≤ (n : ℝ) / 4 := by
    apply (div_le_iff₀ hsinpos).mpr
    have hs := (div_le_iff₀ hn0).mp hsinlo
    nlinarith
  have hhn : 1 ≤ n := by omega
  have hl := cosLoss_lower_of_sin (h := 1) (t := t) hhn (by simpa using abs_pos.mp hsinpos)
  rw [Nat.cast_sub hhn] at hl
  norm_num at hl hinv
  nlinarith

lemma cosLoss_tail_lower {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (ht0 : 16 / (n : ℝ)^2 ≤ |t|) (ht1 : |t| ≤ Real.pi) :
    (n : ℝ) / 256 ≤ cosLoss n t := by
  rw [← cosLoss_abs n t]
  by_cases hsmall : |t| ≤ 8 / (n : ℝ)
  · have h := cosLoss_intermediate_lower hn ht0 hsmall
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  · by_cases hmiddle : |t| ≤ Real.pi - 8 / (n : ℝ)
    · have h := cosLoss_middle_lower hn (le_of_lt (lt_of_not_ge hsmall)) hmiddle
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
    · exact cosLoss_pi_lower hn (abs_nonneg t) ht1 (le_of_lt (lt_of_not_ge hmiddle))

theorem norm_charProd_tail {n : ℕ} (hn : 64 ≤ n) {t : ℝ}
    (ht0 : 16 / (n : ℝ)^2 ≤ |t|) (ht1 : |t| ≤ Real.pi) :
    ‖charProd n t‖ ≤ Real.exp (-(n : ℝ) / (2^28 : ℝ)) := by
  apply (norm_charProd_le_exp_loss n t).trans
  apply Real.exp_le_exp.mpr
  have hl := cosLoss_tail_lower hn ht0 ht1
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

end OEISA350249Proof

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OEISA350249Proof

theorem expanding_integral_tendsto
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → ℝ → E) (g : ℝ → E) (r : ℕ → ℝ) (B : ℝ → ℝ)
    (hr : Tendsto r atTop atTop)
    (hc : ∀ n, Continuous (F n))
    (hg : ∀ x, Tendsto (fun n => F n x) atTop (𝓝 (g x)))
    (hB : Integrable B) (hB0 : ∀ x, 0 ≤ B x)
    (hb : ∀ᶠ n in atTop, ∀ x, |x| ≤ r n → ‖F n x‖ ≤ B x) :
    Tendsto (fun n => ∫ x in -r n..r n, F n x) atTop (𝓝 (∫ x, g x)) := by
  let G (n : ℕ) := (Icc (-r n) (r n)).indicator (F n)
  have hmeas : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) := by
    exact Eventually.of_forall fun n => (hc n).aestronglyMeasurable.indicator measurableSet_Icc
  have hbound : ∀ᶠ n in atTop, ∀ᵐ x, ‖G n x‖ ≤ B x := by
    filter_upwards [hb] with n hn
    apply ae_of_all
    intro x
    by_cases hx : x ∈ Icc (-r n) (r n)
    · simpa [G, hx] using hn x (abs_le.mpr hx)
    · simpa [G, hx] using hB0 x
  have hlim : ∀ᵐ x, Tendsto (fun n => G n x) atTop (𝓝 (g x)) := by
    apply ae_of_all
    intro x
    apply (hg x).congr'
    filter_upwards [hr.eventually (eventually_ge_atTop |x|)] with n hn
    have hx : x ∈ Icc (-r n) (r n) := abs_le.mp hn
    simp [G, hx]
  have h := tendsto_integral_filter_of_dominated_convergence B hmeas hbound hB hlim
  apply h.congr'
  filter_upwards [hr.eventually (eventually_ge_atTop 0)] with n hn
  rw [intervalIntegral.integral_of_le (by linarith : -r n ≤ r n)]
  rw [← integral_Icc_eq_integral_Ioc, ← integral_indicator measurableSet_Icc]

theorem bounded_interval_scaled_tendsto_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : ℕ → ℝ → E) (s e a b : ℕ → ℝ) (C : ℝ)
    (hs : ∀ᶠ n in atTop, 0 ≤ s n) (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (hab : ∀ᶠ n in atTop, |b n - a n| ≤ C)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ uIoc (a n) (b n), ‖F n x‖ ≤ e n)
    (ht : Tendsto (fun n => s n * e n) atTop (𝓝 0)) :
    Tendsto (fun n => s n • ∫ x in a n..b n, F n x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have htarget := ht.mul_const C
  simp only [zero_mul] at htarget
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ htarget
  filter_upwards [hs, he, hab, hb] with n hs he hab hb
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
  calc
    _ ≤ s n * (e n * |b n - a n|) :=
      mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const hb) hs
    _ ≤ s n * (e n * C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab he) hs
    _ = s n * e n * C := by ring

theorem one_peak_integral_tendsto
    (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ) (s r e : ℕ → ℝ) (B : ℝ → ℝ)
    (hc : ∀ n, Continuous (F n))
    (hs : Tendsto s atTop atTop) (hr : Tendsto r atTop atTop)
    (hB : Integrable B) (hB0 : ∀ x, 0 ≤ B x)
    (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (het : Tendsto (fun n => s n * e n) atTop (𝓝 0))
    (hsize : ∀ᶠ n in atTop, 0 ≤ r n / s n ∧ r n / s n ≤ Real.pi)
    (hpoint : ∀ x, Tendsto (fun n => F n (x / s n)) atTop (𝓝 (g x)))
    (hcore : ∀ᶠ n in atTop, ∀ x, |x| ≤ r n → ‖F n (x / s n)‖ ≤ B x)
    (htail : ∀ᶠ n in atTop, ∀ t, |t| ≤ Real.pi →
      r n / s n ≤ |t| → ‖F n t‖ ≤ e n) :
    Tendsto (fun n => s n * ∫ t in -Real.pi..Real.pi, F n t)
      atTop (𝓝 (∫ x, g x)) := by
  let a (n : ℕ) := r n / s n
  have hsp : ∀ᶠ n in atTop, 0 < s n := hs.eventually (eventually_gt_atTop 0)
  have hcentral : Tendsto (fun n => s n * ∫ t in -a n..a n, F n t)
      atTop (𝓝 (∫ x, g x)) := by
    have h := expanding_integral_tendsto (fun n x => F n (x / s n)) g r B hr
      (fun n => (hc n).comp (continuous_id.div_const _)) hpoint hB hB0 hcore
    apply h.congr'
    filter_upwards [hsp] with n hn
    rw [intervalIntegral.integral_comp_div _ hn.ne']
    simp only [neg_div, a, smul_eq_mul]
  have hright : Tendsto (fun n => s n * ∫ t in a n..Real.pi, F n t)
      atTop (𝓝 0) := by
    have h := bounded_interval_scaled_tendsto_zero F s e a (fun _ => Real.pi)
      Real.pi (hsp.mono fun _ h => h.le) he ?_ ?_ het
    · simpa only [smul_eq_mul] using h
    · filter_upwards [hsize] with n hn
      change |Real.pi - r n / s n| ≤ Real.pi
      rw [abs_of_nonneg (sub_nonneg.mpr hn.2)]
      linarith [hn.1]
    · filter_upwards [hsize, htail] with n hn ht
      intro t hmem
      have ha : a n ≤ Real.pi := hn.2
      rw [uIoc_of_le ha] at hmem
      have ht0 : 0 ≤ t := hn.1.trans hmem.1.le
      apply ht t
      · rw [abs_of_nonneg ht0]; exact hmem.2
      · rw [abs_of_nonneg ht0]; exact hmem.1.le
  have hleft : Tendsto (fun n => s n * ∫ t in -Real.pi..-a n, F n t)
      atTop (𝓝 0) := by
    have h := bounded_interval_scaled_tendsto_zero F s e (fun _ => -Real.pi)
      (fun n => -a n) Real.pi (hsp.mono fun _ h => h.le) he ?_ ?_ het
    · simpa only [smul_eq_mul] using h
    · filter_upwards [hsize] with n hn
      change |-(r n / s n) - (-Real.pi)| ≤ Real.pi
      rw [abs_of_nonneg (by linarith [hn.2])]
      linarith [hn.1]
    · filter_upwards [hsize, htail] with n hn ht
      intro t hmem
      have ha : -Real.pi ≤ -a n := by dsimp [a]; linarith [hn.2]
      rw [uIoc_of_le ha] at hmem
      have ht0 : t ≤ 0 := hmem.2.trans (neg_nonpos.mpr hn.1)
      apply ht t
      · rw [abs_of_nonpos ht0]; linarith [hmem.1]
      · rw [abs_of_nonpos ht0]; dsimp [a] at hmem; linarith [hmem.2]
  have h := (hleft.add hcentral).add hright
  simp only [zero_add, add_zero] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have hi (u v : ℝ) : IntervalIntegrable (F n) volume u v := (hc n).intervalIntegrable _ _
  simp only [← mul_add]
  rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
    intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]

end OEISA350249Proof

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OEISA350249Proof

noncomputable def cutoffRadius (n : ℕ) : ℝ := 16 * Real.sqrt n
noncomputable def gaussianMajorant (x : ℝ) : ℝ := Real.exp (-x^2 / (2^28 : ℝ))
noncomputable def tailSize (n : ℕ) : ℝ := Real.exp (-(n : ℝ) / (2^28 : ℝ))

theorem cutoffRadius_tendsto : Tendsto cutoffRadius atTop atTop := by
  exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 16)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

theorem cutoffRadius_div_scale {n : ℕ} (hn : 0 < n) :
    cutoffRadius n / scale n = 16 / (n : ℝ)^2 := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnR).ne'
  unfold cutoffRadius scale
  field_simp

theorem gaussianMajorant_integrable : Integrable gaussianMajorant := by
  convert integrable_exp_neg_mul_sq (b := (1 : ℝ) / (2^28 : ℝ)) (by norm_num) using 1
  ext x
  unfold gaussianMajorant
  congr 1
  ring

theorem gaussianMajorant_nonneg (x : ℝ) : 0 ≤ gaussianMajorant x := (Real.exp_pos _).le

theorem cutoff_size : ∀ᶠ n : ℕ in atTop,
    0 ≤ cutoffRadius n / scale n ∧ cutoffRadius n / scale n ≤ Real.pi := by
  filter_upwards [eventually_ge_atTop 64] with n hn
  rw [cutoffRadius_div_scale (by omega : 0 < n)]
  have hnR : (64 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : 0 < (n : ℝ) := by linarith
  have hquarter : 16 / (n : ℝ)^2 ≤ 1 / 4 := by
    apply (div_le_iff₀ (sq_pos_of_pos hnpos)).mpr
    nlinarith
  exact ⟨by positivity, by linarith [Real.two_le_pi]⟩

theorem scale_tail_tendsto :
    Tendsto (fun n : ℕ => scale n * tailSize n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : Tendsto (fun n : ℕ => (n : ℝ) / (2^28 : ℝ)) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) hn
  have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hx
  have h' := h.const_mul ((2^28 : ℝ)^3)
  simp only [mul_zero] at h'
  have hpoly : Tendsto (fun n : ℕ => (n : ℝ)^3 * tailSize n) atTop (𝓝 0) := by
    convert h' using 1
    ext n
    dsimp only [Function.comp_apply]
    unfold tailSize
    rw [neg_div]
    ring
  apply squeeze_zero' (Eventually.of_forall (fun n => by unfold scale tailSize; positivity)) _ hpoly
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr hnR)
  have hscale : scale n ≤ (n : ℝ)^3 := by
    unfold scale
    calc
      _ ≤ (n : ℝ)^2 * n := mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right hscale (by unfold tailSize; positivity)

end OEISA350249Proof

end

section

open scoped BigOperators Topology
open Filter

namespace OEISA350249Proof

theorem scale_pos {n : ℕ} (hn : 0 < n) : 0 < scale n := by
  unfold scale
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  exact mul_pos (sq_pos_of_pos hnR) (Real.sqrt_pos.2 hnR)

theorem scale_ne_zero {n : ℕ} (hn : 0 < n) : scale n ≠ 0 := (scale_pos hn).ne'

theorem scale_sq (n : ℕ) : scale n ^ 2 = (n : ℝ)^5 := by
  unfold scale
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  ring

theorem scale_fourth (n : ℕ) : scale n ^ 4 = (n : ℝ)^10 := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, scale_sq]
  ring

theorem scale_tendsto : Tendsto scale atTop atTop := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsq := (tendsto_pow_atTop (α := ℝ) (by decide : (2 : ℕ) ≠ 0)).comp hn
  change Tendsto (fun n : ℕ => (n : ℝ)^2 * Real.sqrt n) atTop atTop
  exact hsq.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp hn)

theorem sum_Icc_fourth (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4 =
      (n : ℝ) * (n + 1) * (2*n + 1) * (3*(n : ℝ)^2 + 3*n - 1) / 30 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
    push_cast
    ring

theorem normalized_fourth_sum_tendsto :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4) / (n : ℝ)^5)
      atTop (𝓝 (1/5 : ℝ)) := by
  have hi : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) 1
  have h : Tendsto (fun n : ℕ =>
      (1 + 1/(n : ℝ)) * (2 + 1/(n : ℝ)) *
        (3 + 3*(1/(n : ℝ)) - (1/(n : ℝ))^2) / 30) atTop (𝓝 (1/5 : ℝ)) := by
    convert (((tendsto_const_nhds.add hi).mul (tendsto_const_nhds.add hi)).mul
      ((tendsto_const_nhds.add (hi.const_mul 3)).sub (hi.pow 2))).div_const 30 using 1 <;>
      norm_num
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [sum_Icc_fourth]
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem norm_prod_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ 1) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ ∑ i ∈ s, ‖f i - g i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hf' : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hg' : ∀ i ∈ s, ‖g i‖ ≤ 1 := fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have hF : ‖∏ i ∈ s, f i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one (fun _ _ => norm_nonneg _) hf'
    have hga : ‖g a‖ ≤ 1 := hg a (Finset.mem_insert_self _ _)
    have hrec := ih hf' hg'
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have heq : f a * (∏ i ∈ s, f i) - g a * (∏ i ∈ s, g i) =
        (f a - g a) * (∏ i ∈ s, f i) + g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i) := by ring
    rw [heq]
    calc
      _ ≤ ‖(f a - g a) * (∏ i ∈ s, f i)‖ +
          ‖g a * ((∏ i ∈ s, f i) - ∏ i ∈ s, g i)‖ := norm_add_le _ _
      _ = ‖f a - g a‖ * ‖∏ i ∈ s, f i‖ +
          ‖g a‖ * ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖f a - g a‖ + ∑ i ∈ s, ‖f i - g i‖ := by
        have h₁ := mul_le_mul_of_nonneg_left hF (norm_nonneg (f a - g a))
        have h₂ := mul_le_mul_of_nonneg_right hga
          (norm_nonneg ((∏ i ∈ s, f i) - ∏ i ∈ s, g i))
        nlinarith

private theorem cos_taylor_fourth (x : ℝ) (hx : |x| ≤ 1) :
    |Real.cos x - (1 - x^2/2)| ≤ Real.exp 1 * x^4 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp ((x : ℂ) * Complex.I) 4
  have hs : (∑ m ∈ Finset.range 4,
      ((x : ℂ) * Complex.I)^m / (m.factorial : ℂ)).re = 1 - x^2/2 := by
    norm_num [Finset.sum_range_succ, pow_succ, Complex.mul_re, Complex.mul_im]
    ring
  have hr := Complex.abs_re_le_norm
    (Complex.exp ((x : ℂ) * Complex.I) -
      ∑ m ∈ Finset.range 4, ((x : ℂ) * Complex.I)^m / (m.factorial : ℂ))
  rw [Complex.sub_re, Complex.exp_ofReal_mul_I_re, hs] at hr
  have hn : ‖(x : ℂ) * Complex.I‖ = |x| := by simp
  rw [hn] at h
  apply hr.trans (h.trans _)
  have he := Real.exp_le_exp.mpr hx
  have hp : |x|^4 = x^4 := by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, pow_mul]
  rw [hp]
  simpa [mul_comm] using mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ x^4)

private theorem tri_taylor_fourth (x : ℝ) (hx : |x| ≤ 1) :
    |tri x - (1 - x^2/3)| ≤ Real.exp 1 * x^4 := by
  have heq : tri x - (1 - x^2/3) = (2/3 : ℝ) * (Real.cos x - (1 - x^2/2)) := by
    unfold tri
    ring
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2/3)]
  have h := cos_taylor_fourth x hx
  have hp : 0 ≤ Real.exp 1 * x^4 := by positivity
  nlinarith

private theorem norm_tri_sub_gaussian_le (x : ℝ) (hx : |x| ≤ 1) :
    ‖tri x - Real.exp (-x^2/3)‖ ≤ (Real.exp 1 + 1) * x^4 := by
  let s := x^2/3
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hx2 : x^2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg x) hx 2
    simpa only [sq_abs, one_pow] using h
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have he := Real.norm_exp_sub_one_sub_id_le (x := -s)
    (by simpa [Real.norm_eq_abs, abs_neg, abs_of_nonneg hs0] using hs1)
  have he' : ‖(1 - s) - Real.exp (-s)‖ ≤ x^4 := by
    rw [norm_sub_rev]
    have heq : Real.exp (-s) - (1 - s) = Real.exp (-s) - 1 - (-s) := by ring
    rw [heq]
    apply he.trans
    rw [Real.norm_eq_abs, sq_abs, neg_sq]
    dsimp [s]
    nlinarith [sq_nonneg (x^2)]
  have ht : ‖tri x - (1 - s)‖ ≤ Real.exp 1 * x^4 := by
    simpa [Real.norm_eq_abs, s] using tri_taylor_fourth x hx
  have heq : -x^2/3 = -s := by dsimp [s]; ring
  rw [heq]
  calc
    _ = ‖(tri x - (1 - s)) + ((1 - s) - Real.exp (-s))‖ := by congr 1; ring
    _ ≤ ‖tri x - (1 - s)‖ + ‖(1 - s) - Real.exp (-s)‖ := norm_add_le _ _
    _ ≤ Real.exp 1 * x^4 + x^4 := add_le_add ht he'
    _ = _ := by ring

private theorem prod_gaussian (n : ℕ) (t : ℝ) :
    (∏ k ∈ Finset.Icc 1 n, Real.exp (-((k : ℝ)^2*t)^2/3)) =
      Real.exp (-(t^2/3) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4)) := by
  rw [← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

theorem charProd_gaussian_error (n : ℕ) (t : ℝ) (ht : (n : ℝ)^2 * |t| ≤ 1) :
    ‖charProd n t - Real.exp (-(t^2/3) *
        (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4))‖ ≤
      (Real.exp 1 + 1) * (n : ℝ)^9 * t^4 := by
  rw [← prod_gaussian, charProd]
  have hterm : ∀ k ∈ Finset.Icc 1 n,
      ‖tri ((k : ℝ)^2*t) - Real.exp (-((k : ℝ)^2*t)^2/3)‖ ≤
        (Real.exp 1 + 1) * (n : ℝ)^8 * t^4 := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hp := pow_le_pow_left₀ hk0 hkn 2
    have hsmall : |(k : ℝ)^2*t| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hp (abs_nonneg t)).trans ht
    apply (norm_tri_sub_gaussian_le _ hsmall).trans
    have h8 := pow_le_pow_left₀ hk0 hkn 8
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ Real.exp 1 + 1))
      (by positivity : 0 ≤ t^4)
    convert hm using 1 <;> ring
  calc
    _ ≤ ∑ k ∈ Finset.Icc 1 n,
        ‖tri ((k : ℝ)^2*t) - Real.exp (-((k : ℝ)^2*t)^2/3)‖ := by
      apply norm_prod_sub_prod_le_sum
      · intro k hk
        exact norm_tri_le_one _
      · intro k hk
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply Real.exp_le_one_iff.mpr
        have hp : 0 ≤ ((k : ℝ)^2*t)^2/3 := by positivity
        linarith
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (Real.exp 1 + 1) * (n : ℝ)^8 * t^4 :=
      Finset.sum_le_sum hterm
    _ = _ := by simp; ring

theorem scaled_argument_small (u : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ)^2 * |u/scale n| = |u|/Real.sqrt n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_div, abs_of_pos (scale_pos hn)]
  unfold scale
  field_simp

theorem eventually_scaled_argument_small (u : ℝ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^2 * |u/scale n| ≤ 1 := by
  have hs : Tendsto (fun n : ℕ => |u| / Real.sqrt n) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_def] using h.const_mul |u|
  filter_upwards [hs.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_gt_atTop (0 : ℕ)] with n hn hn0
  rw [scaled_argument_small u hn0]
  exact hn.le

private theorem scaled_error_eq (u : ℝ) {n : ℕ} (hn : 0 < n) :
    (Real.exp 1 + 1) * (n : ℝ)^9 * (u/scale n)^4 =
      ((Real.exp 1 + 1)*u^4)/(n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [div_pow, scale_fourth]
  field_simp

private theorem scaled_gaussian_exponent (n : ℕ) (u : ℝ) :
    -((u/scale n)^2/3) * (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4) =
      (-u^2/3) * ((∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4)/(n : ℝ)^5) := by
  rw [div_pow, scale_sq]
  ring

theorem charProd_scaled_tendsto (u : ℝ) :
    Tendsto (fun n : ℕ => charProd n (u / scale n)) atTop
      (𝓝 (Real.exp (-u^2/15))) := by
  let G := fun n : ℕ => Real.exp (-((u/scale n)^2/3) *
    (∑ k ∈ Finset.Icc 1 n, (k : ℝ)^4))
  have hG : Tendsto G atTop (𝓝 (Real.exp (-u^2/15))) := by
    have h := normalized_fourth_sum_tendsto.const_mul (-u^2/3)
    have he := Real.continuous_exp.tendsto ((-u^2/3)*(1/5)) |>.comp h
    convert he using 1
    · funext n
      exact congrArg Real.exp (scaled_gaussian_exponent n u)
    · congr 2
      ring
  have herror : Tendsto (fun n : ℕ => ((Real.exp 1 + 1)*u^4)/(n : ℝ))
      atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hd : Tendsto (fun n => charProd n (u/scale n) - G n) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ herror
    filter_upwards [eventually_scaled_argument_small u,
      eventually_gt_atTop (0 : ℕ)] with n hn hn0
    exact (charProd_gaussian_error n (u/scale n) hn).trans_eq (scaled_error_eq u hn0)
  simpa using hd.add hG

end OEISA350249Proof

end

section

open scoped BigOperators Topology
open MeasureTheory LaurentPolynomial

namespace OEISA350249Proof

noncomputable def fourierPhase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

theorem fourierPhase_zero : fourierPhase 0 = 1 := by simp [fourierPhase]

theorem fourierPhase_add (s t : ℝ) :
    fourierPhase (s + t) = fourierPhase s * fourierPhase t := by
  simp [fourierPhase, add_mul, Complex.exp_add]

theorem continuous_fourierPhase : Continuous fourierPhase := by
  unfold fourierPhase
  fun_prop

theorem fourierPhase_add_neg (t : ℝ) :
    fourierPhase t + fourierPhase (-t) = 2 * (Real.cos t : ℂ) := by
  simp only [fourierPhase, Complex.exp_mul_I, Complex.ofReal_cos,
    Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  ring

noncomputable def fourierCharacter (t : ℝ) : Multiplicative ℤ →* ℂ where
  toFun k := fourierPhase ((k.toAdd : ℝ) * t)
  map_one' := by simp [fourierPhase_zero]
  map_mul' k l := by
    change fourierPhase (((k.toAdd + l.toAdd : ℤ) : ℝ) * t) = _
    rw [Int.cast_add, add_mul, fourierPhase_add]

noncomputable def fourierEval (t : ℝ) : LaurentPolynomial ℤ →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift ℤ ℂ ℤ (fourierCharacter t)

theorem fourierEval_T (t : ℝ) (k : ℤ) :
    fourierEval t (T k) = fourierPhase ((k : ℝ) * t) := by
  change AddMonoidAlgebra.lift ℤ ℂ ℤ (fourierCharacter t)
    (AddMonoidAlgebra.single k 1) = _
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

theorem fourierEval_expansion (p : LaurentPolynomial ℤ) (t : ℝ) :
    fourierEval t p = ∑ k ∈ p.coeff.support,
      (p.coeff k : ℂ) * fourierPhase ((k : ℝ) * t) := by
  rw [fourierEval, AddMonoidAlgebra.lift_apply']
  rfl

theorem fourierPhase_int_integral (k : ℤ) :
    (∫ t in -Real.pi..Real.pi, fourierPhase ((k : ℝ) * t)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst k
    simp [fourierPhase_zero]
    ring
  · rw [if_neg hk]
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (a := -Real.pi) (b := Real.pi) hkR
    unfold fourierPhase
    rw [h]
    rw [show (k : ℝ) * -Real.pi = -((k : ℝ) * Real.pi) by ring,
      integral_exp_mul_I_eq_sin, Real.sin_int_mul_pi]
    simp

theorem fourierEval_integral (p : LaurentPolynomial ℤ) :
    (∫ t in -Real.pi..Real.pi, fourierEval t p) =
      (2 * Real.pi : ℂ) * (p.coeff 0 : ℂ) := by
  classical
  simp_rw [fourierEval_expansion]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_const_mul, fourierPhase_int_integral]
    rw [Finset.sum_eq_single 0]
    · simp [mul_comm]
    · intro k hk hk0
      simp [hk0]
    · intro h0
      simp [Finsupp.notMem_support_iff.mp h0]
  · intro k hk
    exact (continuous_const.mul
      (continuous_fourierPhase.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem fourierEval_factor (k : ℕ) (t : ℝ) :
    fourierEval t (T ((k : ℤ)^2) + 1 + T (-((k : ℤ)^2))) =
      ((3 * tri ((k : ℝ)^2 * t) : ℝ) : ℂ) := by
  simp only [map_add, map_one, fourierEval_T, Int.cast_pow, Int.cast_natCast,
    Int.cast_neg, neg_mul]
  rw [add_right_comm, fourierPhase_add_neg]
  simp only [tri, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_add,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

theorem fourierEval_P (n : ℕ) (t : ℝ) :
    fourierEval t (OMA.S_oeis_a350249.P n) =
      (((3 : ℝ)^n * charProd n t : ℝ) : ℂ) := by
  rw [OMA.S_oeis_a350249.P, map_prod]
  simp_rw [fourierEval_factor]
  simp only [← Complex.ofReal_prod, Finset.prod_mul_distrib, Finset.prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, charProd]

theorem coefficient_integral (n : ℕ) :
    (OMA.S_oeis_a350249.a n : ℝ) = (3 : ℝ)^n / (2 * Real.pi) *
      ∫ t in -Real.pi..Real.pi, charProd n t := by
  have h := fourierEval_integral (OMA.S_oeis_a350249.P n)
  simp_rw [fourierEval_P] at h
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul] at h
  have hr := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.intCast_re,
    Complex.intCast_im, mul_zero, sub_zero] at hr
  change (3 : ℝ)^n * (∫ t in -Real.pi..Real.pi, charProd n t) =
    2 * Real.pi * (OMA.S_oeis_a350249.a n : ℝ) at hr
  have hp : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  apply (mul_left_cancel₀ hp)
  rw [hr.symm]
  field_simp

end OEISA350249Proof

end

section

open scoped Topology
open Filter MeasureTheory Asymptotics

namespace OEISA350249Proof

theorem gaussian_integral_value :
    (∫ u : ℝ, Real.exp (-u^2 / 15)) = Real.sqrt (15 * Real.pi) := by
  convert integral_gaussian (1 / 15 : ℝ) using 1 <;> congr 1 <;> ring

theorem scale_eq_rpow (n : ℕ) : scale n = (n : ℝ)^((5 : ℝ)/2) := by
  rw [show (5 : ℝ)/2 = 2 + 1/2 by norm_num,
    Real.rpow_add_of_nonneg (Nat.cast_nonneg _) (by norm_num) (by norm_num),
    ← Real.sqrt_eq_rpow, Real.rpow_two]
  rfl

theorem asymptotic_expression (n : ℕ) (hn : 0 < n) :
    Real.sqrt 5 * (3 : ℝ)^((n : ℝ)+1/2) /
      (2 * Real.sqrt Real.pi * (n : ℝ)^((5 : ℝ)/2)) =
      (3 : ℝ)^n / scale n * (Real.sqrt (15 * Real.pi) / (2 * Real.pi)) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs : scale n ≠ 0 := by unfold scale; positivity
  have hp : Real.sqrt Real.pi ≠ 0 := by positivity
  rw [Real.rpow_add (by norm_num : (0 : ℝ) < 3), Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, ← scale_eq_rpow]
  rw [show (15 : ℝ) * Real.pi = (5 * 3) * Real.pi by ring,
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5 * 3),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
  field_simp
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

theorem final_of_integral_limit
    (hlim : Tendsto (fun n : ℕ => scale n *
      ∫ t in -Real.pi..Real.pi, charProd n t) atTop (𝓝 (Real.sqrt (15 * Real.pi)))) :
    IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a350249.a n : ℝ))
      (fun n : ℕ => Real.sqrt 5 * (3 : ℝ)^((n : ℝ)+1/2) /
        (2 * Real.sqrt Real.pi * (n : ℝ)^((5 : ℝ)/2))) := by
  have hc : Real.sqrt (15 * Real.pi) ≠ 0 := by positivity
  have h := hlim.div_const (Real.sqrt (15 * Real.pi))
  rw [div_self hc] at h
  apply Asymptotics.isEquivalent_of_tendsto_one
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : 0 < n := by omega
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn0
  have hs : scale n ≠ 0 := by unfold scale; positivity
  have h3 : (3 : ℝ)^n ≠ 0 := by positivity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  dsimp only [Pi.div_apply]
  rw [coefficient_integral, asymptotic_expression n hn0]
  field_simp

end OEISA350249Proof

end

section

open Filter MeasureTheory Set
open scoped Topology

namespace OEISA350249Proof

theorem integral_limit_of_bounds
    (hcore : ∀ (n : ℕ), 64 ≤ n → ∀ t : ℝ, |t| ≤ 16 / (n : ℝ)^2 →
      ‖charProd n t‖ ≤ Real.exp (-(scale n * t)^2 / (2^28 : ℝ)))
    (htail : ∀ (n : ℕ), 64 ≤ n → ∀ t : ℝ, 16 / (n : ℝ)^2 ≤ |t| →
      |t| ≤ Real.pi → ‖charProd n t‖ ≤ Real.exp (-(n : ℝ) / (2^28 : ℝ))) :
    Tendsto (fun n : ℕ => scale n * ∫ t in -Real.pi..Real.pi, charProd n t)
      atTop (𝓝 (Real.sqrt (15 * Real.pi))) := by
  have hcore' : ∀ᶠ n : ℕ in atTop, ∀ x : ℝ, |x| ≤ cutoffRadius n →
      ‖charProd n (x / scale n)‖ ≤ gaussianMajorant x := by
    filter_upwards [eventually_ge_atTop 64] with n hn
    intro x hx
    have hn0 : 0 < n := by omega
    have hsmall : |x / scale n| ≤ 16 / (n : ℝ)^2 := by
      rw [abs_div, abs_of_pos (scale_pos hn0)]
      exact (div_le_div_of_nonneg_right hx (scale_pos hn0).le).trans_eq
        (cutoffRadius_div_scale hn0)
    have h := hcore n hn (x / scale n) hsmall
    have he : scale n * (x / scale n) = x := by
      field_simp [scale_ne_zero hn0]
    simpa only [he, gaussianMajorant] using h
  have htail' : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, |t| ≤ Real.pi →
      cutoffRadius n / scale n ≤ |t| → ‖charProd n t‖ ≤ tailSize n := by
    filter_upwards [eventually_ge_atTop 64] with n hn
    intro t ht hcut
    rw [cutoffRadius_div_scale (by omega : 0 < n)] at hcut
    exact htail n hn t hcut ht
  have h := one_peak_integral_tendsto charProd (fun x => Real.exp (-x^2/15))
    scale cutoffRadius tailSize gaussianMajorant continuous_charProd scale_tendsto
    cutoffRadius_tendsto gaussianMajorant_integrable gaussianMajorant_nonneg
    (Eventually.of_forall (fun _ => by unfold tailSize; positivity))
    scale_tail_tendsto cutoff_size charProd_scaled_tendsto hcore' htail'
  rw [gaussian_integral_value] at h
  exact h

end OEISA350249Proof

end

section

namespace OEISA350249Proof

theorem solved : type_of% @OMA.S_oeis_a350249.main := by
  apply final_of_integral_limit
  exact integral_limit_of_bounds
    (fun _ hn _ ht => norm_charProd_core hn ht)
    (fun _ hn _ ht0 ht1 => norm_charProd_tail hn ht0 ht1)

end OEISA350249Proof

end

theorem OMA.solution : type_of% @OMA.S_oeis_a350249.main := by
  exact OEISA350249Proof.solved
