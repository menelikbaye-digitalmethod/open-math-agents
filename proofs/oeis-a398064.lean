import OMAStatements.S_oeis_a398064
import Mathlib

namespace OMAP_oeis_a398064

open Filter Topology BigOperators
open OMA.S_oeis_a398064

/-! ### Part 1: Algebraic identities for `gbinom` and `S` -/

private lemma gbinom_zero (x : ℝ) : gbinom x 0 = 1 := by
  simp [gbinom]

private lemma gbinom_succ (x : ℝ) (k : ℕ) :
    gbinom x (k + 1) = gbinom x k * (x - k) / (k + 1 : ℝ) := by
  simp only [gbinom, descPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hfac : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma gbinom_succ_left (x : ℝ) (k : ℕ) :
    gbinom x (k + 1) = x / (k + 1 : ℝ) * gbinom (x - 1) k := by
  induction k with
  | zero =>
    simp [gbinom_succ, gbinom_zero]
  | succ k ih =>
    rw [gbinom_succ x (k + 1), ih, gbinom_succ (x - 1) k]
    have h1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 1 + 1 : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

private lemma gbinom_pascal (x : ℝ) (k : ℕ) :
    gbinom x (k + 1) = gbinom (x - 1) (k + 1) + gbinom (x - 1) k := by
  rw [gbinom_succ_left, gbinom_succ (x - 1) k]
  have h : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private lemma gbinom_nat_eq_zero_of_lt {m k : ℕ} (h : m < k) :
    gbinom (m : ℝ) k = 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [gbinom_succ]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | hlt
    · simp
    · rw [ih hlt]; simp

private lemma neg_one_pow_mul_gbinom (s : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * gbinom (-s) n =
      (∏ j ∈ Finset.range n, (s + j)) / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [gbinom_zero]
  | succ n ih =>
    rw [pow_succ, gbinom_succ, Finset.prod_range_succ, Nat.factorial_succ]
    have hmul : (-1 : ℝ) ^ n * (-1) * (gbinom (-s) n * (-s - n) / (n + 1 : ℝ)) =
        ((-1 : ℝ) ^ n * gbinom (-s) n) * (s + n) / (n + 1 : ℝ) := by ring
    rw [hmul, ih]
    push_cast
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private lemma sum_neg_one_pow_gbinom (x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * gbinom x k =
      (-1 : ℝ) ^ n * gbinom (x - 1) n := by
  induction n with
  | zero => simp [gbinom_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, gbinom_pascal]
    ring

private lemma sum_recurrence (x : ℝ) (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((n : ℝ) + k) * gbinom x k =
      (-1 : ℝ) ^ n * gbinom (x - 1) n +
      x * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / ((n + 1 : ℕ) + j : ℝ) * gbinom (x - 1) j := by
  rw [Finset.mul_sum]
  have hsplit : ∀ k ∈ Finset.range (n + 1),
      (n : ℝ) * ((-1 : ℝ) ^ k / ((n : ℝ) + k) * gbinom x k) =
      (-1 : ℝ) ^ k * gbinom x k - (-1 : ℝ) ^ k * (k : ℝ) / ((n : ℝ) + k) * gbinom x k := by
    intro k _
    have hpos : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, sum_neg_one_pow_gbinom, sub_eq_add_neg]
  congr 1
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [gbinom_succ_left, pow_succ]
  have hj : (j + 1 : ℝ) ≠ 0 := by positivity
  have hden : ((n + 1 : ℕ) + (j : ℝ)) = (n : ℝ) + (j + 1 : ℕ) := by push_cast; ring
  rw [hden]
  push_cast
  field_simp

/-! ### Part 2: Euler's Gamma limit for `gbinom` -/

private lemma tendsto_rpow_mul_neg_one_pow_gbinom (s : ℝ) (hs : ∀ m : ℕ, s ≠ -(m : ℝ)) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - s) * ((-1 : ℝ) ^ n * gbinom (-s) n))
      atTop (nhds (1 / Real.Gamma s)) := by
  have hGne : Real.Gamma s ≠ 0 := Real.Gamma_ne_zero hs
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) / (s + (n : ℝ))) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => s / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => (1 + s / (n : ℝ))⁻¹) atTop (nhds ((1 + 0)⁻¹)) :=
      (tendsto_const_nhds.add h0).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (max 0 ⌈|s|⌉₊)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by
      have : (0 : ℕ) < n := lt_of_le_of_lt (le_max_left _ _) hn
      positivity
    have hsn : s + (n : ℝ) ≠ 0 := by
      have hlt : |s| < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_right _ _) hn))
      linarith [neg_abs_le s]
    have h1s : 1 + s / (n : ℝ) = (s + (n : ℝ)) / (n : ℝ) := by
      field_simp; ring
    rw [h1s, inv_div]
  have h2 : Tendsto (fun n : ℕ => (Real.GammaSeq s n)⁻¹) atTop (nhds (Real.Gamma s)⁻¹) :=
    (Real.GammaSeq_tendsto_Gamma s).inv₀ hGne
  have hprod : Tendsto (fun n : ℕ => ((n : ℝ) / (s + (n : ℝ))) * (Real.GammaSeq s n)⁻¹)
      atTop (nhds (1 * (Real.Gamma s)⁻¹)) := h1.mul h2
  rw [one_mul, inv_eq_one_div] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (max 0 ⌈|s|⌉₊)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_le_of_lt (le_max_left _ _) hn)
  have hsn : s + (n : ℝ) ≠ 0 := by
    have hlt : |s| < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr (lt_of_le_of_lt (le_max_right _ _) hn))
    linarith [neg_abs_le s]
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpow : (n : ℝ) ^ (1 - s) = (n : ℝ) / (n : ℝ) ^ s := by
    rw [Real.rpow_sub hn_pos, Real.rpow_one]
  rw [neg_one_pow_mul_gbinom, Real.GammaSeq, Finset.prod_range_succ, hpow]
  have hns : (n : ℝ) ^ s ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos s)
  field_simp

/-! ### Part 3: The natural-number case `x = m` -/

private lemma tendsto_div_add_one_rpow (x : ℝ) :
    Tendsto (fun n : ℕ => ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ x) atTop (nhds 1) := by
  have hratio : Tendsto (fun n : ℕ => (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun n : ℕ => (1 + 1 / (n : ℝ))⁻¹) atTop (nhds ((1 + 0)⁻¹)) :=
      (tendsto_const_nhds.add h0).inv₀ (by norm_num)
    simp only [add_zero, inv_one] at hinv
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hcont : ContinuousAt (fun t : ℝ => t ^ x) 1 :=
    Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)
  simpa [Function.comp_def] using hcont.tendsto.comp hratio

private lemma tendsto_S_nat (m : ℕ) :
    Tendsto (S (m : ℝ)) atTop (nhds (Nat.factorial m : ℝ)) := by
  induction m with
  | zero =>
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp only [Nat.cast_zero, Nat.factorial_zero, Nat.cast_one, S, zero_add, Real.rpow_one]
    rw [Finset.sum_range_succ']
    have hzero : ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) / ((n : ℝ) + (k + 1 : ℕ)) * gbinom 0 (k + 1) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      have := gbinom_nat_eq_zero_of_lt (m := 0) (k := k + 1) (Nat.succ_pos k)
      simp only [Nat.cast_zero] at this
      rw [this, mul_zero]
    rw [hzero, zero_add, pow_zero, Nat.cast_zero, add_zero, gbinom_zero, mul_one]
    field_simp
  | succ m ih =>
    have hshift : Tendsto (fun n : ℕ => S (m : ℝ) (n + 1)) atTop (nhds (Nat.factorial m : ℝ)) :=
      ih.comp (tendsto_add_atTop_nat 1)
    have hprod : Tendsto (fun n : ℕ => ((m + 1 : ℕ) : ℝ) *
        (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((m + 1 : ℕ) : ℝ)) * S (m : ℝ) (n + 1))
        atTop (nhds (((m + 1 : ℕ) : ℝ) * 1 * (Nat.factorial m : ℝ))) :=
      (tendsto_const_nhds.mul (tendsto_div_add_one_rpow ((m + 1 : ℕ) : ℝ))).mul hshift
    have hlim : ((m + 1 : ℕ) : ℝ) * 1 * (Nat.factorial m : ℝ) = ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hlim] at hprod
    refine hprod.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop m] with n hn
    have hn1 : 1 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    unfold S
    have hrpow : (n : ℝ) ^ (((m + 1 : ℕ) : ℝ) + 1) = (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) * (n : ℝ) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]
    rw [hrpow, mul_assoc ((n : ℝ) ^ ((m + 1 : ℕ) : ℝ)) (n : ℝ),
      sum_recurrence ((m + 1 : ℕ) : ℝ) n hn1]
    have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
    rw [hsub, gbinom_nat_eq_zero_of_lt hn, mul_zero, zero_add]
    have hsum_eq : ∑ j ∈ Finset.range (n + 1 + 1),
        (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (m : ℝ) j =
        ∑ j ∈ Finset.range n,
        (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (m : ℝ) j := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        gbinom_nat_eq_zero_of_lt (by omega : m < n + 1),
        gbinom_nat_eq_zero_of_lt hn]
      ring
    rw [hsum_eq]
    have hpow_div : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
        ((n + 1 : ℕ) : ℝ) ^ ((m : ℝ) + 1) = (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hm1, Real.div_rpow (le_of_lt hn_pos) (le_of_lt hn1_pos)]
      have hne : ((n + 1 : ℕ) : ℝ) ^ ((m : ℝ) + 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn1_pos _)
      field_simp
    calc
      ((m + 1 : ℕ) : ℝ) * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
          (((n + 1 : ℕ) : ℝ) ^ ((m : ℝ) + 1) *
            ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (m : ℝ) j)
        = ((m + 1 : ℕ) : ℝ) *
            (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ ((m + 1 : ℕ) : ℝ) *
              ((n + 1 : ℕ) : ℝ) ^ ((m : ℝ) + 1)) *
            ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (m : ℝ) j := by
            ring
      _ = (n : ℝ) ^ ((m + 1 : ℕ) : ℝ) *
          (((m + 1 : ℕ) : ℝ) *
            ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (m : ℝ) j) := by
            rw [hpow_div]; ring

/-! ### Part 4: Induction step for `S` from `x - 1` to `x` -/

private lemma tendsto_S_step {x L : ℝ} (hx : ∀ m : ℕ, 1 - x ≠ -(m : ℝ))
    (hprev : Tendsto (S (x - 1)) atTop (nhds L)) :
    Tendsto (S x) atTop (nhds (1 / Real.Gamma (1 - x) + x * L)) := by
  have hg : Tendsto (fun n : ℕ => (n : ℝ) ^ x * ((-1 : ℝ) ^ n * gbinom (x - 1) n))
      atTop (nhds (1 / Real.Gamma (1 - x))) := by
    have h := tendsto_rpow_mul_neg_one_pow_gbinom (1 - x) hx
    have h1 : 1 - (1 - x) = x := by ring
    have h2 : -(1 - x) = x - 1 := by ring
    simpa [h1, h2] using h
  have hinv2n1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds)
  have hinv2n2 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * (n : ℝ) + 2)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
        tendsto_const_nhds)
  have hrpow_inv : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ x) atTop (nhds 1) := by
    have h := (tendsto_div_add_one_rpow (-x))
    refine h.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.rpow_neg (le_of_lt (div_pos hn_pos hn1_pos)), ← Real.inv_rpow (le_of_lt (div_pos hn_pos hn1_pos)),
      inv_div]
  have hterm1 : Tendsto (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) ^ x * ((-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) + n) * gbinom (x - 1) n))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ x * ((1 : ℝ) / (2 * (n : ℝ) + 1)) *
          ((n : ℝ) ^ x * ((-1 : ℝ) ^ n * gbinom (x - 1) n)))
        atTop (nhds (1 * 0 * (1 / Real.Gamma (1 - x)))) :=
      (hrpow_inv.mul hinv2n1).mul hg
    simp only [mul_zero, zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [Real.div_rpow (le_of_lt hn1_pos) (le_of_lt hn_pos)]
    have hne : (n : ℝ) ^ x ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos x)
    have hden : ((n + 1 : ℕ) : ℝ) + (n : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
    rw [hden]
    field_simp
  have hterm2 : Tendsto (fun n : ℕ =>
      ((n + 1 : ℕ) : ℝ) ^ x *
        ((-1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) * gbinom (x - 1) (n + 1)))
      atTop (nhds 0) := by
    have h0 : Tendsto (fun n : ℕ =>
        ((1 : ℝ) / (2 * (n : ℝ) + 2)) *
          (((n + 1 : ℕ) : ℝ) ^ x * ((-1 : ℝ) ^ (n + 1) * gbinom (x - 1) (n + 1))))
        atTop (nhds (0 * (1 / Real.Gamma (1 - x)))) :=
      hinv2n2.mul (hg.comp (tendsto_add_atTop_nat 1))
    simp only [zero_mul] at h0
    refine h0.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n _
    have hden : ((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 2 := by push_cast; ring
    rw [hden]
    ring
  have hSprev : Tendsto (fun n : ℕ => S (x - 1) (n + 1)) atTop (nhds L) :=
    hprev.comp (tendsto_add_atTop_nat 1)
  have hcomb : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ x * ((-1 : ℝ) ^ n * gbinom (x - 1) n) +
      x * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ x) *
        (S (x - 1) (n + 1) -
          ((n + 1 : ℕ) : ℝ) ^ x * ((-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) + n) * gbinom (x - 1) n) -
          ((n + 1 : ℕ) : ℝ) ^ x *
            ((-1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) *
              gbinom (x - 1) (n + 1))))
      atTop (nhds (1 / Real.Gamma (1 - x) + x * 1 * (L - 0 - 0))) :=
    hg.add ((tendsto_const_nhds.mul (tendsto_div_add_one_rpow x)).mul
      ((hSprev.sub hterm1).sub hterm2))
  simp only [mul_one, sub_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  unfold S
  have hrpow : (n : ℝ) ^ (x + 1) = (n : ℝ) ^ x * (n : ℝ) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]
  rw [hrpow, mul_assoc ((n : ℝ) ^ x) (n : ℝ), sum_recurrence x n hn, mul_add]
  congr 1
  have hsub1 : (x - 1) + 1 = x := by ring
  rw [hsub1, Finset.sum_range_succ, Finset.sum_range_succ]
  have hpow_div : ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ x * ((n + 1 : ℕ) : ℝ) ^ x = (n : ℝ) ^ x := by
    rw [Real.div_rpow (le_of_lt hn_pos) (le_of_lt hn1_pos)]
    have hne : ((n + 1 : ℕ) : ℝ) ^ x ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn1_pos x)
    field_simp
  have hclean :
      ((n + 1 : ℕ) : ℝ) ^ x *
          ((∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (x - 1) j +
            (-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) + n) * gbinom (x - 1) n) +
            (-1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) *
              gbinom (x - 1) (n + 1)) -
        ((n + 1 : ℕ) : ℝ) ^ x * ((-1 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) + n) * gbinom (x - 1) n) -
        ((n + 1 : ℕ) : ℝ) ^ x *
          ((-1 : ℝ) ^ (n + 1) / (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) *
            gbinom (x - 1) (n + 1)) =
      ((n + 1 : ℕ) : ℝ) ^ x *
        ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (x - 1) j := by
    ring
  rw [hclean]
  calc
    x * ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ x *
        (((n + 1 : ℕ) : ℝ) ^ x *
          ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (x - 1) j)
      = x * (((n : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ x * ((n + 1 : ℕ) : ℝ) ^ x) *
          ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (x - 1) j := by
          ring
    _ = (n : ℝ) ^ x *
        (x * ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / (((n + 1 : ℕ) : ℝ) + j) * gbinom (x - 1) j) := by
        rw [hpow_div]; ring

/-! ### Part 5: Digamma recurrence, monotonicity, and functional equation for `hadamardH` -/

private lemma psi_add_one {z : ℝ} (hz : ∀ m : ℕ, z ≠ -(m : ℝ)) :
    psi (z + 1) = psi z + 1 / z := by
  have hz0 : z ≠ 0 := by simpa using hz 0
  have hGne : Real.Gamma z ≠ 0 := Real.Gamma_ne_zero hz
  have hdiff : DifferentiableAt ℝ Real.Gamma z := Real.differentiableAt_Gamma hz
  have hfeq : (fun w : ℝ => Real.Gamma (w + 1)) =ᶠ[𝓝 z] (fun w : ℝ => w * Real.Gamma w) := by
    filter_upwards [eventually_ne_nhds hz0] with w hw
    exact Real.Gamma_add_one hw
  have hderiv1 : HasDerivAt (fun w : ℝ => Real.Gamma (w + 1)) (deriv Real.Gamma (z + 1)) z := by
    have hdiff1 : DifferentiableAt ℝ Real.Gamma (z + 1) := by
      refine Real.differentiableAt_Gamma fun m => ?_
      intro heq
      cases m with
      | zero =>
        have : z = -((1 : ℕ) : ℝ) := by simp only [Nat.cast_zero, neg_zero, Nat.cast_one] at heq ⊢; linarith
        exact hz 1 this
      | succ m =>
        have : z = -((m + 2 : ℕ) : ℝ) := by push_cast at heq ⊢; linarith
        exact hz (m + 2) this
    have hc := hdiff1.hasDerivAt.comp z ((hasDerivAt_id z).add_const (1 : ℝ))
    simpa [Function.comp_def] using hc
  have hderiv2 : HasDerivAt (fun w : ℝ => w * Real.Gamma w)
      (1 * Real.Gamma z + z * deriv Real.Gamma z) z :=
    (hasDerivAt_id z).mul hdiff.hasDerivAt
  have heq_deriv : deriv Real.Gamma (z + 1) = Real.Gamma z + z * deriv Real.Gamma z := by
    have := (hderiv1.congr_of_eventuallyEq hfeq.symm).unique hderiv2
    linarith
  unfold psi
  rw [heq_deriv, Real.Gamma_add_one hz0]
  field_simp
  ring

private lemma psi_add_nat_sub {w z : ℝ} (hw : 0 < w) (hz : 0 < z) (N : ℕ) :
    ∑ m ∈ Finset.range N, (1 / (w + m) - 1 / (z + m)) =
      (psi z - psi w) - (psi (z + N) - psi (w + N)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : ∀ k : ℕ, w + (N : ℝ) ≠ -(k : ℝ) := fun k => by
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]
    have h2 : ∀ k : ℕ, z + (N : ℝ) ≠ -(k : ℝ) := fun k => by
      linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) k]
    have hw1 : psi (w + ((N + 1 : ℕ) : ℝ)) = psi (w + N) + 1 / (w + N) := by
      have : w + ((N + 1 : ℕ) : ℝ) = (w + N) + 1 := by push_cast; ring
      rw [this, psi_add_one h1]
    have hz1 : psi (z + ((N + 1 : ℕ) : ℝ)) = psi (z + N) + 1 / (z + N) := by
      have : z + ((N + 1 : ℕ) : ℝ) = (z + N) + 1 := by push_cast; ring
      rw [this, psi_add_one h2]
    rw [hw1, hz1]
    ring

private lemma monotoneOn_psi_Ioi : MonotoneOn psi (Set.Ioi 0) := by
  have hconv : ConvexOn ℝ (Set.Ioi 0) (Real.log ∘ Real.Gamma) := Real.convexOn_log_Gamma
  have hdiff : ∀ t ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ (Real.log ∘ Real.Gamma) t := by
    intro t ht
    have hGpos : 0 < Real.Gamma t := Real.Gamma_pos_of_pos ht
    have hGd : DifferentiableAt ℝ Real.Gamma t :=
      Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m, Set.mem_Ioi.mp ht]
    exact (Real.differentiableAt_log (ne_of_gt hGpos)).comp t hGd
  have hmono := hconv.monotoneOn_deriv hdiff
  intro a ha b hb hab
  have hda : deriv (Real.log ∘ Real.Gamma) a = psi a := by
    have hGne : Real.Gamma a ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos ha)
    have hGd : DifferentiableAt ℝ Real.Gamma a :=
      Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m, Set.mem_Ioi.mp ha]
    exact ((Real.hasDerivAt_log hGne).comp a hGd.hasDerivAt).deriv.trans (by simp [psi, div_eq_inv_mul])
  have hdb : deriv (Real.log ∘ Real.Gamma) b = psi b := by
    have hGne : Real.Gamma b ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos hb)
    have hGd : DifferentiableAt ℝ Real.Gamma b :=
      Real.differentiableAt_Gamma fun m => by linarith [Nat.cast_nonneg (α := ℝ) m, Set.mem_Ioi.mp hb]
    exact ((Real.hasDerivAt_log hGne).comp b hGd.hasDerivAt).deriv.trans (by simp [psi, div_eq_inv_mul])
  rw [← hda, ← hdb]
  exact hmono ha hb hab

private lemma hadamardH_succ {x : ℝ} (hx : ∀ k : ℤ, x ≠ (k : ℝ)) :
    hadamardH (x + 1) = 1 / Real.Gamma (1 - x) + x * hadamardH x := by
  have hx0 : x ≠ 0 := by simpa using hx 0
  have hnx : ∀ m : ℕ, -x ≠ -(m : ℝ) := fun m heq => hx (m : ℤ) (by push_cast; linarith)
  have hhalf : ∀ m : ℕ, -x / 2 ≠ -(m : ℝ) := fun m heq =>
    hx (2 * m : ℤ) (by push_cast; linarith)
  have hGne : Real.Gamma (-x) ≠ 0 := Real.Gamma_ne_zero hnx
  have hG1 : Real.Gamma (1 - x) = (-x) * Real.Gamma (-x) := by
    have : (1 - x) = (-x) + 1 := by ring
    rw [this, Real.Gamma_add_one (neg_ne_zero.mpr hx0)]
  have hpsi : psi (1 - x / 2) = psi (-x / 2) + 1 / (-x / 2) := by
    have : (1 - x / 2) = (-x / 2) + 1 := by ring
    rw [this, psi_add_one hhalf]
  unfold hadamardH
  have ha1 : 1 - (x + 1) / 2 = (1 - x) / 2 := by ring
  have ha2 : (1 - (x + 1)) / 2 = -x / 2 := by ring
  have ha3 : 1 - (x + 1) = -x := by ring
  rw [ha1, ha2, ha3, hG1, hpsi]
  field_simp
  ring

/-! ### Part 6: Base case `a ≥ 1` (`x = -a ≤ -1`) via Riemann sum and alternating integral -/

private lemma integral_eq_psi_sub {a : ℝ} (ha : 1 ≤ a) :
    ∫ u in (0 : ℝ)..1, u ^ (a - 1) / (1 + u) =
      (psi ((a + 1) / 2) - psi (a / 2)) / 2 := by
  have ha_pos : 0 < a := by linarith
  -- Limit 1: integral is limit of finite geometric partial sums
  have hlim1 : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.range N, (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)))
      atTop (nhds (∫ u in (0 : ℝ)..1, u ^ (a - 1) / (1 + u))) := by
    have hdiff : ∀ N : ℕ,
        (∫ u in (0 : ℝ)..1, u ^ (a - 1) / (1 + u)) -
          ∑ m ∈ Finset.range N, (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)) =
        ∫ u in (0 : ℝ)..1, u ^ (a - 1 + 2 * (N : ℝ)) / (1 + u) := by
      intro N
      have hterm : ∀ m : ℕ,
          (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)) =
            ∫ u in (0 : ℝ)..1, (u ^ (a - 1 + 2 * (m : ℝ)) - u ^ (a - 1 + (2 * (m : ℝ) + 1))) := by
        intro m
        have hi1 : ∫ u in (0 : ℝ)..1, u ^ (a - 1 + 2 * (m : ℝ)) = 1 / (a + 2 * (m : ℝ)) := by
          rw [integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) m] : -1 < a - 1 + 2 * (m : ℝ)))]
          have h1 : a - 1 + 2 * (m : ℝ) + 1 = a + 2 * (m : ℝ) := by ring
          rw [h1, Real.one_rpow, Real.zero_rpow (by positivity), sub_zero]
        have hi2 : ∫ u in (0 : ℝ)..1, u ^ (a - 1 + (2 * (m : ℝ) + 1)) =
            1 / (a + 2 * (m : ℝ) + 1) := by
          rw [integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) m] :
            -1 < a - 1 + (2 * (m : ℝ) + 1)))]
          have h1 : a - 1 + (2 * (m : ℝ) + 1) + 1 = a + 2 * (m : ℝ) + 1 := by ring
          rw [h1, Real.one_rpow, Real.zero_rpow (by positivity), sub_zero]
        have hc1 : ContinuousOn (fun u : ℝ => u ^ (a - 1 + 2 * (m : ℝ))) (Set.uIcc 0 1) := by
          intro u _
          exact (Real.continuousAt_rpow_const u _ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) m]))).continuousWithinAt
        have hc2 : ContinuousOn (fun u : ℝ => u ^ (a - 1 + (2 * (m : ℝ) + 1))) (Set.uIcc 0 1) := by
          intro u _
          exact (Real.continuousAt_rpow_const u _ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) m]))).continuousWithinAt
        rw [intervalIntegral.integral_sub (hc1.intervalIntegrable) (hc2.intervalIntegrable), hi1, hi2]
      have hsum_int : ∑ m ∈ Finset.range N, (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)) =
          ∫ u in (0 : ℝ)..1, ∑ m ∈ Finset.range N,
            (u ^ (a - 1 + 2 * (m : ℝ)) - u ^ (a - 1 + (2 * (m : ℝ) + 1))) := by
        rw [intervalIntegral.integral_finsetSum]
        · exact Finset.sum_congr rfl fun m _ => hterm m
        · intro m _
          have hc1 : ContinuousOn (fun u : ℝ => u ^ (a - 1 + 2 * (m : ℝ))) (Set.uIcc 0 1) := by
            intro u _
            exact (Real.continuousAt_rpow_const u _ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) m]))).continuousWithinAt
          have hc2 : ContinuousOn (fun u : ℝ => u ^ (a - 1 + (2 * (m : ℝ) + 1))) (Set.uIcc 0 1) := by
            intro u _
            exact (Real.continuousAt_rpow_const u _ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) m]))).continuousWithinAt
          exact (hc1.sub hc2).intervalIntegrable
      rw [hsum_int]
      have hcf : ContinuousOn (fun u : ℝ => u ^ (a - 1) / (1 + u)) (Set.uIcc 0 1) := by
        intro u hu
        rw [Set.uIcc_of_le zero_le_one] at hu
        have hc1 : ContinuousWithinAt (fun u : ℝ => u ^ (a - 1)) (Set.uIcc 0 1) u :=
          (Real.continuousAt_rpow_const u _ (Or.inr (by linarith))).continuousWithinAt
        have hc2 : ContinuousWithinAt (fun u : ℝ => 1 + u) (Set.uIcc 0 1) u :=
          (continuous_const.add continuous_id).continuousWithinAt
        exact hc1.div hc2 (by linarith [hu.1])
      have hcs : ContinuousOn (fun u : ℝ => ∑ m ∈ Finset.range N,
          (u ^ (a - 1 + 2 * (m : ℝ)) - u ^ (a - 1 + (2 * (m : ℝ) + 1)))) (Set.uIcc 0 1) := by
        refine continuousOn_finsetSum _ fun m _ => ?_
        have hc1 : ContinuousOn (fun u : ℝ => u ^ (a - 1 + 2 * (m : ℝ))) (Set.uIcc 0 1) := by
          intro u _
          exact (Real.continuousAt_rpow_const u _ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) m]))).continuousWithinAt
        have hc2 : ContinuousOn (fun u : ℝ => u ^ (a - 1 + (2 * (m : ℝ) + 1))) (Set.uIcc 0 1) := by
          intro u _
          exact (Real.continuousAt_rpow_const u _ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) m]))).continuousWithinAt
        exact hc1.sub hc2
      rw [← intervalIntegral.integral_sub hcf.intervalIntegrable hcs.intervalIntegrable]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have h1u : 1 + u ≠ 0 := by linarith [hu.1]
      have hgeom : (1 + u) * ∑ m ∈ Finset.range N,
          (u ^ (a - 1 + 2 * (m : ℝ)) - u ^ (a - 1 + (2 * (m : ℝ) + 1))) =
          u ^ (a - 1) - u ^ (a - 1 + 2 * (N : ℝ)) := by
        clear hsum_int hcf hcs
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          have hpow1 : u * u ^ (a - 1 + 2 * (N : ℝ)) = u ^ (a - 1 + (2 * (N : ℝ) + 1)) := by
            rcases eq_or_lt_of_le hu.1 with rfl | hupos
            · rw [zero_mul, Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) N])]
            · rw [← Real.rpow_one_add' (le_of_lt hupos) (by linarith [Nat.cast_nonneg (α := ℝ) N])]
              congr 1; ring
          have hpow2 : u * u ^ (a - 1 + (2 * (N : ℝ) + 1)) =
              u ^ (a - 1 + 2 * ((N + 1 : ℕ) : ℝ)) := by
            rcases eq_or_lt_of_le hu.1 with rfl | hupos
            · rw [zero_mul, Real.zero_rpow (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) N])]
            · rw [← Real.rpow_one_add' (le_of_lt hupos) (by linarith [Nat.cast_nonneg (α := ℝ) N])]
              congr 1; push_cast; ring
          linarith
      field_simp
      linarith
    have hrem : Tendsto (fun N : ℕ => ∫ u in (0 : ℝ)..1, u ^ (a - 1 + 2 * (N : ℝ)) / (1 + u))
        atTop (nhds 0) := by
      have hden_lim : Tendsto (fun N : ℕ => (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).atTop_add
            tendsto_const_nhds)
      refine squeeze_zero (fun N => ?_) (fun N => ?_) hden_lim
      · refine intervalIntegral.integral_nonneg zero_le_one fun u hu => ?_
        exact div_nonneg (Real.rpow_nonneg hu.1 _) (by linarith [hu.1])
      · have hle : ∫ u in (0 : ℝ)..1, u ^ (a - 1 + 2 * (N : ℝ)) / (1 + u) ≤
            ∫ u in (0 : ℝ)..1, u ^ (2 * (N : ℝ)) := by
          have hc1 : ContinuousOn (fun u : ℝ => u ^ (a - 1 + 2 * (N : ℝ)) / (1 + u)) (Set.uIcc 0 1) := by
            intro u hu
            rw [Set.uIcc_of_le zero_le_one] at hu
            exact ((Real.continuousAt_rpow_const u _ (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) N]))).continuousWithinAt).div
              (continuous_const.add continuous_id).continuousWithinAt (by linarith [hu.1])
          have hc2 : ContinuousOn (fun u : ℝ => u ^ (2 * (N : ℝ))) (Set.uIcc 0 1) := by
            intro u _
            exact (Real.continuousAt_rpow_const u _ (Or.inr (by positivity))).continuousWithinAt
          refine intervalIntegral.integral_mono_on zero_le_one hc1.intervalIntegrable hc2.intervalIntegrable
            fun u hu => ?_
          have h1 : u ^ (a - 1 + 2 * (N : ℝ)) / (1 + u) ≤ u ^ (a - 1 + 2 * (N : ℝ)) :=
            div_le_self (Real.rpow_nonneg hu.1 _) (by linarith [hu.1])
          have h2 : u ^ (a - 1 + 2 * (N : ℝ)) ≤ u ^ (2 * (N : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge' hu.1 hu.2 (by positivity) (by linarith)
          exact le_trans h1 h2
        have heval : ∫ u in (0 : ℝ)..1, u ^ (2 * (N : ℝ)) = 1 / (2 * (N : ℝ) + 1) := by
          rw [integral_rpow (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) N] : -1 < 2 * (N : ℝ))),
            Real.one_rpow, Real.zero_rpow (by positivity), sub_zero]
        linarith
    have hsub := (tendsto_const_nhds (x := ∫ u in (0 : ℝ)..1, u ^ (a - 1) / (1 + u))).sub hrem
    rw [sub_zero] at hsub
    refine hsub.congr fun N => ?_
    linarith [hdiff N]
  -- Limit 2: same partial sum tends to (psi ((a + 1) / 2) - psi (a / 2)) / 2
  have hlim2 : Tendsto (fun N : ℕ =>
      ∑ m ∈ Finset.range N, (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)))
      atTop (nhds ((psi ((a + 1) / 2) - psi (a / 2)) / 2)) := by
    have hpsidiff : Tendsto (fun N : ℕ => psi ((a + 1) / 2 + N) - psi (a / 2 + N))
        atTop (nhds 0) := by
      have hden_lim : Tendsto (fun N : ℕ => (1 : ℝ) / (a / 2 + (N : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_left _ (a / 2) tendsto_natCast_atTop_atTop)
      refine squeeze_zero (fun N => ?_) (fun N => ?_) hden_lim
      · have hle : psi (a / 2 + N) ≤ psi ((a + 1) / 2 + N) :=
          monotoneOn_psi_Ioi (Set.mem_Ioi.mpr (by positivity))
            (Set.mem_Ioi.mpr (by positivity)) (by linarith)
        linarith
      · have hle : psi ((a + 1) / 2 + N) ≤ psi (a / 2 + N + 1) :=
          monotoneOn_psi_Ioi (Set.mem_Ioi.mpr (by positivity))
            (Set.mem_Ioi.mpr (by positivity)) (by linarith)
        have hstep : psi (a / 2 + N + 1) = psi (a / 2 + N) + 1 / (a / 2 + N) :=
          psi_add_one fun m => by linarith [Nat.cast_nonneg (α := ℝ) N, Nat.cast_nonneg (α := ℝ) m]
        linarith
    have h2 := ((tendsto_const_nhds (x := psi ((a + 1) / 2) - psi (a / 2))).sub hpsidiff).div_const 2
    rw [sub_zero] at h2
    refine h2.congr fun N => ?_
    have hsum := psi_add_nat_sub (w := a / 2) (z := (a + 1) / 2) (by positivity) (by positivity) N
    have hterm : ∑ m ∈ Finset.range N, (1 / (a + 2 * (m : ℝ)) - 1 / (a + 2 * (m : ℝ) + 1)) =
        (∑ m ∈ Finset.range N, (1 / (a / 2 + (m : ℝ)) - 1 / ((a + 1) / 2 + (m : ℝ)))) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : a + 2 * (m : ℝ) ≠ 0 := by positivity
      have h2 : a + 2 * (m : ℝ) + 1 ≠ 0 := by positivity
      have h3 : a / 2 + (m : ℝ) ≠ 0 := by positivity
      have h4 : (a + 1) / 2 + (m : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [hterm, hsum]
  exact tendsto_nhds_unique hlim1 hlim2

private lemma tendsto_riemann_sum {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)))
      atTop (nhds (∫ u in (0 : ℝ)..1, f u)) := by
  have huc : UniformContinuousOn f (Set.Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδ_spec⟩ := huc (ε / 2) (half_pos hε)
  refine ⟨max 1 (Nat.ceil (1 / δ) + 1), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have h1n_lt : (1 : ℝ) / (n : ℝ) < δ := by
    have hgt : 1 / δ < (n : ℝ) := by
      have : Nat.ceil (1 / δ) < n := lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr this)
    rwa [div_lt_iff₀ hn_pos, ← div_lt_iff₀' hδ]
  -- Split integral into n pieces [(k-1)/n, k/n] for k = 1..n
  have hint_split : ∫ u in (0 : ℝ)..1, f u =
      ∑ k ∈ Finset.range n, ∫ u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), f u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals
      (μ := MeasureTheory.volume)
      (a := fun k : ℕ => (k : ℝ) / (n : ℝ)) (n := n) (f := f) (fun k hk => ?_)
    · simp only [Nat.cast_zero, zero_div, div_self (ne_of_gt hn_pos)] at h
      exact h.symm
    · refine (hf.mono ?_).intervalIntegrable
      rw [Set.uIcc_of_le (by gcongr; exact Nat.le_succ k)]
      intro u hu
      refine ⟨le_trans (by positivity) hu.1, le_trans hu.2 ?_⟩
      rw [div_le_one hn_pos]
      exact Nat.cast_le.mpr hk
  have hsum_eq : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ)) =
      ∑ k ∈ Finset.range n, ∫ _u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
        f (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [Finset.mul_sum]
    have hbij : ∑ k ∈ Finset.Icc 1 n, (1 / (n : ℝ)) * f ((k : ℝ) / (n : ℝ)) =
        ∑ k ∈ Finset.range n, (1 / (n : ℝ)) * f (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro b hb; simp only [Finset.mem_range] at hb
        exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have : k - 1 + 1 = k := by omega
        rw [this]
    rw [hbij]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : (((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ)) = 1 / (n : ℝ) := by
      push_cast; ring
    rw [hlen]
  rw [Real.dist_eq, hsum_eq, hint_split, ← Finset.sum_sub_distrib]
  have hle : |∑ k ∈ Finset.range n,
      ((∫ _u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
          f (((k + 1 : ℕ) : ℝ) / (n : ℝ))) -
        ∫ u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), f u)| ≤ ε / 2 := by
    calc
      |∑ k ∈ Finset.range n,
          ((∫ _u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
              f (((k + 1 : ℕ) : ℝ) / (n : ℝ))) -
            ∫ u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), f u)|
        ≤ ∑ k ∈ Finset.range n,
            |(∫ _u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)),
                f (((k + 1 : ℕ) : ℝ) / (n : ℝ))) -
              ∫ u in ((k : ℝ) / (n : ℝ))..(((k + 1 : ℕ) : ℝ) / (n : ℝ)), f u| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.range n, (ε / 2) * (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hab : (k : ℝ) / (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (n : ℝ) := by
            gcongr; exact Nat.le_succ k
          have hint1 : IntervalIntegrable (fun _ => f (((k + 1 : ℕ) : ℝ) / (n : ℝ)))
              MeasureTheory.volume ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)) :=
            intervalIntegrable_const
          have hint2 : IntervalIntegrable f MeasureTheory.volume
              ((k : ℝ) / (n : ℝ)) (((k + 1 : ℕ) : ℝ) / (n : ℝ)) := by
            refine (hf.mono ?_).intervalIntegrable
            rw [Set.uIcc_of_le hab]
            intro u hu
            exact ⟨le_trans (by positivity) hu.1,
              le_trans hu.2 ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk))⟩
          rw [← intervalIntegral.integral_sub hint1 hint2]
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
            (a := (k : ℝ) / (n : ℝ)) (b := ((k + 1 : ℕ) : ℝ) / (n : ℝ))
            (f := fun u => f (((k + 1 : ℕ) : ℝ) / (n : ℝ)) - f u) ?_
          · have hlen : |((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ)| = 1 / (n : ℝ) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hab)]
              push_cast; ring
            rw [Real.norm_eq_abs, hlen] at hnorm
            exact hnorm
          · intro u hu
            rw [Set.uIoc_of_le hab] at hu
            have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨le_trans (by positivity) (le_of_lt hu.1),
                le_trans hu.2 ((div_le_one hn_pos).mpr (Nat.cast_le.mpr hk))⟩
            have hkn_mem : ((k + 1 : ℕ) : ℝ) / (n : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
              ⟨by positivity, (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk)⟩
            have hdist : dist (((k + 1 : ℕ) : ℝ) / (n : ℝ)) u < δ := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.2)]
              have : ((k + 1 : ℕ) : ℝ) / (n : ℝ) - u <
                  ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ) := by linarith [hu.1]
              have hlen : ((k + 1 : ℕ) : ℝ) / (n : ℝ) - (k : ℝ) / (n : ℝ) = 1 / (n : ℝ) := by
                push_cast; ring
              linarith
            have h := hδ_spec _ hkn_mem _ hu_mem hdist
            rw [Real.norm_eq_abs]
            exact le_of_lt (by simpa [Real.dist_eq] using h)
      _ = ε / 2 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp
  linarith

private lemma tendsto_cesaro_zero {u : ℕ → ℝ} (hu : Tendsto u atTop (nhds 0)) :
    Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, |u k|) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  set B : ℝ := ∑ k ∈ Finset.Icc 1 N, |u k| with hB_def
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨max (N + 1) (Nat.ceil (2 * B / ε) + 1), fun n hn => ?_⟩
  have hnN : N + 1 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _))]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 N ∪ Finset.Icc (N + 1) n := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc] at hk1 hk2
    omega
  rw [hsplit, Finset.sum_union hdisj, mul_add]
  have hpart1 : (1 / (n : ℝ)) * B < ε / 2 := by
    have hgt : 2 * B / ε < (n : ℝ) := by
      have : Nat.ceil (2 * B / ε) < n :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hn)
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr this)
    rw [one_div, inv_mul_lt_iff₀ hn_pos]
    have := (div_lt_iff₀ hε).mp hgt
    linarith
  have hpart2 : (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (N + 1) n, |u k| ≤ ε / 2 := by
    have hsum_le : ∑ k ∈ Finset.Icc (N + 1) n, |u k| ≤ ∑ _k ∈ Finset.Icc (N + 1) n, (ε / 2) := by
      refine Finset.sum_le_sum fun k hk => ?_
      simp only [Finset.mem_Icc] at hk
      have h := hN k (by omega)
      rw [Real.dist_eq, sub_zero] at h
      exact le_of_lt h
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
    have hcard : ((Finset.Icc (N + 1) n).card : ℝ) ≤ (n : ℝ) := by
      rw [Nat.card_Icc]; exact Nat.cast_le.mpr (by omega)
    calc
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc (N + 1) n, |u k|
        ≤ (1 / (n : ℝ)) * (((Finset.Icc (N + 1) n).card : ℝ) * (ε / 2)) := by
          exact mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * (ε / 2)) := by
          gcongr
      _ = ε / 2 := by field_simp
  linarith

private lemma tendsto_S_neg {a : ℝ} (ha : 1 ≤ a) :
    Tendsto (S (-a)) atTop (nhds (hadamardH (-a + 1))) := by
  have ha_pos : 0 < a := by linarith
  have hane : ∀ m : ℕ, a ≠ -(m : ℝ) := fun m => by linarith [Nat.cast_nonneg (α := ℝ) m]
  set L : ℝ := 1 / Real.Gamma a with hL_def
  set f : ℝ → ℝ := fun u => u ^ (a - 1) / (1 + u) with hf_def
  set c : ℕ → ℝ := fun k => (k : ℝ) ^ (1 - a) * ((-1 : ℝ) ^ k * gbinom (-a) k) with hc_def
  have hc_lim : Tendsto c atTop (nhds L) := tendsto_rpow_mul_neg_one_pow_gbinom a hane
  have hf_cont : ContinuousOn f (Set.Icc 0 1) := by
    intro u hu
    have hc1 : ContinuousWithinAt (fun u : ℝ => u ^ (a - 1)) (Set.Icc 0 1) u :=
      (Real.continuousAt_rpow_const u _ (Or.inr (by linarith))).continuousWithinAt
    have hc2 : ContinuousWithinAt (fun u : ℝ => 1 + u) (Set.Icc 0 1) u :=
      (continuous_const.add continuous_id).continuousWithinAt
    exact hc1.div hc2 (by linarith [hu.1])
  have hriem : Tendsto (fun n : ℕ => L * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ))))
      atTop (nhds (L * ∫ u in (0 : ℝ)..1, f u)) :=
    tendsto_const_nhds.mul (tendsto_riemann_sum hf_cont)
  have herr : Tendsto (fun n : ℕ =>
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (c k - L) * f ((k : ℝ) / (n : ℝ)))
      atTop (nhds 0) := by
    have hces : Tendsto (fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, |c k - L|)
        atTop (nhds 0) :=
      tendsto_cesaro_zero (by simpa using hc_lim.sub (tendsto_const_nhds (x := L)))
    refine squeeze_zero_norm' (a := fun n : ℕ => (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, |c k - L|)
      ?_ hces
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
    simp only [Finset.mem_Icc] at hk
    have hu0 : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ) := by positivity
    have hu1 : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr hk.2)
    have hf0 : 0 ≤ f ((k : ℝ) / (n : ℝ)) := div_nonneg (Real.rpow_nonneg hu0 _) (by linarith)
    have hf1 : f ((k : ℝ) / (n : ℝ)) ≤ 1 := by
      have hpow : ((k : ℝ) / (n : ℝ)) ^ (a - 1) ≤ 1 :=
        Real.rpow_le_one hu0 hu1 (by linarith)
      exact (div_le_one (by linarith)).mpr (by linarith)
    rw [abs_mul, abs_of_nonneg hf0]
    exact mul_le_of_le_one_right (abs_nonneg _) hf1
  have hk0 : Tendsto (fun n : ℕ => (n : ℝ) ^ (-a)) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop ha_pos |>.comp tendsto_natCast_atTop_atTop
  have htotal : Tendsto (fun n : ℕ =>
      (n : ℝ) ^ (-a) +
      L * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ))) +
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (c k - L) * f ((k : ℝ) / (n : ℝ)))
      atTop (nhds (0 + L * (∫ u in (0 : ℝ)..1, f u) + 0)) :=
    (hk0.add hriem).add herr
  have htarget : 0 + L * (∫ u in (0 : ℝ)..1, f u) + 0 = hadamardH (-a + 1) := by
    rw [zero_add, add_zero, hL_def, integral_eq_psi_sub ha]
    unfold hadamardH
    have h1 : 1 - (-a + 1) / 2 = (a + 1) / 2 := by ring
    have h2 : (1 - (-a + 1)) / 2 = a / 2 := by ring
    have h3 : 1 - (-a + 1) = a := by ring
    rw [h1, h2, h3]
    ring
  rw [htarget] at htotal
  refine htotal.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hcomb : L * ((1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) / (n : ℝ))) +
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, (c k - L) * f ((k : ℝ) / (n : ℝ)) =
      (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 n, c k * f ((k : ℝ) / (n : ℝ)) := by
    rw [← mul_assoc, mul_comm L (1 / (n : ℝ)), mul_assoc, ← mul_add,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [add_assoc, hcomb]
  unfold S
  rw [Finset.sum_range_succ']
  simp only [pow_zero, Nat.cast_zero, add_zero, gbinom_zero, mul_one]
  rw [mul_add]
  have hterm0 : (n : ℝ) ^ (-a) = (n : ℝ) ^ (-a + 1) * (1 / (n : ℝ)) := by
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    rw [Real.rpow_add hn_pos, Real.rpow_one]
    field_simp
  rw [add_comm ((n : ℝ) ^ (-a)), hterm0]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_Icc] at hk; simp only [Finset.mem_range]; omega
  · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
  · intro b hb; simp only [Finset.mem_range] at hb
    exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    have hk1 : k - 1 + 1 = k := by omega
    rw [hk1]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk.1
    simp only [hc_def, hf_def]
    rw [Real.div_rpow (le_of_lt hk_pos) (le_of_lt hn_pos)]
    have hkn : (k : ℝ) ^ (1 - a) * (k : ℝ) ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hk_pos]
      have : (1 - a) + (a - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hnn : (n : ℝ) ^ (-a + 1) * (n : ℝ) ^ (a - 1) = 1 := by
      rw [← Real.rpow_add hn_pos]
      have : (-a + 1) + (a - 1) = 0 := by ring
      rw [this, Real.rpow_zero]
    have hna : (n : ℝ) ^ (a - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hn_pos _)
    have hden : 1 + (k : ℝ) / (n : ℝ) = ((n : ℝ) + (k : ℝ)) / (n : ℝ) := by field_simp
    rw [hden]
    have hnk : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    calc
      1 / (n : ℝ) * ((k : ℝ) ^ (1 - a) * ((-1 : ℝ) ^ k * gbinom (-a) k) *
          ((k : ℝ) ^ (a - 1) / (n : ℝ) ^ (a - 1) / (((n : ℝ) + (k : ℝ)) / (n : ℝ))))
        = ((k : ℝ) ^ (1 - a) * (k : ℝ) ^ (a - 1)) * (1 / (n : ℝ) ^ (a - 1)) *
            ((-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom (-a) k) := by
          field_simp
      _ = (n : ℝ) ^ (-a + 1) * ((-1 : ℝ) ^ k / ((n : ℝ) + (k : ℝ)) * gbinom (-a) k) := by
          rw [hkn, one_mul]
          have : (1 : ℝ) / (n : ℝ) ^ (a - 1) = (n : ℝ) ^ (-a + 1) := by
            rw [div_eq_iff hna, hnn]
          rw [this]

/-! ### Part 7: Combining base case and upward induction for all `x ∉ ℕ` -/

private lemma tendsto_S_of_not_nat (x : ℝ) (hx : ∀ m : ℕ, x ≠ (m : ℝ)) :
    Tendsto (S x) atTop (nhds (hadamardH (x + 1))) := by
  by_cases hle : x ≤ -1
  · have h := tendsto_S_neg (a := -x) (by linarith)
    simpa [neg_neg] using h
  · push Not at hle
    -- Since -1 < x and x ∉ ℕ, x is not any integer
    have hnotint : ∀ k : ℤ, x ≠ (k : ℝ) := by
      intro k heq
      have hk : (0 : ℤ) ≤ k := by
        by_contra hlt
        push Not at hlt
        have hk_le : k ≤ -1 := by omega
        have : (k : ℝ) ≤ -1 := by exact_mod_cast hk_le
        linarith
      exact hx k.toNat (by rw [heq]; exact_mod_cast (Int.toNat_of_nonneg hk).symm)
    -- Shift down by N so that x - N ≤ -1, then induct upward
    set N : ℕ := Nat.ceil (x + 1)
    have hbase : x - (N : ℝ) ≤ -1 := by
      have hceil : x + 1 ≤ (N : ℝ) := Nat.le_ceil (x + 1)
      linarith
    have hind : ∀ j : ℕ, Tendsto (S (x - (N : ℝ) + (j : ℝ))) atTop
        (nhds (hadamardH (x - (N : ℝ) + (j : ℝ) + 1))) := by
      intro j
      induction j with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        have h := tendsto_S_neg (a := -(x - (N : ℝ))) (by linarith)
        simpa [neg_neg] using h
      | succ j ih =>
        have hstep_notint : ∀ k : ℤ, x - (N : ℝ) + ((j + 1 : ℕ) : ℝ) ≠ (k : ℝ) := by
          intro k heq
          refine hnotint (k + (N : ℤ) - ((j + 1 : ℕ) : ℤ)) ?_
          push_cast at heq ⊢; linarith
        have h1sub : ∀ m : ℕ, 1 - (x - (N : ℝ) + ((j + 1 : ℕ) : ℝ)) ≠ -(m : ℝ) := by
          intro m heq
          exact hstep_notint ((m : ℤ) + 1) (by push_cast at heq ⊢; linarith)
        have hprev_eq : (x - (N : ℝ) + ((j + 1 : ℕ) : ℝ)) - 1 = x - (N : ℝ) + (j : ℝ) := by
          push_cast; ring
        have hstep := tendsto_S_step (x := x - (N : ℝ) + ((j + 1 : ℕ) : ℝ)) h1sub
          (by rwa [hprev_eq])
        rw [← hprev_eq] at hstep
        simp only [sub_add_cancel] at hstep
        rw [← hadamardH_succ hstep_notint] at hstep
        exact hstep
    simpa using hind N

end OMAP_oeis_a398064

theorem OMA.solution : type_of% @OMA.S_oeis_a398064.main :=
  ⟨OMAP_oeis_a398064.tendsto_S_of_not_nat, OMAP_oeis_a398064.tendsto_S_nat⟩
