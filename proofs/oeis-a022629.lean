import OMAStatements.S_oeis_a022629
open Finset Nat Real

/- Copyright 2026 The Omega Institute
   SPDX-License-Identifier: Apache-2.0

   Adapted from The Omega Institute's October formalization, trureturing revision
   687878cf845802aba2692eeb304cb960d1306431, KotesovecA022629.lean.
   This version imports the registered statement, includes a factorial logarithm
   identity for the pinned Mathlib, and proves the board declaration.
   Václav Kotěšovec posed the conjecture. Le Duy Phuc independently proved a
   sharper estimate in Theorem 1 of the November 2026 paper on OEIS A022629.
   The Apache license and original notice accompany the code below. -/

open scoped BigOperators Topology
open Finset Polynomial Filter

namespace D5.S0.Asymptotics.GeneratingFunctions.KotesovecA022629

/-- The degree-n coefficient of the source's locally finite product. -/
noncomputable def a (n : ℕ) : ℕ :=
  (∏ k ∈ Finset.Icc 1 n,
    (1 + Polynomial.C (k ^ 1) * Polynomial.X ^ k : Polynomial ℕ)).coeff n

/-- The OEIS conjecture; the limit is along all natural indices. -/
def claim : Prop :=
  Filter.Tendsto
    (fun n : ℕ => log (a n : ℝ) / (sqrt ((n : ℝ) / 2) * (log (2 * (n : ℝ)) - 2)))
    Filter.atTop (nhds (1 : ℝ))

def partitions (n : ℕ) : Finset (Finset ℕ) :=
  ((Icc 1 n).powerset).filter (fun s => ∑ k ∈ s, k = n)

private theorem subset_monomial (r : ℕ) (s : Finset ℕ) :
    (∏ k ∈ s, (C (k ^ r) * X ^ k : Polynomial ℕ)) =
      C ((∏ k ∈ s, k) ^ r) * X ^ (∑ k ∈ s, k) := by
  rw [prod_mul_distrib, ← map_prod, prod_pow, prod_pow_eq_pow_sum]

private theorem coefficient_expansion (r n : ℕ) :
    ((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) = ∑ s ∈ partitions n, (∏ k ∈ s, k) ^ r := by
  classical
  unfold partitions
  rw [prod_one_add]
  simp_rw [subset_monomial, finsetSum_coeff, coeff_C_mul_X_pow]
  simp [sum_filter, eq_comm]


private theorem triangle_twice (m : ℕ) : 2 * (∑ k ∈ Icc 1 m, k) = m * (m + 1) := by
  have heq : (∑ k ∈ range (m + 1), k) = (∑ k ∈ Icc 1 m, k) := by
    simpa [Ico_add_one_right_eq_Icc] using
      (sum_range_eq_add_Ico (fun k : ℕ => k) (succ_pos m))
  have h := sum_range_id_mul_two (m + 1)
  rw [heq] at h
  simpa [mul_comm] using h

private theorem cardinal_triangle_le (s : Finset ℕ) (hp : ∀ k ∈ s, 1 ≤ k) :
    s.card * (s.card + 1) ≤ 2 * ∑ k ∈ s, k := by
  classical
  have hl : ∀ k ∈ s.map (castEmbedding : ℕ ↪ ℤ), (1 : ℤ) ≤ k := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hk
    change (1 : ℤ) ≤ (j : ℤ)
    exact_mod_cast hp j hj
  have h := sum_range_le_sum hl
  simp only [card_map, sum_map, castEmbedding_apply] at h
  have hnat : (∑ i ∈ range s.card, (1 + i)) ≤ ∑ k ∈ s, k := by
    have hc : ((∑ i ∈ range s.card, (1 + i) : ℕ) : ℤ) ≤
        ((∑ k ∈ s, k : ℕ) : ℤ) := by
      simpa only [cast_sum, cast_add, cast_one] using h
    exact_mod_cast hc
  have heq : (∑ i ∈ range s.card, (1 + i)) = (∑ k ∈ Icc 1 s.card, k) := by
    simpa [Nat.Ico_zero_eq_range, Ico_add_one_right_eq_Icc, add_comm] using
      (sum_Ico_add' (fun k : ℕ => k) 0 s.card 1)
  rw [heq] at hnat
  have ht := triangle_twice s.card
  omega

private def index (n : ℕ) : ℕ := findGreatest (fun m => (∑ k ∈ Icc 1 m, k) ≤ n) n

private theorem index_spec (n : ℕ) : (∑ k ∈ Icc 1 (index n), k) ≤ n := by
  exact findGreatest_spec (P := fun m => (∑ k ∈ Icc 1 m, k) ≤ n) (m := 0)
    (zero_le n) (by simp)

private theorem index_pos (n : ℕ) (hn : 1 ≤ n) : 1 ≤ index n := by
  exact le_findGreatest hn (by simpa using hn)

private theorem triangle_ge (m : ℕ) : m ≤ (∑ k ∈ Icc 1 m, k) := by
  have h := triangle_twice m
  generalize (∑ k ∈ Icc 1 m, k) = t at *
  nlinarith

private theorem index_next (n : ℕ) : n < (∑ k ∈ Icc 1 (index n + 1), k) := by
  by_cases hb : index n + 1 ≤ n
  · exact lt_of_not_ge (findGreatest_is_greatest (P := fun m => (∑ k ∈ Icc 1 m, k) ≤ n) (n := n)
      (k := index n + 1) (lt_succ_self _) hb)
  · have hi := triangle_ge (index n + 1)
    omega

private theorem index_le (n : ℕ) : index n ≤ n := findGreatest_le n

private theorem exp_sum_bound (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (∑ k ∈ Icc 1 n, exp (-t * k)) ≤ 1 / t := by
  let q := exp (-t)
  have hqpos : 0 < q := exp_pos _
  have hqone : q < 1 := exp_lt_one_iff.mpr (by linarith)
  have hden : 0 < 1 - q := by linarith
  have hp (k : ℕ) : q ^ k = exp (-t * k) := by
    rw [← exp_nat_mul]
    congr 1
    ring
  have hg := geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) hqpos.le hqone
  simp_rw [hp] at hg
  rw [Ico_add_one_right_eq_Icc] at hg
  have he : (exp t - 1) * q = 1 - q := by
    dsimp only [q]
    rw [sub_mul, one_mul, ← exp_add, add_neg_cancel, exp_zero]
  have hsmall := mul_le_mul_of_nonneg_right (add_one_le_exp t) hqpos.le
  have hqt : t * q ≤ 1 - q := by nlinarith
  have hS : 0 ≤ ∑ k ∈ Icc 1 n, exp (-t * k) :=
    sum_nonneg (fun _ _ => (exp_pos _).le)
  have hgeom : (∑ k ∈ Icc 1 n, exp (-t * k)) * (1 - q) ≤ q := by
    have hh := (le_div_iff₀ hden).mp hg
    simpa only [cast_one, mul_one] using hh
  have hmul := mul_le_mul_of_nonneg_left hqt hS
  have hfinal : ((∑ k ∈ Icc 1 n, exp (-t * k)) * t) * q ≤ q := by
    nlinarith
  have hcancel := (le_div_iff₀ hqpos).mpr hfinal
  apply (le_div_iff₀ ht).mpr
  simpa only [div_self hqpos.ne'] using hcancel

private theorem count_exp_bound (n : ℕ) (t : ℝ) (ht : 0 < t) :
    ((partitions n).card : ℝ) * exp (-t * n) ≤ exp (1 / t) := by
  classical
  have hsum : ((partitions n).card : ℝ) * exp (-t * n) =
      ∑ s ∈ partitions n, ∏ k ∈ s, exp (-t * k) := by
    have hterm (s : Finset ℕ) (hs : s ∈ partitions n) :
        (∏ k ∈ s, exp (-t * k)) = exp (-t * n) := by
      rw [← exp_sum, ← mul_sum]
      have hn : ∑ k ∈ s, k = n := (mem_filter.mp hs).2
      rw [← cast_sum, hn]
    calc
      _ = ∑ _s ∈ partitions n, exp (-t * n) := by simp
      _ = _ := sum_congr rfl (fun s hs => (hterm s hs).symm)
  calc
    _ = ∑ s ∈ partitions n, ∏ k ∈ s, exp (-t * k) := hsum
    _ ≤ ∑ s ∈ (Icc 1 n).powerset, ∏ k ∈ s, exp (-t * k) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro s hs hsn
      positivity
    _ = ∏ k ∈ Icc 1 n, (1 + exp (-t * k)) := (prod_one_add _).symm
    _ ≤ exp (∑ k ∈ Icc 1 n, exp (-t * k)) :=
      prod_one_add_le_exp_sum _ (fun k => (exp_pos _).le)
    _ ≤ exp (1 / t) := exp_le_exp.mpr (exp_sum_bound t ht n)

private theorem count_log_bound (n : ℕ) (hn : 1 ≤ n) :
    log ((partitions n).card : ℝ) ≤ 2 * sqrt (n : ℝ) := by
  have hnn : 0 < (n : ℝ) := by exact_mod_cast hn
  have hsq : 0 < sqrt (n : ℝ) := sqrt_pos.mpr hnn
  have h := count_exp_bound n (1 / Real.sqrt n) (by positivity)
  have he : ((partitions n).card : ℝ) ≤
      exp (2 * sqrt (n : ℝ)) := by
    have h1 : (1 / Real.sqrt (n : ℝ)) * n = Real.sqrt n := by
      rw [one_div_mul_eq_div, div_eq_iff hsq.ne']
      nlinarith [sq_sqrt hnn.le]
    simp only [neg_mul, h1, one_div_one_div] at h
    have hh := mul_le_mul_of_nonneg_right h (Real.exp_pos (Real.sqrt n)).le
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one,
      ← exp_add] at hh
    simpa [two_mul] using hh
  have hp : (partitions n).Nonempty := by
    refine ⟨{n}, mem_filter.mpr ⟨mem_powerset.mpr ?_, by simp⟩⟩
    intro k hk
    simp only [mem_singleton] at hk
    subst k
    exact mem_Icc.mpr ⟨hn, le_rfl⟩
  exact (log_le_iff_le_exp (by exact_mod_cast card_pos.mpr hp)).mpr he

private theorem product_log_upper (s : Finset ℕ) (n : ℕ)
    (hp : ∀ k ∈ s, 1 ≤ k) (hsum : ∑ k ∈ s, k = n) (hn : 2 ≤ n) :
    log ((∏ k ∈ s, k : ℕ) : ℝ) ≤
      sqrt (2 * (n : ℝ)) * (log (sqrt (2 * (n : ℝ)) / 2) + 1) := by
  let R := sqrt (2 * (n : ℝ))
  have hnp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hR : 0 < R := sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = 2 * (n : ℝ) := sq_sqrt (by positivity)
  have hRtwo : 2 ≤ R := by
    have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hA : 0 < R / 2 := by positivity
  have hlog : 0 ≤ log (R / 2) := log_nonneg (by linarith)
  have hc : (s.card : ℝ) ≤ R := by
    have hh := cardinal_triangle_le s hp
    rw [hsum] at hh
    have hr : (s.card : ℝ) * (s.card + 1) ≤ 2 * n := by exact_mod_cast hh
    have hm : 0 ≤ (s.card : ℝ) := by positivity
    nlinarith
  have ht (k : ℕ) (hk : k ∈ s) :
      log (k : ℝ) ≤ log (R / 2) + (k : ℝ) / (R / 2) - 1 := by
    have hkpos : 0 < (k : ℝ) := by exact_mod_cast hp k hk
    have hl := log_le_sub_one_of_pos (div_pos hkpos hA)
    rw [log_div hkpos.ne' hA.ne'] at hl
    linarith
  have hslog : log ((∏ k ∈ s, k : ℕ) : ℝ) = ∑ k ∈ s, log (k : ℝ) := by
    rw [cast_prod]
    exact log_prod (fun k hk => by
      have : 0 < (k : ℝ) := by exact_mod_cast hp k hk
      exact this.ne')
  have htotal := sum_le_sum ht
  have hsumR : (∑ k ∈ s, (k : ℝ)) = (n : ℝ) := by
    rw [← cast_sum, hsum]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← sum_div] at htotal
  have hquot : (n : ℝ) / (R / 2) = R := by
    apply (div_eq_iff hA.ne').mpr
    nlinarith
  rw [hsumR, hquot] at htotal
  have hmono := mul_le_mul_of_nonneg_right hc hlog
  rw [hslog]
  dsimp only [R] at *
  nlinarith

private theorem factorial_witness (n : ℕ) (hn : 1 ≤ n) :
    ∃ s : Finset ℕ, s ⊆ Icc 1 n ∧ (∑ k ∈ s, k) = n ∧
      (index n).factorial ≤ ∏ k ∈ s, k := by
  classical
  let m := index n
  let d := n - (∑ k ∈ Icc 1 m, k)
  let s := insert (m + d) (Icc 1 (m - 1))
  have hm : 1 ≤ m := index_pos n hn
  have htri : (∑ k ∈ Icc 1 m, k) ≤ n := index_spec n
  have hmt : m ≤ (∑ k ∈ Icc 1 m, k) := triangle_ge m
  have hmn : m ≤ n := index_le n
  have hmd : m + d ≤ n := by dsimp [d]; omega
  have hlast : m + d ∉ Icc 1 (m - 1) := by simp; omega
  have hI : Icc 1 m = insert m (Icc 1 (m - 1)) := by
    simpa using (insert_Icc_pred_right_eq_Icc (a := 1) (b := m) hm).symm
  have hnot : m ∉ Icc 1 (m - 1) := by simp; omega
  have hrec : (∑ k ∈ Icc 1 m, k) = m + (∑ k ∈ Icc 1 (m - 1), k) := by
    rw [hI, sum_insert hnot]
  have hp : (∏ k ∈ Icc 1 (m - 1), k) = (m - 1).factorial := by
    simpa only [Finset.Ico_add_one_right_eq_Icc] using prod_Ico_id_eq_factorial (m - 1)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro k hk
    rcases mem_insert.mp hk with hk | hk
    · subst k
      exact mem_Icc.mpr ⟨by omega, hmd⟩
    · exact mem_Icc.mpr ⟨(mem_Icc.mp hk).1, by have := (mem_Icc.mp hk).2; omega⟩
  · change (∑ k ∈ insert (m + d) (Icc 1 (m - 1)), k) = n
    rw [sum_insert hlast]
    change m + d + (∑ k ∈ Icc 1 (m - 1), k) = n
    dsimp [d]
    omega
  · change m.factorial ≤ ∏ k ∈ insert (m + d) (Icc 1 (m - 1)), k
    rw [prod_insert hlast, hp]
    have hfac : m.factorial = m * (m - 1).factorial := by
      have hh := factorial_succ (m - 1)
      rw [Nat.sub_add_cancel hm] at hh
      exact hh
    rw [hfac]
    exact mul_le_mul_right _ (le_add_right m d)

private theorem factorial_log_lower (m : ℕ) (hm : 1 ≤ m) :
    (m : ℝ) * Real.log m - m + 1 ≤ Real.log (m.factorial : ℝ) := by
  have hmono : MonotoneOn Real.log (Set.Icc (1 : ℝ) m) := by
    apply strictMonoOn_log.monotoneOn.mono
    intro x hx
    have := hx.1
    simpa only [Set.mem_Ioi] using (show 0 < x by linarith)
  have hi := MonotoneOn.integral_le_sum_Ico (f := log) hm
    (by simpa only [cast_one] using hmono)
  rw [sum_Ico_eq_sub _ hm, sum_range_one] at hi
  simp only [zero_add, log_one, sub_zero,
    cast_add, cast_one] at hi
  have hfac (j : ℕ) :
      ∑ i ∈ range j, log ((i : ℝ) + 1) = log (j.factorial : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [sum_range_succ, ih, factorial_succ, cast_mul, cast_succ,
        log_mul (by positivity) (by positivity), add_comm]
  rw [hfac] at hi
  simpa [integral_log] using hi

private theorem index_real_bounds (n : ℕ) (hn : 1 ≤ n) :
    (index n : ℝ) ≤ sqrt (2 * (n : ℝ)) ∧
      sqrt (2 * (n : ℝ)) < (index n : ℝ) + 2 := by
  let R := sqrt (2 * (n : ℝ))
  have hm : 1 ≤ index n := index_pos n hn
  have h0 : 0 ≤ R := sqrt_nonneg _
  have hR : R ^ 2 = 2 * (n : ℝ) := sq_sqrt (by positivity)
  have htri := index_spec n
  have hnext := index_next n
  have h1 := triangle_twice (index n)
  have h2 := triangle_twice (index n + 1)
  have htriR : ((∑ k ∈ Icc 1 (index n), k : ℕ) : ℝ) ≤ n := by exact_mod_cast htri
  have hnextR : (n : ℝ) < ((∑ k ∈ Icc 1 (index n + 1), k : ℕ) : ℝ) := by exact_mod_cast hnext
  have h1R : 2 * ((∑ k ∈ Icc 1 (index n), k : ℕ) : ℝ) = (index n : ℝ) * (index n + 1) := by
    exact_mod_cast h1
  have h2R : 2 * ((∑ k ∈ Icc 1 (index n + 1), k : ℕ) : ℝ) = (index n + 1 : ℝ) * (index n + 2) := by
    exact_mod_cast h2
  constructor <;> dsimp only [R] at * <;> nlinarith [cast_nonneg (α := ℝ) (index n)]

private theorem factorial_log_root_lower (n : ℕ) (hn : 1 ≤ n) :
    sqrt (2 * (n : ℝ)) * (log (sqrt (2 * (n : ℝ))) - 1) -
      2 * log (sqrt (2 * (n : ℝ))) - 1 ≤
        log ((index n).factorial : ℝ) := by
  let m := (index n : ℝ)
  let R := sqrt (2 * (n : ℝ))
  have hmnat : 1 ≤ index n := index_pos n hn
  have hm : 1 ≤ m := by
    change (1 : ℝ) ≤ (index n : ℝ)
    exact_mod_cast hmnat
  have hmp : 0 < m := by linarith
  have hbounds := index_real_bounds n hn
  change m ≤ R ∧ R < m + 2 at hbounds
  have hRp : 0 < R := lt_of_lt_of_le hmp hbounds.1
  have hlR : 0 ≤ log R := log_nonneg (by linarith [hbounds.1])
  have hlog := log_le_sub_one_of_pos (div_pos hRp hmp)
  rw [log_div hRp.ne' hmp.ne'] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hmp.le
  have hcancel : m * (R / m - 1) = R - m := by field_simp [hmp.ne']
  rw [hcancel] at hmul
  have hgap := mul_le_mul_of_nonneg_right (le_of_lt hbounds.2) hlR
  have hfac := factorial_log_lower (index n) hmnat
  change m * log m - m + 1 ≤ _ at hfac
  change R * (log R - 1) - 2 * log R - 1 ≤ _
  nlinarith

private theorem ratio_of_sqrt_log_error (r K : ℝ) (hr : 0 < r) (f : ℕ → ℝ)
    (h : ∀ᶠ n : ℕ in atTop, |f n - r * sqrt (2 * (n : ℝ)) *
        (log (sqrt (2 * (n : ℝ))) - 1)| ≤
          K * sqrt (2 * (n : ℝ))) :
    Tendsto (fun n : ℕ => f n /
      (r * sqrt (2 * (n : ℝ)) * (log (sqrt (2 * (n : ℝ))) - 1)))
      atTop (nhds 1) := by
  let R : ℕ → ℝ := fun n => sqrt (2 * (n : ℝ))
  have hR : Tendsto R atTop atTop :=
    tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hL : Tendsto (fun n => log (R n) - 1) atTop atTop :=
    by simpa [sub_eq_add_neg] using
      (tendsto_atTop_add_const_right atTop (-1 : ℝ) (tendsto_log_atTop.comp hR))
  have hD : Tendsto (fun n => r * (log (R n) - 1)) atTop atTop :=
    hL.const_mul_atTop hr
  have he : Tendsto (fun n => K / (r * (log (R n) - 1))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hD
  have hl : Tendsto (fun n => 1 - K / (r * (log (R n) - 1))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub he
  have hu : Tendsto (fun n => 1 + K / (r * (log (R n) - 1))) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.add he
  have hevent : ∀ᶠ n in atTop,
      1 - K / (r * (log (R n) - 1)) ≤
          f n / (r * R n * (log (R n) - 1)) ∧
      f n / (r * R n * (log (R n) - 1)) ≤
          1 + K / (r * (log (R n) - 1)) := by
    filter_upwards [h, hR.eventually_gt_atTop 0, hL.eventually_gt_atTop 0] with n hn hRn hLn
    change |f n - r * R n * (log (R n) - 1)| ≤ K * R n at hn
    have hB : 0 < r * R n * (log (R n) - 1) := by positivity
    have hc : K * R n / (r * R n * (log (R n) - 1)) =
        K / (r * (log (R n) - 1)) := by
      field_simp [hRn.ne', hr.ne', hLn.ne']
    have ha := abs_le.mp hn
    constructor
    · calc
        _ = (r * R n * (log (R n) - 1) - K * R n) /
            (r * R n * (log (R n) - 1)) := by
          rw [sub_div, div_self hB.ne', hc]
        _ ≤ _ := (div_le_div_iff_of_pos_right hB).mpr (by linarith)
    · calc
        _ ≤ (r * R n * (log (R n) - 1) + K * R n) /
            (r * R n * (log (R n) - 1)) :=
          (div_le_div_iff_of_pos_right hB).mpr (by linarith)
        _ = _ := by rw [add_div, div_self hB.ne', hc]
  change Tendsto (fun n => f n / (r * R n * (log (R n) - 1))) atTop (nhds 1)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hevent.mono (fun _ hn => hn.1)) (hevent.mono (fun _ hn => hn.2))



private theorem coefficient_pos (r n : ℕ) (hn : 1 ≤ n) : 0 < ((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) := by
  obtain ⟨s, hs, hsum, hprod⟩ := factorial_witness n hn
  have hmem : s ∈ partitions n := mem_filter.mpr ⟨mem_powerset.mpr hs, hsum⟩
  have hweight : (∏ k ∈ s, k) ^ r ≤ ((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) := by
    rw [coefficient_expansion]
    exact single_le_sum (f := fun t : Finset ℕ => (∏ k ∈ t, k) ^ r) (fun t ht => zero_le _) hmem
  have hp : 0 < ∏ k ∈ s, k := lt_of_lt_of_le (factorial_pos _) hprod
  exact lt_of_lt_of_le (pow_pos hp r) hweight

private theorem weighted_distinct_subset_log_sandwich (r n : ℕ) (hr : 1 ≤ r) (hn : 2 ≤ n) :
    (let R := sqrt (2 * (n : ℝ))
     let B := (r : ℝ) * R * (log R - 1)
     B - 2 * r * log R - r ≤ log (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) ∧
     log (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) ≤ B + r * R * (2 - Real.log 2) + 2 * Real.sqrt n) := by
  let R := sqrt (2 * (n : ℝ))
  let U := R * (log (R / 2) + 1)
  have hnp : 1 ≤ n := by omega
  have hap : 0 < (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) := by exact_mod_cast coefficient_pos r n hnp
  have hrR : 0 ≤ (r : ℝ) := by positivity
  have hRp : 0 < R := sqrt_pos.mpr (by positivity)
  obtain ⟨s, hs, hsum, hprod⟩ := factorial_witness n hnp
  have hmem : s ∈ partitions n := mem_filter.mpr ⟨mem_powerset.mpr hs, hsum⟩
  have hfac : (index n).factorial ^ r ≤ ((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) := by
    rw [coefficient_expansion]
    exact (pow_le_pow_left' hprod r).trans (single_le_sum (f := fun t : Finset ℕ => (∏ k ∈ t, k) ^ r) (fun t ht => zero_le _) hmem)
  have hfacR : ((index n).factorial : ℝ) ^ r ≤ (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) := by exact_mod_cast hfac
  have hlogfac := log_le_log (by positivity : 0 < ((index n).factorial : ℝ) ^ r) hfacR
  rw [Real.log_pow] at hlogfac
  have hroot := mul_le_mul_of_nonneg_left (factorial_log_root_lower n hnp) hrR
  have hsum_upper : (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) ≤ ((partitions n).card : ℝ) * exp (r * U) := by
    rw [coefficient_expansion, cast_sum]
    calc
      _ ≤ ∑ t ∈ partitions n, exp (r * U) := by
        apply sum_le_sum
        intro t ht
        have htp : ∀ k ∈ t, 1 ≤ k := by
          intro k hk
          exact (mem_Icc.mp ((mem_powerset.mp (mem_filter.mp ht).1) hk)).1
        have hts : ∑ k ∈ t, k = n := (mem_filter.mp ht).2
        have hprodp : 0 < (∏ k ∈ t, k : ℕ) := prod_pos (fun k hk => htp k hk)
        have hlog := product_log_upper t n htp hts hn
        have hpower := mul_le_mul_of_nonneg_left hlog hrR
        rw [cast_pow]
        apply (log_le_iff_le_exp (by positivity : 0 < ((∏ k ∈ t, k : ℕ) : ℝ) ^ r)).mp
        simpa only [Real.log_pow] using hpower
      _ = _ := by simp
  have hqp : 0 < ((partitions n).card : ℝ) := by
    have hq : 0 < (partitions n).card := card_pos.mpr ⟨s, hmem⟩
    exact_mod_cast hq
  have hupper := log_le_log hap hsum_upper
  rw [log_mul hqp.ne' (exp_ne_zero _), log_exp] at hupper
  have hcount := count_log_bound n hnp
  have hlogdiv : Real.log (R / 2) = Real.log R - Real.log 2 :=
    Real.log_div hRp.ne' (by norm_num)
  constructor
  · nlinarith
  · dsimp only [U] at hupper
    rw [hlogdiv] at hupper
    dsimp only [R] at *
    nlinarith

theorem all_exponents (r : ℕ) (hr : 1 ≤ r) :
    Filter.Tendsto
      (fun n : ℕ => log (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) /
        ((r : ℝ) * sqrt ((n : ℝ) / 2) * (log (2 * (n : ℝ)) - 2)))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hrp : 0 < (r : ℝ) := by exact_mod_cast hr
  have he : ∀ᶠ n : ℕ in atTop, |log (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) - (r : ℝ) * sqrt (2 * (n : ℝ)) *
        (log (sqrt (2 * (n : ℝ))) - 1)| ≤
          (3 * r + 2 : ℝ) * sqrt (2 * (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    let R := sqrt (2 * (n : ℝ))
    have h := weighted_distinct_subset_log_sandwich r n hr hn
    dsimp only at h
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hRp : 0 < R := sqrt_pos.mpr (by positivity)
    have hRone : 1 ≤ R := by
      have hRsq : R ^ 2 = 2 * (n : ℝ) := sq_sqrt (by positivity)
      nlinarith
    have hlog : log R ≤ R := log_le_self hRp.le
    have hrl := mul_le_mul_of_nonneg_left hlog hrp.le
    have hr1 := mul_le_mul_of_nonneg_left hRone hrp.le
    have hsqrt : sqrt (n : ℝ) ≤ R := sqrt_le_sqrt (by linarith)
    have hlog2 : 0 ≤ log (2 : ℝ) := log_nonneg (by norm_num)
    have hx : 0 ≤ (r : ℝ) * R * Real.log 2 := by positivity
    change |log (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ) - (r : ℝ) * R * (log R - 1)| ≤ (3 * r + 2 : ℝ) * R
    change (r : ℝ) * R * (log R - 1) - 2 * r * log R - r ≤ _ ∧
      _ ≤ (r : ℝ) * R * (Real.log R - 1) + r * R * (2 - Real.log 2) + 2 * Real.sqrt n at h
    rw [abs_le]
    constructor <;> nlinarith
  have hlim := ratio_of_sqrt_log_error (r : ℝ) (3 * r + 2) hrp (fun n => log (((∏ k ∈ Finset.Icc 1 n,
      (1 + Polynomial.C (k ^ r) * Polynomial.X ^ k : Polynomial ℕ)).coeff n) : ℝ)) he
  have hden (n : ℕ) :
      (r : ℝ) * sqrt (2 * (n : ℝ)) * (log (sqrt (2 * (n : ℝ))) - 1) =
        (r : ℝ) * sqrt ((n : ℝ) / 2) * (log (2 * (n : ℝ)) - 2) := by
    have hs : sqrt (2 * (n : ℝ)) = 2 * sqrt ((n : ℝ) / 2) := by
      have h1 := sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * n)
      have h2 := sq_sqrt (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
      have h3 := sqrt_nonneg (2 * (n : ℝ))
      have h4 := sqrt_nonneg ((n : ℝ) / 2)
      nlinarith
    rw [log_sqrt (by positivity), hs]
    ring
  exact hlim.congr (fun n => by rw [hden n])

theorem result : claim := by
  simpa only [claim, a, cast_one, one_mul] using
    all_exponents 1 (by norm_num)

end D5.S0.Asymptotics.GeneratingFunctions.KotesovecA022629

theorem OMA.solution : type_of% @OMA.S_oeis_a022629.main := by
  simpa only [D5.S0.Asymptotics.GeneratingFunctions.KotesovecA022629.claim,
    D5.S0.Asymptotics.GeneratingFunctions.KotesovecA022629.a,
    OMA.S_oeis_a022629.aSeq, pow_one] using
    D5.S0.Asymptotics.GeneratingFunctions.KotesovecA022629.result

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      ‘License’ shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      ‘Licensor’ shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      ‘Legal Entity’ shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      ‘control’ means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      ‘You’ (or ‘Your’) shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      ‘Source’ form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      ‘Object’ form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      ‘Work’ shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      ‘Derivative Works’ shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      ‘Contribution’ shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, ‘submitted’
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as ‘Not a Contribution.’

      ‘Contributor’ shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a ‘NOTICE’ text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an ‘AS IS’ BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets ‘[]’
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same ‘printed page’ as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 The Omega Institute

   Licensed under the Apache License, Version 2.0 (the ‘License’);
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an ‘AS IS’ BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/
