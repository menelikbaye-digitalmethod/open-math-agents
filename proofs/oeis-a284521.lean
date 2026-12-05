import OMAStatements.S_oeis_a284521

/- OEIS A284521 (Ilya Gutkovskiy); statement by max-otc.
   Proof by finite double counting and Mathlib’s Chebyshev bounds. -/
namespace A284521Proof
open OMA.S_oeis_a284521
open Finset
private def Q (n : ℕ) := (Ioc 0 n).filter IsPrimePow
private theorem finiteBound (n : ℕ) : a n ≤ n + (Q n).card * n := by
  classical
  let S := Icc 1 n
  have single (k : ℕ) (hk : k ∈ S) : f k ≤ 1 + ∑ q ∈ Q n, if q ∣ k then q else 0 := by
    obtain ⟨hk1,hkn⟩ := mem_Icc.mp hk
    apply max_le (by omega)
    apply Finset.sup_le
    intro p hp
    obtain ⟨hprime,hd,hk0⟩ := Nat.mem_primeFactors.mp hp
    let q := p ^ k.factorization p
    have hq : q ∣ k := Nat.ordProj_dvd k p
    have hm : q ∈ Q n := mem_filter.mpr ⟨mem_Ioc.mpr ⟨pow_pos hprime.pos _, (Nat.le_of_dvd hk1 hq).trans hkn⟩,
      (isPrimePow_nat_iff _).mpr ⟨p, _, hprime, hprime.factorization_pos_of_dvd hk0 hd, rfl⟩⟩
    have hh := single_le_sum (f := fun t => if t ∣ k then t else 0) (fun _ _ => Nat.zero_le _) hm
    simpa [hq] using hh.trans (Nat.le_add_left _ 1)
  have mult (q : ℕ) : (∑ k ∈ S, if q ∣ k then q else 0) ≤ n := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    have he : S.filter (q ∣ ·) = (range n.succ).filter (fun k => k ≠ 0 ∧ q ∣ k) := by
      ext k; simp [S]; omega
    rw [he, Nat.card_multiples']; exact Nat.div_mul_le_self ..
  calc
    a n ≤ ∑ k ∈ S, (1 + ∑ q ∈ Q n, if q ∣ k then q else 0) := sum_le_sum single
    _ = n + ∑ q ∈ Q n, ∑ k ∈ S, if q ∣ k then q else 0 := by rw [sum_add_distrib, sum_comm (s := S) (t := Q n)]; simp [S]
    _ ≤ n + (Q n).card * n := by simpa using Nat.add_le_add_left (sum_le_sum (s := Q n) (fun q _ => mult q)) n
open Real Filter
private theorem countBound (n : ℕ) (hn : 2 ≤ n) : ((Q n).card : ℝ) ≤ n.primeCounting + (log n / log 2) * √n := by
  classical
  let N := ⌊log (n : ℝ) / log 2⌋₊
  let s := Icc 1 N
  let g (k : ℕ) : ℝ := (((Ioc 0 ⌊(n : ℝ) ^ (1 / (k : ℝ))⌋₊).filter Nat.Prime).card : ℝ)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have he : ((Q n).card : ℝ) = ∑ k ∈ s, g k := by
    simpa [Q, s, N, g] using Chebyshev.sum_PrimePow_eq_sum_sum (fun _ => (1:ℝ)) (x := n) (by positivity)
  have h1 : g 1 = n.primeCounting := by simp [g, ← Nat.primesLE_eq_filter_Ioc_zero, Nat.primesLE_card_eq_primeCounting]
  rw [he, ← sum_erase_add _ _ (a := 1) (by
    apply mem_Icc.mpr; refine ⟨le_rfl, Nat.le_floor ?_⟩; norm_num only [Nat.cast_one]; exact (le_div_iff₀ (log_pos (by norm_num))).mpr (by simpa using log_le_log (by norm_num : (0:ℝ)<2) (by exact_mod_cast hn))) , h1]
  have h (k : ℕ) (hk : k ∈ s.erase 1) : g k ≤ √n := by
    have hk2 : (2 : ℝ) ≤ k := by obtain ⟨ha,hb⟩ := mem_erase.mp hk; exact_mod_cast (by have := (mem_Icc.mp hb).1; omega : 2 ≤ k)
    calc
      g k ≤ ((Ioc 0 ⌊(n : ℝ) ^ (1 / (k : ℝ))⌋₊).card : ℝ) := by unfold g; exact_mod_cast card_filter_le ..
      _ ≤ (n : ℝ) ^ (1 / (k : ℝ)) := by simp; exact Nat.floor_le (by positivity)
      _ ≤ √n := by rw [sqrt_eq_rpow]; apply rpow_le_rpow_of_exponent_le hn'; gcongr
  have hc : ((s.erase 1).card : ℝ) ≤ log n / log 2 := by
    calc
      _ ≤ (s.card : ℝ) := by exact_mod_cast card_le_card (erase_subset ..)
      _ = (N : ℝ) := by simp [s]
      _ ≤ _ := Nat.floor_le (div_nonneg (log_nonneg hn') (by positivity))
  have hh := (sum_le_sum h).trans_eq (sum_const (s := s.erase 1) (√(n:ℝ)))
  simp only [nsmul_eq_mul] at hh
  linarith [hh.trans (mul_le_mul_of_nonneg_right hc (sqrt_nonneg _))]
private theorem result :
    (fun n : ℕ => (a n : ℝ)) =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 / Real.log n) := by
  have hl := ((isLittleO_log_rpow_rpow_atTop 2 (s := 1/2) (by norm_num)).bound zero_lt_one)
  refine Asymptotics.IsBigO.of_bound (2 + log 4 + 1 / log 2) ?_
  filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one), tendsto_natCast_atTop_atTop.eventually hl] with n hn hprime hlog
  have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
  have L := log_pos hn'
  have H : (log n)^2 ≤ √n := by
    rw [← sqrt_eq_rpow, Real.rpow_two, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sqrt_nonneg _), one_mul] at hlog
    exact hlog
  have B : (a n : ℝ) ≤ n + ((Q n).card : ℝ) * n := by exact_mod_cast finiteBound n
  have C := countBound n hn
  simp only [Nat.floor_natCast] at hprime
  have H2 : log n / log 2 * √n * log n ≤ n / log 2 := by
    rw [le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]; field_simp; nlinarith [mul_le_mul_of_nonneg_right H (sqrt_nonneg (n:ℝ)), Real.sq_sqrt (show 0 ≤ (n:ℝ) by positivity)]
  have H3 := (le_div_iff₀ L).mp hprime
  simp only [Real.norm_eq_abs, abs_of_nonneg (show (0:ℝ) ≤ a n by positivity), abs_of_nonneg (show 0 ≤ (n:ℝ)^2 / log n by positivity)]
  rw [← mul_div_assoc, le_div_iff₀ L]
  have H4 := mul_le_mul_of_nonneg_right C L.le
  have H5 := Real.log_le_sub_one_of_pos (lt_trans zero_lt_one hn')
  have H6 : ((Q n).card : ℝ) * log n ≤ (log 4 + 1) * n + n / log 2 := by linarith [show _ ≤ _ from H4, H2, H3]
  simp only [div_eq_mul_inv] at H6 ⊢
  nlinarith [mul_le_mul_of_nonneg_right B L.le, mul_le_mul_of_nonneg_right H6 (show 0 ≤ (n:ℝ) by positivity), mul_le_mul_of_nonneg_right H5 (show 0 ≤ (n:ℝ) by positivity)]
end A284521Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a284521.main := A284521Proof.result
