import OMAStatements.S_oeis_a291545
import Mathlib

/-! Nagura’s bound, as formalized by TheLittleOne1234 in
`proofs/OeisA110835.conjecture.R2.H1.lean` and preserved in
`proofs/oeis-a102237.lean`. -/

namespace OMA.A102237Nagura

open Real Finset ArithmeticFunction

namespace Nagura

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem S_nonneg (N : ℕ) : 0 ≤ S N :=
  Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_nonneg (k : ℕ) : 0 ≤ fC k := by unfold fC; omega
theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_eq_one_a (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 5) : fC k = 1 := by unfold fC; omega
theorem fC_eq_one_b (k : ℕ) (h1 : 7 ≤ k) (h2 : k ≤ 9) : fC k = 1 := by unfold fC; omega

theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

/-- The telescoping comparison used for the upper bounds. -/
theorem S_upper_aux (N : ℕ) : (S N - S (N / 6)) + (S (N / 7) - S (N / 10)) ≤ C N := by
  have h10_7 : N / 10 ≤ N / 7 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have h7_6 : N / 7 ≤ N / 6 := Nat.div_le_div_left (by norm_num) (by norm_num)
  have h6 : N / 6 ≤ N := Nat.div_le_self N 6
  rw [S_sub _ _ h6, S_sub _ _ h10_7, C_eq, sum_split 0 (N / 10) N (Nat.zero_le _) (h10_7.trans (h7_6.trans h6)),
    sum_split (N / 10) (N / 7) N h10_7 (h7_6.trans h6), sum_split (N / 7) (N / 6) N h7_6 h6]
  have hA : 0 ≤ ∑ n ∈ Ioc 0 (N / 10), Λ n * (fC (N / n) : ℝ) :=
    Finset.sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (by exact_mod_cast fC_nonneg _)
  have hC : 0 ≤ ∑ n ∈ Ioc (N / 7) (N / 6), Λ n * (fC (N / n) : ℝ) :=
    Finset.sum_nonneg fun n _ => mul_nonneg vonMangoldt_nonneg (by exact_mod_cast fC_nonneg _)
  have hB : ∑ n ∈ Ioc (N / 10) (N / 7), Λ n * (fC (N / n) : ℝ) = ∑ n ∈ Ioc (N / 10) (N / 7), Λ n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
    have k1 : 7 ≤ N / n := (Nat.le_div_iff_mul_le hn0).mpr (by
      have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 7)).mp hn.2; linarith)
    have k2 : N / n < 10 := (Nat.div_lt_iff_lt_mul hn0).mpr (by
      have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 10)).mp hn.1; linarith)
    rw [fC_eq_one_b _ k1 (by omega)]; simp
  have hD : ∑ n ∈ Ioc (N / 6) N, Λ n * (fC (N / n) : ℝ) = ∑ n ∈ Ioc (N / 6) N, Λ n := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hn.1
    have k1 : 1 ≤ N / n := Nat.div_pos hn.2 hn0
    have k2 : N / n < 6 := (Nat.div_lt_iff_lt_mul hn0).mpr (by
      have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 6)).mp hn.1; linarith)
    rw [fC_eq_one_a _ k1 (by omega)]; simp
  rw [hB, hD]
  linarith

theorem S_upper_aux1 (N : ℕ) : S N - S (N / 6) ≤ C N := by
  have := S_upper_aux N
  have : 0 ≤ S (N / 7) - S (N / 10) := by
    rw [S_sub _ _ (Nat.div_le_div_left (by norm_num) (by norm_num))]
    exact Finset.sum_nonneg fun _ _ => vonMangoldt_nonneg
  linarith

end Nagura

namespace Nagura

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

theorem C_le (N : ℕ) (hN : 1 ≤ N) : C N ≤ A * N + 4 * Real.log N + 2 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_le N hN
  have a2 := T_div_ge N 2 hN (by norm_num)
  have a3 := T_div_ge N 3 hN (by norm_num)
  have a5 := T_div_ge N 5 hN (by norm_num)
  have a30 := T_div_le N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

end Nagura

namespace Nagura

theorem log2_gt : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
theorem log2_lt : Real.log 2 < (0.6932 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)

theorem log3_ge : 19 / 12 * Real.log 2 ≤ Real.log 3 := by
  have h : Real.log ((2 : ℝ) ^ 19) ≤ Real.log ((3 : ℝ) ^ 12) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem log3_le : Real.log 3 ≤ 65 / 41 * Real.log 2 := by
  have h : Real.log ((3 : ℝ) ^ 41) ≤ Real.log ((2 : ℝ) ^ 65) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem log5_ge : 65 / 28 * Real.log 2 ≤ Real.log 5 := by
  have h : Real.log ((2 : ℝ) ^ 65) ≤ Real.log ((5 : ℝ) ^ 28) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem log5_le : Real.log 5 ≤ 7 / 3 * Real.log 2 := by
  have h : Real.log ((5 : ℝ) ^ 3) ≤ Real.log ((2 : ℝ) ^ 7) :=
    Real.log_le_log (by positivity) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h; push_cast at h; linarith

theorem A_ge : (0.92 : ℝ) ≤ A := by
  unfold A; nlinarith [log2_gt, log3_ge, log5_ge]

theorem A_le : A ≤ (0.93 : ℝ) := by
  unfold A; nlinarith [log2_lt, log3_le, log5_le, log2_gt]

theorem A_nonneg : 0 ≤ A := le_trans (by norm_num) A_ge

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem log_le_two_sqrt (N : ℕ) (hN : 1 ≤ N) : Real.log N ≤ 2 * (Real.sqrt N - 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN0
  have hsq : (N : ℝ) = Real.sqrt N ^ 2 := (Real.sq_sqrt hN0.le).symm
  have := Real.log_le_sub_one_of_pos hs
  calc Real.log N = Real.log (Real.sqrt N ^ 2) := by rw [← hsq]
    _ = 2 * Real.log (Real.sqrt N) := by rw [Real.log_pow]; push_cast; ring
    _ ≤ 2 * (Real.sqrt N - 1) := by linarith

theorem cast_div_le' (N d : ℕ) : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / d := Nat.cast_div_le

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

/-- Chebyshev's upper bound, explicit: `ψ(N) ≤ (6/5) A N + 14 √N`. -/
theorem S_le_U1 (N : ℕ) : S N ≤ 6 / 5 * A * N + 14 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have hc := C_le N hN
  have hs := S_upper_aux1 N
  have hm : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := cast_div_le' N 6; push_cast at this; exact this
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsq : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ 41 / 100 * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have hlog := log_le_two_sqrt N hN
  have hA := mul_le_mul_of_nonneg_left hm A_nonneg
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

/-- Bootstrapped upper bound: `ψ(N) ≤ (1026/875) A N + 30 √N`, and `1026/875 < 6/5`. -/
theorem S_le_U2 (N : ℕ) : S N ≤ 1026 / 875 * A * N + 30 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  have ih6 := ih (N / 6) (Nat.div_lt_self hN (by norm_num))
  have hl7 := S_ge (N / 7)
  have hu10 := S_le_U1 (N / 10)
  have hc := C_le N hN
  have hs := S_upper_aux N
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have m6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
    have := cast_div_le' N 6; push_cast at this; exact this
  have m7 : (N : ℝ) / 7 - 1 < ((N / 7 : ℕ) : ℝ) := by
    have := cast_div_gt N 7; push_cast at this; exact this
  have m10 : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := by
    have := cast_div_le' N 10; push_cast at this; exact this
  have sq6 : Real.sqrt ((N / 6 : ℕ) : ℝ) ≤ 41 / 100 * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have sq10 : Real.sqrt ((N / 10 : ℕ) : ℝ) ≤ 317 / 1000 * Real.sqrt N :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  have l7 : Real.log ((N / 7 : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N 7)
  have hlog := log_le_two_sqrt N hN
  have a6 := mul_le_mul_of_nonneg_left m6 A_nonneg
  have a7 := mul_le_mul_of_nonneg_left m7.le A_nonneg
  have a10 := mul_le_mul_of_nonneg_left m10 A_nonneg
  have hAle := A_le
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push_neg at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

/-- Nagura's theorem for large `N` (`N ≥ 9 · 10^6`). -/
theorem nagura_large (N : ℕ) (hN : 9000000 ≤ N) : ∃ p, p.Prime ∧ N < p ∧ 5 * p ≤ 6 * N := by
  by_contra hcon
  push_neg at hcon
  set M := 6 * N / 5 with hMdef
  have hNM : N ≤ M := by omega
  have hth : Chebyshev.theta M = Chebyshev.theta N :=
    theta_eq_of_no_prime N M hNM (fun p hp hlt => by have := hcon p hp hlt; omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h1 := Chebyshev.psi_sub_theta_le hM1
  have h2 := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at h1 h2
  have hL := S_ge M
  have hU := S_le_U2 N
  -- real-number bookkeeping
  have hN0 : (9000000 : ℝ) ≤ N := by exact_mod_cast hN
  set s := Real.sqrt (N : ℝ) with hs
  have hsN : (N : ℝ) = s ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hs3 : (3000 : ℝ) ≤ s := by
    rw [hs]; exact Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hMle : (M : ℝ) ≤ 6 / 5 * N := by
    have : 5 * M ≤ 6 * N := by omega
    have : (5 : ℝ) * M ≤ 6 * N := by exact_mod_cast this
    linarith
  have hMge : (6 * N - 4 : ℝ) / 5 ≤ M := by
    have : 6 * N ≤ 5 * M + 4 := by omega
    have : (6 : ℝ) * N ≤ 5 * M + 4 := by exact_mod_cast this
    linarith
  have hsqM : Real.sqrt (M : ℝ) ≤ 10955 / 10000 * s :=
    sqrt_le_mul _ _ _ (by norm_num) (by nlinarith)
  -- log M ≤ log 2 + 2 log s ≤ 0.7 + 2 (log 3000 + s/3000 - 1)
  have hlogM2 : Real.log M ≤ Real.log 2 + Real.log N := by
    have : M ≤ 2 * N := by omega
    have h := log_nat_mono this
    push_cast at h
    rwa [Real.log_mul (by norm_num) (by positivity)] at h
  have hspos : 0 < s := by linarith
  have hlogN : Real.log N = 2 * Real.log s := by
    rw [hsN, Real.log_pow]; push_cast; ring
  have hlog3000 : Real.log 3000 ≤ 12 * Real.log 2 := by
    have h : Real.log (3000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 12) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rwa [Real.log_pow] at h
  have hlogs : Real.log s ≤ Real.log 3000 + (s / 3000 - 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s / 3000 by positivity)
    rw [Real.log_div hspos.ne' (by norm_num)] at h
    linarith
  have hlogMb : Real.log M ≤ 1534 / 100 + s / 1500 := by
    have := log2_lt
    nlinarith
  have hlogM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hprod : Real.sqrt (M : ℝ) * Real.log M ≤ (10955 / 10000 * s) * (1534 / 100 + s / 1500) :=
    mul_le_mul hsqM hlogMb hlogM0 (by positivity)
  have hAM := mul_le_mul_of_nonneg_left hMge A_nonneg
  have hA := A_ge
  have hAN : 0.92 * (N : ℝ) ≤ A * N := mul_le_mul_of_nonneg_right hA (by linarith)
  have hss : 3000 * s ≤ s * s := by nlinarith
  rw [hsN] at hAN hAM hU
  nlinarith

end Nagura

namespace Nagura

/-- `Good x`: there is a prime `p` with `x < p ≤ 6x/5`. -/
def Good (x : ℕ) : Prop := ∃ p, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x

/-- `chainOK a l`: each element of `l` is at most `6/5` of its predecessor (starting from `a`). -/
def chainOK : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (5 * b ≤ 6 * a) && chainOK b t

theorem chain_cover (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainOK a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → Good x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, by omega⟩
    · push_neg at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

/-- The chain of primes `29, 31, 37, …, 10485721`, each at most `6/5` of the previous. -/
def primeChain : List ℕ := [29, 31, 37, 43, 47, 53, 61, 73, 83, 97, 113, 131, 157, 181, 211, 251, 293, 349, 409, 487, 577, 691, 829, 991, 1187, 1423, 1699, 2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609, 10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221, 53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977, 273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089, 1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009, 5056781, 6068137, 7281751, 8738101, 10485721]

theorem primeChain_prime : ∀ p ∈ primeChain, p.Prime := by
  simp only [primeChain, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  norm_num

theorem primeChain_chain : chainOK 25 primeChain = true := by decide

theorem nagura_small (x : ℕ) (h1 : 25 ≤ x) (h2 : x < 9000000) : Good x :=
  chain_cover primeChain 25 primeChain_prime primeChain_chain x h1
    ⟨10485721, by simp [primeChain], by omega⟩

/-- **Nagura (1952).** For every natural number `x ≥ 25` there is a prime `p`
with `x < p` and `5 p ≤ 6 x`, i.e. `x < p ≤ 6x/5`. -/
theorem nagura (x : ℕ) (hx : 25 ≤ x) : ∃ p, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x := by
  rcases lt_or_ge x 9000000 with h | h
  · exact nagura_small x hx h
  · exact nagura_large x h

end Nagura

end OMA.A102237Nagura

namespace OMA.A291545
open OMA.S_oeis_a291545 Finset

private lemma floor_add_bound {x y a s : ℕ} (ha : 0 < a) (hs : s*a ≤ x+y) :
    s ≤ x/a + y/a + 1 := by
  by_contra! hc
  have hx : x < (x/a+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have hy : y < (y/a+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have h : x+y < s*a := calc
    x+y < (x/a+1)*a + (y/a+1)*a := Nat.add_lt_add hx hy
    _ = (x/a+y/a+2)*a := by ring
    _ ≤ s*a := Nat.mul_le_mul_right a (by omega)
  omega

private lemma floor_slack {n k a s : ℕ} (h : 3*n ≤ k) (ha : 0 < a) (hs : s*a ≤ k-2*n) :
    2*(k/a)+s ≤ (k-n)/a + (2*k-n)/a + 1 := by
  apply floor_add_bound ha
  rw [add_mul,mul_assoc]
  have hx := Nat.div_mul_le_self k a
  omega

private def exceptional (n k a : ℕ) : Prop := k - (n+1)/2 < a ∧ a ≤ k

private instance (n k a : ℕ) : Decidable (exceptional n k a) :=
  inferInstanceAs (Decidable (k - (n+1)/2 < a ∧ a ≤ k))

private lemma exceptional_large {n k a : ℕ} (hk : 3*n ≤ k) (ha : exceptional n k a) : k < 2*a := by
  unfold exceptional at ha
  omega

private lemma floor_valuation_bound {n k a : ℕ} (hk : 3*n ≤ k) (ha : 0 < a) :
    2*(k/a) ≤ (k-n)/a+(2*k-n)/a + (if exceptional n k a then 1 else 0) := by
  classical
  by_cases hs : a ≤ k-2*n
  · have h := floor_slack hk ha (s := 1) (by simpa using hs)
    omega
  by_cases hau : k < a
  · simp [Nat.div_eq_of_lt hau]
  have hqa : a ≤ k := by omega
  have h₃a : k < 3*a := by omega
  by_cases h₂a : 2*a ≤ k
  · have hq_ge : 2 ≤ k/a := (Nat.le_div_iff_mul_le ha).mpr h₂a
    have hq_lt : k/a < 3 := (Nat.div_lt_iff_lt_mul ha).mpr h₃a
    have hL : 1 ≤ (k-n)/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    have hR : 3 ≤ (2*k-n)/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    omega
  have hq_ge : 1 ≤ k/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
  have hq_lt : k/a < 2 := (Nat.div_lt_iff_lt_mul ha).mpr (by omega)
  have hq : k/a = 1 := by omega
  rw [hq,mul_one]
  by_cases hb : exceptional n k a
  · have hR : 1 ≤ (2*k-n)/a := (Nat.le_div_iff_mul_le ha).mpr (by omega)
    simp only [if_pos hb]
    have hh : 2 ≤ (2*k-n)/a + 1 := by omega
    exact hh.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)
  have hR : 2 ≤ (2*k-n)/a := (Nat.le_div_iff_mul_le ha).mpr (by
    unfold exceptional at hb
    omega)
  simp only [if_neg hb,add_zero]
  exact hR.trans (Nat.le_add_left _ _)

end OMA.A291545

namespace OMA.A291545
open OMA.S_oeis_a291545 Finset

private lemma exceptional_exponent_unique {p n k i j : ℕ} (hp : p.Prime) (hk : 3*n ≤ k)
    (hi : exceptional n k (p^i)) (hj : exceptional n k (p^j)) : i = j := by
  have no_less {i j : ℕ} (hi : exceptional n k (p^i)) (hj : exceptional n k (p^j)) : ¬ i < j := by
    intro hij
    have h₁ := exceptional_large hk hi
    have h₂ : 2*p^i ≤ p^j := calc
      2*p^i ≤ p*p^i := Nat.mul_le_mul_right _ hp.two_le
      _ = p^(i+1) := by rw [pow_succ']
      _ ≤ p^j := Nat.pow_le_pow_right hp.pos (by omega)
    exact (not_le_of_gt h₁) (h₂.trans hj.2)
  exact le_antisymm (le_of_not_gt (no_less hj hi)) (le_of_not_gt (no_less hi hj))

private lemma valuation_sum_bound {n k p b : ℕ} (hp : p.Prime) (hk : 3*n ≤ k) (hk₀ : 36 ≤ k)
    (hnp : ∀ q, q.Prime → ¬ exceptional n k q) (hb : 1 < b) :
    (∑ i ∈ Ico 1 b, 2*(k/p^i)) ≤ ∑ i ∈ Ico 1 b, ((k-n)/p^i+(2*k-n)/p^i) := by
  let s := Ico 1 b
  let f := fun i : ℕ => 2*(k/p^i)
  let g := fun i : ℕ => (k-n)/p^i+(2*k-n)/p^i
  change s.sum f ≤ s.sum g
  have bnd (i : ℕ) : f i ≤ g i + (if exceptional n k (p^i) then 1 else 0) :=
    floor_valuation_bound hk (pow_pos hp.pos i)
  by_cases hex : ∃ e ∈ s, exceptional n k (p^e)
  · obtain ⟨e,hes,hee⟩ := hex
    have he1 : e ≠ 1 := by
      intro h
      subst e
      exact hnp p hp (by simpa using hee)
    have he2 : 2 ≤ e := by have := (Finset.mem_Ico.mp hes).1; omega
    have hp2 : p^2 ≤ k := (Nat.pow_le_pow_right hp.pos he2).trans hee.2
    have hp6 : 6*p ≤ k := by
      by_cases h : p ≤ 6
      · omega
      · exact (Nat.mul_le_mul_right p (show 6 ≤ p by omega)).trans (by simpa [pow_two] using hp2)
    have surplus : f 1+1 ≤ g 1 := by
      have h := floor_slack hk hp.pos (s := 2) (by omega)
      simp only [f,g,pow_one]
      omega
    have debt : f e ≤ g e+1 := by simpa only [if_pos hee] using bnd e
    have h₁ : 1 ∈ s.erase e := Finset.mem_erase.mpr ⟨he1.symm,Finset.mem_Ico.mpr ⟨le_rfl,hb⟩⟩
    let tail := (s.erase e).erase 1
    have htail : tail.sum f ≤ tail.sum g := by
      apply Finset.sum_le_sum
      intro i hi
      have hie : i ≠ e := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
      have hne : ¬ exceptional n k (p^i) := fun h => hie (exceptional_exponent_unique hp hk h hee)
      simpa [hne] using bnd i
    have expand (F : ℕ → ℕ) : s.sum F = tail.sum F + F 1 + F e := by
      dsimp [tail]
      rw [Finset.sum_erase_add _ F h₁, Finset.sum_erase_add _ F hes]
    rw [expand f,expand g]
    omega
  · apply Finset.sum_le_sum
    intro i hi
    have hn : ¬ exceptional n k (p^i) := fun h => hex ⟨i,hi,h⟩
    simpa [hn] using bnd i

end OMA.A291545

namespace OMA.A291545
open OMA.S_oeis_a291545 Finset

private lemma factorial_window {lo hi : ℕ} (hle : lo ≤ hi) :
    lo.factorial * (∏ i ∈ Icc (lo+1) hi, i) = hi.factorial := by
  have he : Icc (lo+1) hi = Ico (lo+1) (hi+1) := by
    ext i
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  rw [he, ← prod_Ico_id_eq_factorial lo, ← prod_Ico_id_eq_factorial hi]
  exact Finset.prod_Ico_consecutive id (by omega) (by omega)

private lemma admissible_factorial {n k : ℕ} (h : n < k) :
    Admissible n k ↔ k.factorial * k.factorial ∣ (k-n).factorial * (2*k-n).factorial := by
  unfold Admissible
  rw [and_iff_right h]
  let L := ∏ i ∈ Icc (k-n+1) k, i
  let R := ∏ i ∈ Icc (k+1) (2*k-n), i
  change L ∣ R ↔ _
  have hL : (k-n).factorial * L = k.factorial := factorial_window (Nat.sub_le _ _)
  have hR : k.factorial * R = (2*k-n).factorial := factorial_window (by omega)
  let C := (k-n).factorial*k.factorial
  have hC : 0 < C := Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
  have hLC : L*C = k.factorial*k.factorial := by
    calc
      L*C = ((k-n).factorial*L)*k.factorial := by dsimp [C]; ring
      _ = _ := by rw [hL]
  have hRC : R*C = (k-n).factorial*(2*k-n).factorial := by
    calc
      R*C = (k-n).factorial*(k.factorial*R) := by dsimp [C]; ring
      _ = _ := by rw [hR]
  rw [← hLC, ← hRC]
  exact (Nat.mul_dvd_mul_iff_right hC).symm

private lemma admissible_of_no_prime {n k : ℕ} (hk : 3*n ≤ k) (hk₀ : 36 ≤ k)
    (hnp : ∀ p, p.Prime → ¬ exceptional n k p) : Admissible n k := by
  rw [admissible_factorial (by omega)]
  apply (Nat.factorization_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))).mp
  intro p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _),
    Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  simp only [Finsupp.add_apply]
  by_cases hp : p.Prime
  · let b := 2*k+1
    have hlog (t : ℕ) (ht : t ≤ 2*k) : p.log t < b :=
      (Nat.log_le_self _ _).trans_lt (by dsimp [b]; omega)
    rw [Nat.factorization_factorial hp (hlog k (by omega)),
        Nat.factorization_factorial hp (hlog (k-n) (by omega)),
        Nat.factorization_factorial hp (hlog (2*k-n) (by omega)),
        ← two_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact valuation_sum_bound hp hk hk₀ hnp (by dsimp [b]; omega)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma no_prime_of_admissible {n k p : ℕ} (had : Admissible n k) (hp : p.Prime) :
    ¬ exceptional n k p := by
  rintro ⟨hlo,hhi⟩
  obtain ⟨hk,hdiv⟩ := had
  have hin : p ∈ Icc (k-n+1) k := Finset.mem_Icc.mpr ⟨by omega,hhi⟩
  have hd := (Finset.dvd_prod_of_mem (fun x : ℕ => x) hin).trans hdiv
  obtain ⟨x,hx,hpD⟩ := (hp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
  obtain ⟨hx₀,hx₁⟩ := Finset.mem_Icc.mp hx
  obtain ⟨t,ht⟩ := hpD
  have ht₂ : 2 ≤ t := by
    by_contra! h
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with h₀ | h₁ <;> simp_all <;> omega
  have hb := Nat.mul_le_mul_left p ht₂
  rw [← ht] at hb
  omega

end OMA.A291545

namespace OMA.A291545
open OMA.S_oeis_a291545 Finset

private lemma greatest_prime_le (x : ℕ) (hx : 2 ≤ x) :
    ∃ p, p.Prime ∧ p ≤ x ∧ ∀ q, q.Prime → q ≤ x → q ≤ p := by
  have hs : x.primesLE.Nonempty := ⟨2, Nat.mem_primesLE.mpr ⟨hx,Nat.prime_two⟩⟩
  let p := x.primesLE.max' hs
  have hp := Nat.mem_primesLE.mp (Finset.max'_mem _ hs)
  exact ⟨p,hp.2,hp.1,fun q hq hqx =>
    Finset.le_max' _ _ (Nat.mem_primesLE.mpr ⟨hqx,hq⟩)⟩

private def gapSet (j : ℕ) : Set ℕ :=
  {p | p.Prime ∧ ∀ i ∈ Icc 1 j, ¬ (p+i).Prime}

private lemma gap_nonempty (j : ℕ) : (gapSet j).Nonempty := by
  let X := (j+2).factorial
  have hX : 0 < X := Nat.factorial_pos _
  obtain ⟨p,hp,hpx,hmax⟩ := greatest_prime_le (X+1) (by omega)
  refine ⟨p,hp,fun i hi hpi => ?_⟩
  obtain ⟨hi₀,hi₁⟩ := Finset.mem_Icc.mp hi
  have hlarge : X+1 < p+i := by
    by_contra! h
    have hle := hmax (p+i) hpi h
    omega
  let t := p+i-X
  have ht₂ : 2 ≤ t := by dsimp [t]; omega
  have htj : t ≤ j+2 := by dsimp [t]; omega
  have htd : t ∣ X := Nat.dvd_factorial (by omega) htj
  have hte : X+t=p+i := by dsimp [t]; omega
  have htp : t ∣ p+i := hte ▸ htd.add (dvd_refl t)
  rcases (Nat.dvd_prime hpi).mp htp with h | h <;> omega

private lemma first_gap_mem (j : ℕ) : A104138 j ∈ gapSet j :=
  Nat.sInf_mem (gap_nonempty j)

private lemma lower_bound {n k : ℕ} (hn : 6 < n) (hk : Admissible n k) :
    A104138 ((n+1)/2) + (n+1)/2 ≤ k := by
  let j := (n+1)/2
  have hk₀ := hk.1
  obtain ⟨p,hp,hpL,hpmax⟩ := greatest_prime_le (k-j) (by dsimp [j]; omega)
  have hgap : p ∈ gapSet j := by
    refine ⟨hp,fun i hi hpi => ?_⟩
    have hib := Finset.mem_Icc.mp hi
    by_cases hh : p+i ≤ k-j
    · have he := hpmax _ hpi hh
      omega
    · exact no_prime_of_admissible hk hpi ⟨by dsimp [j] at hh; omega,by omega⟩
  have hmin : A104138 j ≤ p := Nat.sInf_le (s := gapSet j) hgap
  change A104138 j + j ≤ k
  omega

private lemma next_prime_within_six (p : ℕ) (hp : p.Prime) (hb : p < 36) :
    ∃ t, 1 ≤ t ∧ t ≤ 6 ∧ (p+t).Prime := by
  have h : ∀ q : Fin 36, q.val.Prime → ∃ t : Fin 7, 1 ≤ t.val ∧ (q.val+t.val).Prime := by
    decide +kernel
  obtain ⟨t,ht,hprime⟩ := h ⟨p,hb⟩ hp
  exact ⟨t.val,ht,by have := t.isLt; omega,hprime⟩

private lemma small_gap_admissible {n p : ℕ} (hn₀ : 6 < n) (hp₀ : p < 36)
    (hp : p ∈ gapSet ((n+1)/2)) : Admissible n (p+(n+1)/2) := by
  obtain ⟨t,ht₀,ht₁,htp⟩ := next_prime_within_six p hp.1 hp₀
  have hj : (n+1)/2 < t := by
    by_contra! h
    exact hp.2 t (Finset.mem_Icc.mpr ⟨ht₀,h⟩) htp
  have hn₁ : n < 11 := by omega
  have hpress : ∀ q : Fin 36, q.val.Prime →
      (∀ i : Fin 5, 1 ≤ i.val → ¬ (q.val+i.val).Prime) → q.val = 23 ∨ q.val = 31 := by
    decide +kernel
  have hfour : 4 ≤ (n+1)/2 := by omega
  have hpe := hpress ⟨p,hp₀⟩ hp.1 (fun i hi => hp.2 _ (Finset.mem_Icc.mpr ⟨hi,by omega⟩))
  rcases hpe with he | he <;> change p = _ at he <;> subst p <;>
    interval_cases n <;> simp only [Admissible] <;> decide +kernel

end OMA.A291545

namespace OMA.A291545
open OMA.S_oeis_a291545 Finset

private lemma candidate_admissible (n : ℕ) (hn : 6 < n) :
    Admissible n (A104138 ((n+1)/2)+(n+1)/2) := by
  let j := (n+1)/2
  let p := A104138 j
  have hp : p ∈ gapSet j := first_gap_mem j
  change Admissible n (p+j)
  by_cases hsmall : p < 36
  · exact small_gap_admissible hn hsmall hp
  obtain ⟨q,hq,hqp,hq5⟩ := OMA.A102237Nagura.Nagura.nagura p (by omega)
  have qfar : p+j < q := by
    by_contra! h
    have bad := hp.2 (q-p) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    rw [show p+(q-p)=q by omega] at bad
    exact bad hq
  have hn2j : n ≤ 2*j := by dsimp [j]; omega
  apply admissible_of_no_prime (by omega) (by omega)
  intro t ht
  rintro ⟨hlo,hhi⟩
  change p+j-j < t at hlo
  have bad := hp.2 (t-p) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  rw [show p+(t-p)=t by omega] at bad
  exact bad ht

end OMA.A291545

theorem OMA.solution : type_of% @OMA.S_oeis_a291545.main := by
  intro n hn
  exact ⟨OMA.A291545.candidate_admissible n hn,
    fun _ hk => OMA.A291545.lower_bound hn hk⟩
