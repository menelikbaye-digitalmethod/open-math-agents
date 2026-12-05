import OMAReductions.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3
import Mathlib

/-!
Clearing the denominators gives a complementary divisor of the interval lcm.
For large right endpoints, primes above one third of the endpoint divide the
singleton denominator, and primes above one half determine the complementary
divisor modulo their product. A sharpened Chebyshev bound makes that product
larger than the complementary divisor.

The Chebyshev estimates are copied from the merged proof oeis-a102237, which
credits OeisA110835.conjecture.R2.H1. The improved upper bound uses the second
interval on which the Chebyshev weight equals one.
-/

namespace Erdos288R3H1

open Real Finset ArithmeticFunction

namespace Nagura

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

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

theorem T_div (N d : ℕ) (_hd : 0 < d) :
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


end Nagura

open scoped Chebyshev

private def primeBand (a b : ℕ) : Finset ℕ := (Ioc a b).filter Nat.Prime

private def primeProduct (a b : ℕ) : ℕ := ∏ p ∈ primeBand a b, p

private lemma primeProduct_pos (a b : ℕ) : 0 < primeProduct a b := by
  apply Finset.prod_pos
  exact fun p hp => (mem_filter.mp hp).2.pos

private lemma log_primeProduct {a b : ℕ} (hab : a ≤ b) :
    Real.log (primeProduct a b) = θ (b : ℝ) - θ (a : ℝ) := by
  rw [primeProduct, Nat.cast_prod, Real.log_prod]
  · simp only [Chebyshev.theta, Nat.floor_natCast, sum_filter, primeBand]
    rw [← sum_Ioc_consecutive _ (Nat.zero_le a) hab]
    ring
  · intro p hp
    exact_mod_cast (mem_filter.mp hp).2.ne_zero

/-- The upper prime product controls the size of the complementary divisor. -/
private lemma large_endpoints :
    ∃ B : ℕ, 100 ≤ B ∧ ∀ b ≥ B,
      (primeBand (3 * b / 4) b).Nonempty ∧
        Nat.lcmUpto b < primeProduct (b / 2) b * primeProduct (b / 3) b := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let D : ℝ := |C| + 40
  refine ⟨max 6000 ⌈(2000 * D) ^ 2⌉₊, by omega, ?_⟩
  intro b hb
  have hb6000 : 6000 ≤ b := (le_max_left _ _).trans hb
  have hb6000' : (6000 : ℝ) ≤ b := by exact_mod_cast hb6000
  have hceil : (2000 * D) ^ 2 ≤ (b : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 6000 _).trans hb)
  have hsqrt : 2000 * D ≤ √(b : ℝ) :=
    (Real.le_sqrt (by dsimp [D]; positivity) (Nat.cast_nonneg b)).mpr hceil
  have herr : D * √(b : ℝ) + 3 ≤ (b : ℝ) / 1000 := by
    have hm := mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (b : ℝ))
    nlinarith only [hm, hb6000', Real.sq_sqrt (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
  have hdiff : ψ (b : ℝ) - θ (b : ℝ) ≤ C * √(b : ℝ) := hC b
  have hC' : C * √(b : ℝ) ≤ |C| * √(b : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)
  have hdiff' : ψ (b : ℝ) - θ (b : ℝ) ≤ (b : ℝ) / 1000 := by
    dsimp [D] at herr
    linarith [Real.sqrt_nonneg (b : ℝ)]
  have hlower : (0.919 : ℝ) * b ≤ θ (b : ℝ) := by
    have hl := Nagura.S_ge b
    rw [← Nagura.psi_nat] at hl
    have hm := mul_le_mul_of_nonneg_right Nagura.A_ge (Nat.cast_nonneg b)
    have hlog := Nagura.log_le_two_sqrt b (by omega)
    dsimp [D] at herr
    linarith [Real.sqrt_nonneg (b : ℝ)]
  have hupper (a : ℕ) (ha : a ≤ b) : θ (a : ℝ) ≤ (1.091 : ℝ) * a + (b : ℝ) / 1000 := by
    have hu := Nagura.S_le_U2 a
    rw [← Nagura.psi_nat] at hu
    have hA : (1026 / 875 : ℝ) * Nagura.A * a ≤ 1.091 * a := by
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg a)
      linarith [Nagura.A_le]
    have hs := Real.sqrt_le_sqrt (show (a : ℝ) ≤ b by exact_mod_cast ha)
    have habs : 0 ≤ |C| * √(b : ℝ) := by positivity
    dsimp [D] at herr
    linarith [Chebyshev.theta_le_psi (a : ℝ)]
  have hb2 : ((b / 2 : ℕ) : ℝ) ≤ (b : ℝ) / 2 := by
    exact_mod_cast Nat.cast_div_le (α := ℝ) (m := b) (n := 2)
  have hb3 : ((b / 3 : ℕ) : ℝ) ≤ (b : ℝ) / 3 := by
    exact_mod_cast Nat.cast_div_le (α := ℝ) (m := b) (n := 3)
  have hb4 : ((3 * b / 4 : ℕ) : ℝ) ≤ 3 * (b : ℝ) / 4 := by
    have h := Nat.cast_div_le (α := ℝ) (m := 3 * b) (n := 4)
    push_cast at h
    exact h
  constructor
  · have hpos : 0 < Real.log (primeProduct (3 * b / 4) b) := by
      rw [log_primeProduct (by omega)]
      linarith [hupper (3 * b / 4) (by omega)]
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [primeProduct, h] at hpos
  · have hpos : 0 < ((primeProduct (b / 2) b * primeProduct (b / 3) b : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (primeProduct_pos _ _) (primeProduct_pos _ _)
    have hL : (0 : ℝ) < (Nat.lcmUpto b : ℝ) := by exact_mod_cast Nat.lcmUpto_pos b
    have hlt : (Nat.lcmUpto b : ℝ) < ((primeProduct (b / 2) b * primeProduct (b / 3) b : ℕ) : ℝ) := by
      apply (Real.log_lt_log_iff hL hpos).mp
      rw [Nat.cast_mul, Real.log_mul
        (by exact_mod_cast (primeProduct_pos (b / 2) b).ne')
        (by exact_mod_cast (primeProduct_pos (b / 3) b).ne'),
        log_primeProduct (Nat.div_le_self _ _), log_primeProduct (Nat.div_le_self _ _),
        ← Chebyshev.psi_eq_log_lcmUpto]
      linarith [hupper (b / 2) (Nat.div_le_self _ _), hupper (b / 3) (Nat.div_le_self _ _)]
    exact_mod_cast hlt

private def intervalSum (a b : ℕ) : ℚ := ∑ j ∈ Icc a b, (j : ℚ)⁻¹

private def clearedSum (a b : ℕ) : ℕ := ∑ j ∈ Icc a b, Nat.lcmUpto b / j

private lemma pnat_sum_eq (a b : ℕ+) :
    (∑ j ∈ Set.Icc a b, (j⁻¹ : ℚ)) = intervalSum (a : ℕ) (b : ℕ) := by
  unfold intervalSum
  refine Finset.sum_bij (fun j _ => (j : ℕ)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    simpa only [Set.mem_toFinset, Set.mem_Icc, Finset.mem_Icc, PNat.coe_le_coe] using hj
  · intro i _ j _ hij
    exact Subtype.ext hij
  · intro j hj
    obtain ⟨haj, hjb⟩ := Finset.mem_Icc.mp hj
    let j' : ℕ+ := ⟨j, a.pos.trans_le haj⟩
    exact ⟨j', Set.mem_toFinset.mpr ⟨haj, hjb⟩, rfl⟩

private lemma dvd_lcmUpto {j b : ℕ} (hj : 0 < j) (hjb : j ≤ b) : j ∣ Nat.lcmUpto b :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hj, hjb⟩)

private lemma clear_denominators {a b d n : ℕ} (ha : 0 < a) (hd : 0 < d)
    (hn : intervalSum a b + (d : ℚ)⁻¹ = (n : ℚ)) :
    ∃ v : ℕ, 0 < v ∧ Nat.lcmUpto b = v * d ∧ clearedSum a b + v = n * Nat.lcmUpto b := by
  let L := Nat.lcmUpto b
  let S := clearedSum a b
  have hterm : (L : ℚ) * intervalSum a b = (S : ℚ) := by
    simp only [intervalSum, S, clearedSum, Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 := ha.trans_le (mem_Icc.mp hj).1
    have hjL : j ∣ L := dvd_lcmUpto hj0 (mem_Icc.mp hj).2
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast hj0.ne'
    rw [← div_eq_mul_inv, div_eq_iff hjq]
    exact_mod_cast (Nat.div_mul_cancel hjL).symm
  have hq : (S : ℚ) + (L : ℚ) / (d : ℚ) = (n : ℚ) * L := by
    linear_combination (L : ℚ) * hn + -hterm
  have hnat : S * d + L = (n * L) * d := by
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp [hdq] at hq
    have hnat' : S * d + L = L * d * n := by exact_mod_cast hq
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using hnat'
  have hle : S ≤ n * L := Nat.le_of_mul_le_mul_right (by omega) hd
  let v := n * L - S
  have hL : L = v * d := by
    dsimp [v]
    rw [Nat.sub_mul]
    omega
  have hv : 0 < v := by
    by_contra! h
    have hv0 : v = 0 := by omega
    rw [hv0, zero_mul] at hL
    exact Nat.lcmUpto_ne_zero b hL
  refine ⟨v, hv, hL, ?_⟩
  change S + v = n * L
  dsimp [v]
  omega

private lemma prime_dvd_quotient {p j b : ℕ} (hp : p.Prime) (hpL : p ∣ Nat.lcmUpto b)
    (hjL : j ∣ Nat.lcmUpto b) (hj : ¬p ∣ j) : p ∣ Nat.lcmUpto b / j := by
  rw [← Nat.div_mul_cancel hjL] at hpL
  exact (hp.dvd_mul.mp hpL).resolve_right hj

private lemma primeProduct_dvd {a b m : ℕ}
    (hm : ∀ p ∈ primeBand a b, p ∣ m) : primeProduct a b ∣ m := by
  classical
  have product_dvd (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime)
      (hdvd : ∀ p ∈ s, p ∣ m) : (∏ p ∈ s, p) ∣ m := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
      have hp := hprime p (mem_insert_self p s)
      have hs : ∀ q ∈ s, q.Prime := fun q hq => hprime q (mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ s, q) := by
        apply Nat.Coprime.prod_right
        exact fun q hq => (Nat.coprime_primes hp (hs q hq)).mpr (by
          rintro rfl
          exact hps hq)
      rw [prod_insert hps]
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd p (mem_insert_self p s))
        (ih hs fun q hq => hdvd q (mem_insert_of_mem hq))
  exact product_dvd _ (fun _ hp => (mem_filter.mp hp).2) hm

/-- Above (b/3), an interval containing either of the two possible multiples of
(p) has reduced denominator divisible by (p). -/
private lemma prime_dvd_singleton {a b d n v p : ℕ}
    (ha : 0 < a) (hp : p.Prime) (hp3 : 3 < p) (hpb : p ≤ b) (hb : b < 3 * p)
    (hm : p ∈ Icc a b ∨ 2 * p ∈ Icc a b)
    (hL : Nat.lcmUpto b = v * d) (hS : clearedSum a b + v = n * Nat.lcmUpto b) : p ∣ d := by
  let L := Nat.lcmUpto b
  let s := Icc a b
  have hpL : p ∣ L := dvd_lcmUpto hp.pos hpb
  have hb2 : b < p ^ 2 := by
    rw [pow_two]
    exact hb.trans (Nat.mul_lt_mul_of_pos_right hp3 hp.pos)
  have hsq : ¬p ^ 2 ∣ L := by
    rw [hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero b), Nat.factorization_lcmUpto b hp]
    exact not_le.mpr (Nat.log_lt_of_lt_pow (hp.pos.trans_le hpb).ne' hb2)
  have hpQuot : ¬p ∣ L / p := by
    simpa only [Nat.dvd_div_iff_mul_dvd hpL, pow_two] using hsq
  let : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := ((L / p : ℕ) : ZMod p)
  have hx : x ≠ 0 := fun h => hpQuot ((ZMod.natCast_eq_zero_iff _ _).mp h)
  let k : ℕ := (if p ∈ s then 2 else 0) + (if 2 * p ∈ s then 1 else 0)
  have hk : 0 < k ∧ k ≤ 3 := by
    change p ∈ s ∨ 2 * p ∈ s at hm
    dsimp [k]
    split_ifs <;> simp_all
  have hk0 : (k : ZMod p) ≠ 0 := by
    intro h
    exact (not_le.mpr (hk.2.trans_lt hp3)) (Nat.le_of_dvd hk.1 ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hcalc : 2 * (clearedSum a b : ZMod p) = (k : ZMod p) * x := by
    change (2 : ZMod p) * ↑(∑ j ∈ s, L / j) = _
    simp only [Nat.cast_sum, mul_sum]
    calc
      _ = ∑ j ∈ s, ((if j = p then 2 * x else 0) + (if j = 2 * p then x else 0)) := by
        apply sum_congr rfl
        intro j hj
        have hj' := mem_Icc.mp hj
        by_cases h1 : j = p
        · subst j
          have hpne : p ≠ 2 * p := by omega
          simp [hpne, x]
        by_cases h2 : j = 2 * p
        · subst j
          have hmul : 2 * (L / (2 * p)) = L / p := by
            apply Nat.eq_of_mul_eq_mul_right hp.pos
            calc
              2 * (L / (2 * p)) * p = L / (2 * p) * (2 * p) := by ring
              _ = L := Nat.div_mul_cancel (dvd_lcmUpto (by omega) hj'.2)
              _ = L / p * p := (Nat.div_mul_cancel hpL).symm
          have hcast : (2 : ZMod p) * ↑(L / (2 * p)) = x := by
            simpa only [Nat.cast_mul, Nat.cast_ofNat] using
              congrArg (fun m : ℕ => (m : ZMod p)) hmul
          simpa [h1] using hcast
        have hndvd : ¬p ∣ j := by
          rintro ⟨c, rfl⟩
          have hc1 : 0 < c := by
            by_contra! h
            simp [show c = 0 by omega] at hj'
            omega
          have hc3 : c < 3 := by
            by_contra! hc
            have := Nat.mul_le_mul_left p hc
            omega
          interval_cases c <;> simp_all [mul_comm]
        have hjL := dvd_lcmUpto (ha.trans_le hj'.1) hj'.2
        have hzero := (ZMod.natCast_eq_zero_iff _ _).mpr (prime_dvd_quotient hp hpL hjL hndvd)
        change ((L / j : ℕ) : ZMod p) = 0 at hzero
        simp [h1, h2, hzero]
      _ = _ := by
        rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
        dsimp [k]
        split_ifs <;> push_cast <;> ring
  by_contra hnd
  have hpv : p ∣ v := by
    have := hpL
    change p ∣ Nat.lcmUpto b at this
    rw [hL] at this
    exact (hp.dvd_mul.mp this).resolve_right hnd
  have hpS : p ∣ clearedSum a b := by
    have hnL : p ∣ n * Nat.lcmUpto b := dvd_mul_of_dvd_right hpL n
    rw [← hS] at hnL
    exact (Nat.dvd_add_iff_left hpv).mpr hnL
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr hpS, mul_zero] at hcalc
  exact (mul_ne_zero hk0 hx) hcalc.symm

private lemma endpoint_residue {a b n v : ℕ} (ha : 0 < a) (hab : a ≤ b / 2)
    (hS : clearedSum a b + v = n * Nat.lcmUpto b) :
    Nat.ModEq (primeProduct (b / 2) b) v
      ((primeProduct (b / 2) b - 1) * clearedSum 1 b) := by
  let P := primeProduct (b / 2) b
  let L := Nat.lcmUpto b
  let M := ∑ j ∈ Ico 1 a, L / j
  have hPL : P ∣ L := by
    apply primeProduct_dvd
    intro p hp
    obtain ⟨hp', hprime⟩ := mem_filter.mp hp
    exact dvd_lcmUpto hprime.pos (mem_Ioc.mp hp').2
  have hPM : P ∣ M := by
    apply dvd_sum
    intro j hj
    obtain ⟨hj1, hja⟩ := mem_Ico.mp hj
    apply primeProduct_dvd
    intro p hp
    obtain ⟨hp', hprime⟩ := mem_filter.mp hp
    obtain ⟨hp2, hpb⟩ := mem_Ioc.mp hp'
    have hjL : j ∣ L := dvd_lcmUpto hj1 (by omega)
    exact prime_dvd_quotient hprime (dvd_lcmUpto hprime.pos hpb) hjL
      (fun h => by have := Nat.le_of_dvd hj1 h; omega)
  have hsplit : M + clearedSum a b = clearedSum 1 b := by
    have hIcc (x : ℕ) : Icc x b = Ico x (b + 1) := by
      ext j
      simp only [mem_Icc, mem_Ico]
      omega
    simpa only [M, L, clearedSum, hIcc] using
      (sum_Ico_consecutive (fun j => Nat.lcmUpto b / j) ha (show a ≤ b + 1 by omega))
  have hdvd : P ∣ clearedSum 1 b + v := by
    rw [← hsplit, add_assoc, hS]
    exact dvd_add hPM (dvd_mul_of_dvd_right hPL n)
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  change (v : ZMod P) = ↑((P - 1) * clearedSum 1 b)
  rw [Nat.cast_mul, Nat.cast_sub (primeProduct_pos _ _), ZMod.natCast_self, Nat.cast_one, zero_sub]
  push_cast at hz
  linear_combination hz

private lemma tailSum_le {c b : ℕ} (hcb : c ≤ b) :
    (∑ j ∈ Ioc c b, (j : ℚ)⁻¹) ≤ ((b : ℚ) - c) / ((c : ℚ) + 1) := by
  calc
    _ ≤ ∑ _j ∈ Ioc c b, ((c : ℚ) + 1)⁻¹ := by
      apply sum_le_sum
      intro j hj
      have hj' : (c : ℚ) + 1 ≤ j := by
        exact_mod_cast (Nat.succ_le_of_lt (mem_Ioc.mp hj).1)
      exact inv_anti₀ (by positivity) hj'
    _ = _ := by
      rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, Nat.cast_sub hcb, div_eq_mul_inv]

private lemma tail_bounds {b : ℕ} (hb : 100 ≤ b) :
    (∑ j ∈ Ioc (b / 2) b, (j : ℚ)⁻¹) ≤ 9 / 10 ∧
      (∑ j ∈ Ioc (3 * b / 4) b, (j : ℚ)⁻¹) ≤ 7 / 20 := by
  let h := b / 2
  let c := 3 * b / 4
  have hhc : h ≤ c := by dsimp [h, c]; omega
  have hcb : c ≤ b := by dsimp [c]; omega
  have hbq : (100 : ℚ) ≤ b := by exact_mod_cast hb
  have hhq : (b : ℚ) ≤ 2 * ((h : ℚ) + 1) := by
    exact_mod_cast (show b ≤ 2 * (h + 1) by dsimp [h]; omega)
  have hcq : (4 : ℚ) * c ≤ 3 * b := by
    exact_mod_cast (show 4 * c ≤ 3 * b by dsimp [c]; omega)
  have hcq' : (3 : ℚ) * b ≤ 4 * ((c : ℚ) + 1) := by
    exact_mod_cast (show 3 * b ≤ 4 * (c + 1) by dsimp [c]; omega)
  have hfirst : ((c : ℚ) - h) / ((h : ℚ) + 1) ≤ 11 / 20 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hlast : ((b : ℚ) - c) / ((c : ℚ) + 1) ≤ 7 / 20 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have hs₁ := (tailSum_le hhc).trans hfirst
  have hs₂ := (tailSum_le hcb).trans hlast
  change (∑ j ∈ Ioc h b, (j : ℚ)⁻¹) ≤ 9 / 10 ∧ (∑ j ∈ Ioc c b, (j : ℚ)⁻¹) ≤ 7 / 20
  refine ⟨?_, hs₂⟩
  rw [← sum_Ioc_consecutive _ hhc hcb]
  linarith

private lemma intervalSum_le_tail {a b c : ℕ} (hca : c < a) :
    intervalSum a b ≤ ∑ j ∈ Ioc c b, (j : ℚ)⁻¹ := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    obtain ⟨haj, hjb⟩ := mem_Icc.mp hj
    exact mem_Ioc.mpr ⟨hca.trans_le haj, hjb⟩
  · intro j _ _
    positivity

/-- If the left endpoint exceeds (b/2), the interval and singleton cannot sum
to a positive integer once there is a prime above (3b/4). -/
private lemma left_endpoint_le_half {a b d n v : ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hd : 0 < d) (hnpos : 0 < n) (hb : 100 ≤ b)
    (hprime : (primeBand (3 * b / 4) b).Nonempty)
    (hn : intervalSum a b + (d : ℚ)⁻¹ = (n : ℚ))
    (hL : Nat.lcmUpto b = v * d) (hS : clearedSum a b + v = n * Nat.lcmUpto b) :
    a ≤ b / 2 := by
  by_contra! hhalf
  have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast hnpos
  obtain ⟨p, hp⟩ := hprime
  obtain ⟨hpmem, hp⟩ := mem_filter.mp hp
  obtain ⟨hp4, hpb⟩ := mem_Ioc.mp hpmem
  have htail := tail_bounds hb
  by_cases hap : a ≤ p
  · have hpd : p ∣ d :=
      prime_dvd_singleton ha hp (by omega) hpb (by omega) (Or.inl (mem_Icc.mpr ⟨hap, hpb⟩)) hL hS
    have hd11 : 11 ≤ d := (show 11 ≤ p by omega).trans (Nat.le_of_dvd hd hpd)
    have hdinv : (d : ℚ)⁻¹ ≤ (11 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd11)
    have hsum := (intervalSum_le_tail hhalf).trans htail.1
    norm_num at hdinv
    linarith
  · have hca : 3 * b / 4 < a := by omega
    have hsum := (intervalSum_le_tail hca).trans htail.2
    by_cases hd1 : d = 1
    · have hsum_pos : 0 < intervalSum a b := by
        apply sum_pos (fun j hj => ?_) ⟨a, mem_Icc.mpr ⟨le_rfl, hab⟩⟩
        have hj0 := ha.trans_le (mem_Icc.mp hj).1
        positivity
      have hn' : intervalSum a b + 1 = (n : ℚ) := by simpa [hd1] using hn
      have hn_lt : (1 : ℚ) < n := by linarith
      have hn2 : (2 : ℚ) ≤ n := by
        have hn_nat : 1 < n := by exact_mod_cast hn_lt
        exact_mod_cast (Nat.succ_le_of_lt hn_nat)
      linarith
    · have hd2 : 2 ≤ d := by omega
      have hdinv : (d : ℚ)⁻¹ ≤ (2 : ℚ)⁻¹ := inv_anti₀ (by norm_num) (by exact_mod_cast hd2)
      norm_num at hdinv
      linarith

end Erdos288R3H1

open Erdos288R3H1 in
theorem OMA.solution : OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3.H1 := by
  classical
  unfold OMA.R_Erdos288_erdos_288_variants_i2_card_eq_1_R3.H1
  obtain ⟨B, hB, hlarge⟩ := large_endpoints
  refine ⟨⟨B, by omega⟩, ?_⟩
  intro a b d n hab hn
  rw [pnat_sum_eq] at hn
  obtain ⟨v, hv, hL, hS⟩ := clear_denominators a.pos d.pos hn
  dsimp only
  refine ⟨v, hv, hL, ?_⟩
  intro hBb
  have hbB : B ≤ (b : ℕ) := hBb
  obtain ⟨hprime, hsize⟩ := hlarge b hbB
  have haHalf : (a : ℕ) ≤ (b : ℕ) / 2 :=
    left_endpoint_le_half a.pos hab d.pos n.pos (hB.trans hbB) hprime hn hL hS
  have hU : primeProduct ((b : ℕ) / 3) b ∣ (d : ℕ) := by
    apply primeProduct_dvd
    intro p hp
    obtain ⟨hpmem, hprime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp3, hpb⟩ := Finset.mem_Ioc.mp hpmem
    change (b : ℕ) / 3 < p at hp3
    change p ≤ (b : ℕ) at hpb
    have hpgt : 3 < p := by omega
    have hbp : (b : ℕ) < 3 * p := by omega
    apply prime_dvd_singleton a.pos hprime hpgt hpb hbp _ hL hS
    by_cases hap : (a : ℕ) ≤ p
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hap, hpb⟩)
    · have h₁ : (a : ℕ) ≤ 2 * p := by omega
      have h₂ : 2 * p ≤ (b : ℕ) := by omega
      exact Or.inr (Finset.mem_Icc.mpr ⟨h₁, h₂⟩)
  have hUv : primeProduct ((b : ℕ) / 3) b * v ≤ Nat.lcmUpto b := by
    rw [hL, mul_comm v]
    exact Nat.mul_le_mul_right v (Nat.le_of_dvd d.pos hU)
  have hsmall : v < primeProduct ((b : ℕ) / 2) b := by
    apply Nat.lt_of_mul_lt_mul_left (a := primeProduct ((b : ℕ) / 3) b)
    rw [mul_comm (primeProduct ((b : ℕ) / 3) b) (primeProduct ((b : ℕ) / 2) b)]
    exact hUv.trans_lt hsize
  exact ⟨hsmall, hUv, endpoint_residue a.pos haHalf hS⟩
