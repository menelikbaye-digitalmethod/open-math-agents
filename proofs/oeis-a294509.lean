import OMAStatements.S_oeis_a294509
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of OEIS A294509 (Sondow and Wilson Conjecture)

For every `n ≥ 1` with `n ≠ 5` and every `m > n`,
`min_{1 ≤ k ≤ n} (π(n*k) - π(n)*π(k)) ≤ π(n*m) - π(n)*π(m)`.

The proof has four concise parts:
1. Chebyshev's period-30 identity `A30(x) = T(x) - T(x/2) - T(x/3) - T(x/5) + T(x/30)`,
   which yields both `ψ(x) ≥ 0.9212*x - 5*log x` (`x ≥ 30`) and
   `ψ(x) ≤ 1.106*x + 3.5*(log x)^2` (`x ≥ 1`) with no precomputed `lcm` tables.
2. Explicit upper (`N ≥ 150`) and lower (`N ≥ 1000`) bounds on `π(N)` via partial summation
   and Costa Pereira's bound (`Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`).
3. A single unified quadratic asymptotic lemma covering all `n ≥ 3, n ≠ 5` for large `m`,
   plus direct cases `n = 1`, `n = 2` (Bertrand's postulate), and `n ≥ 1200`.
4. A zero-data kernel finite checker using a GMP bitmask sieve up to `108000`,
   generic SWAR popcount, a dynamically built prefix-sum tree, and adaptive interval bisection.
-/

namespace OMA.P_oeis_a294509

open Real Finset Chebyshev
open scoped BigOperators ArithmeticFunction.vonMangoldt

private abbrev f := OMA.S_oeis_a294509.f
private abbrev a := OMA.S_oeis_a294509.a

private lemma a_le_f_of_witness {n m k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h : f n k ≤ f n m) : a n ≤ (f n m : WithTop ℤ) :=
  le_trans (Finset.min_le (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨hk1, hkn⟩)))
    (WithTop.coe_le_coe.mpr h)

private lemma a_le_f_of_pi_add_one {n m : ℕ} (hn : 1 ≤ n)
    (h : Nat.primeCounting n * (Nat.primeCounting m + 1) ≤ Nat.primeCounting (n * m)) :
    a n ≤ (f n m : WithTop ℤ) := by
  apply a_le_f_of_witness le_rfl hn
  unfold f OMA.S_oeis_a294509.f
  have h1 : Nat.primeCounting 1 = 0 := by decide
  rw [mul_one, h1, Nat.cast_zero]
  have hZ : ((Nat.primeCounting n : ℤ) * ((Nat.primeCounting m : ℤ) + 1)) ≤
      (Nat.primeCounting (n * m) : ℤ) := by exact_mod_cast h
  linarith

private lemma a_le_f_of_nat_ineq {n m k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (h : Nat.primeCounting (n * k) + Nat.primeCounting n * Nat.primeCounting m ≤
      Nat.primeCounting (n * m) + Nat.primeCounting n * Nat.primeCounting k) :
    a n ≤ (f n m : WithTop ℤ) := by
  apply a_le_f_of_witness hk1 hkn
  unfold f OMA.S_oeis_a294509.f
  have hZ : (Nat.primeCounting (n * k) : ℤ) + (Nat.primeCounting n : ℤ) * Nat.primeCounting m ≤
      (Nat.primeCounting (n * m) : ℤ) + (Nat.primeCounting n : ℤ) * Nat.primeCounting k := by
    exact_mod_cast h
  linarith

/-! ### Part 1: Chebyshev's period-30 identity and explicit ψ bounds -/

private noncomputable def T (x : ℝ) : ℝ := ∑ k ∈ Icc 1 ⌊x⌋₊, log (k : ℝ)

private lemma log_fact_lower : ∀ n : ℕ, 1 ≤ n →
    (n : ℝ) * log n - n + 1 ≤ ∑ k ∈ Icc 1 n, log (k : ℝ)
  | 0, h => by omega
  | 1, _ => by simp
  | n + 2, _ => by
    have ih := log_fact_lower (n + 1) (by omega)
    rw [show Icc 1 (n + 2) = insert (n + 2) (Icc 1 (n + 1)) by ext k; simp [mem_Icc]; omega,
      sum_insert (by simp)]
    have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hstep : log ((n + 2 : ℕ) / (n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) / (n + 1 : ℕ) : ℝ) - 1 :=
      log_le_sub_one_of_pos (by positivity)
    rw [log_div (by positivity) (by positivity)] at hstep
    have hmul : ((n + 1 : ℕ) : ℝ) * (log (n + 2 : ℕ) - log (n + 1 : ℕ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hstep hpos.le
      have hrhs : ((n + 1 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1) = 1 := by
        field_simp; push_cast; ring
      linarith
    push_cast at hmul ih ⊢
    linarith

private lemma log_fact_upper : ∀ n : ℕ, 1 ≤ n →
    ∑ k ∈ Icc 1 n, log (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * log (n + 1 : ℕ) - n
  | 0, h => by omega
  | 1, _ => by
    simp only [Icc_self, sum_singleton, Nat.cast_one, log_one, Nat.reduceAdd, Nat.cast_ofNat]
    have := log_two_gt_d9
    linarith
  | n + 2, _ => by
    have ih := log_fact_upper (n + 1) (by omega)
    rw [show Icc 1 (n + 2) = insert (n + 2) (Icc 1 (n + 1)) by ext k; simp [mem_Icc]; omega,
      sum_insert (by simp)]
    have hpos : (0 : ℝ) < (n + 3 : ℕ) := by positivity
    have hstep : log (((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ)) ≤
        ((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) - 1 :=
      log_le_sub_one_of_pos (by positivity)
    rw [log_div (by positivity) (by positivity)] at hstep
    have hmul : ((n + 3 : ℕ) : ℝ) * (log (n + 2 : ℕ) - log (n + 3 : ℕ)) ≤ -1 := by
      have := mul_le_mul_of_nonneg_left hstep hpos.le
      have hrhs : ((n + 3 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) / ((n + 3 : ℕ) : ℝ) - 1) = -1 := by
        field_simp; push_cast; ring
      linarith
    push_cast at hmul ih ⊢
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring] at ih
    rw [show (n : ℝ) + 2 + 1 = (n : ℝ) + 3 by ring]
    linarith

private lemma log_fact_upper' (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Icc 1 n, log (k : ℝ) ≤ (n : ℝ) * log n - n + log n + 1 := by
  rcases eq_or_lt_of_le hn with rfl | h2
  · simp
  · rw [show Icc 1 n = insert n (Icc 1 (n - 1)) by ext k; simp [mem_Icc]; omega,
      sum_insert (by simp; omega)]
    have hprev := log_fact_upper (n - 1) (by omega)
    have hsub : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast (show n - 1 + 1 = n by omega)
    have hsub2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have : (n - 1 : ℕ) + 1 = n := by omega
      have hR : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
      linarith
    rw [hsub, hsub2] at hprev
    linarith

private lemma T_bounds {x : ℝ} (hx : 0 ≤ x) :
    x * log x - x - max 0 (log x) - 1 ≤ T x ∧
    T x ≤ x * log x - x + max 0 (log x) + 1 := by
  unfold T
  by_cases hx1 : x < 1
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    rw [hfl]
    simp only [show Icc 1 0 = ∅ from rfl, sum_empty]
    rcases eq_or_lt_of_le hx with rfl | hxpos
    · simp
    · have hlog_neg : log x ≤ 0 := log_nonpos hxpos.le hx1.le
      have hmax : max 0 (log x) = 0 := max_eq_left hlog_neg
      rw [hmax]
      have hinv : log (1 / x) ≤ 1 / x - 1 := log_le_sub_one_of_pos (by positivity)
      rw [one_div, log_inv] at hinv
      have hmul : x * (-log x) ≤ 1 - x := by
        have := mul_le_mul_of_nonneg_left hinv hxpos.le
        have : x * (x⁻¹ - 1) = 1 - x := by field_simp
        linarith
      have hprod : x * log x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hxpos.le hlog_neg
      constructor <;> linarith
  · push Not at hx1
    set n := ⌊x⌋₊
    have hn1 : 1 ≤ n := Nat.le_floor (by norm_num; linarith)
    have hnx : (n : ℝ) ≤ x := Nat.floor_le hx
    have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hnpos : (0 : ℝ) < n := by positivity
    have hxpos : (0 : ℝ) < x := by linarith
    have hlog_nonneg : 0 ≤ log x := log_nonneg hx1
    have hmax : max 0 (log x) = log x := max_eq_right hlog_nonneg
    rw [hmax]
    constructor
    · have hlo := log_fact_lower n hn1
      have hstep : log (x / n) ≤ x / n - 1 := log_le_sub_one_of_pos (by positivity)
      rw [log_div hxpos.ne' hnpos.ne'] at hstep
      have hmul : (n : ℝ) * (log x - log n) ≤ x - n := by
        have := mul_le_mul_of_nonneg_left hstep hnpos.le
        have : (n : ℝ) * (x / n - 1) = x - n := by field_simp
        linarith
      have hdiff : (x - n) * log x ≤ log x := by nlinarith
      linarith
    · have hhi := log_fact_upper' n hn1
      have hstep : log ((n : ℝ) / x) ≤ (n : ℝ) / x - 1 := log_le_sub_one_of_pos (by positivity)
      rw [log_div hnpos.ne' hxpos.ne'] at hstep
      have hmul : x * (log n - log x) ≤ n - x := by
        have := mul_le_mul_of_nonneg_left hstep hxpos.le
        have : x * ((n : ℝ) / x - 1) = n - x := by field_simp
        linarith
      have hlogn_nonneg : 0 ≤ log n := log_nonneg (by exact_mod_cast hn1)
      have hlogn_le : log n ≤ log x := log_le_log hnpos hnx
      have hprod : 0 ≤ (x - n) * log n := mul_nonneg (by linarith) hlogn_nonneg
      linarith

private lemma floor_div_nat {x : ℝ} (hx : 0 ≤ x) {c : ℕ} (hc : 1 ≤ c) :
    ⌊x / (c : ℝ)⌋₊ = ⌊x⌋₊ / c := by
  have hc_pos : (0 : ℝ) < c := by positivity
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hc_pos]
    have h1 : (⌊x⌋₊ / c) * c ≤ ⌊x⌋₊ := Nat.div_mul_le_self ⌊x⌋₊ c
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hx)
  · rw [div_lt_iff₀ hc_pos]
    have h1 : ⌊x⌋₊ + 1 ≤ (⌊x⌋₊ / c + 1) * c := by
      have := Nat.lt_mul_div_succ ⌊x⌋₊ hc
      rw [mul_comm] at this; omega
    have h2 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have h3 : ((⌊x⌋₊ : ℝ) + 1) ≤ ((⌊x⌋₊ / c : ℕ) + 1 : ℝ) * c := by exact_mod_cast h1
    linarith

private lemma T_eq_sum_psi (x : ℝ) (hx : 0 ≤ x) :
    T x = ∑ d ∈ Icc 1 ⌊x⌋₊, ψ (x / d) := by
  set N := ⌊x⌋₊
  have hT : T x = ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, Λ d := by
    unfold T
    refine sum_congr rfl fun k hk => ?_
    rw [ArithmeticFunction.vonMangoldt_sum]
  rw [hT]
  have h1 : ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, Λ d =
      ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), Λ d := by
    have hL : ∑ k ∈ Icc 1 N, ∑ d ∈ k.divisors, Λ d =
        ∑ p ∈ (Icc 1 N).sigma (fun k => k.divisors), Λ p.2 :=
      Finset.sum_sigma' (Icc 1 N) (fun k => k.divisors) (fun _ d => Λ d)
    have hR : ∑ m ∈ Icc 1 N, ∑ d ∈ Icc 1 (N / m), Λ d =
        ∑ p ∈ (Icc 1 N).sigma (fun m => Icc 1 (N / m)), Λ p.2 :=
      Finset.sum_sigma' (Icc 1 N) (fun m => Icc 1 (N / m)) (fun _ d => Λ d)
    rw [hL, hR]
    refine Finset.sum_nbij (fun p => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hk1, hkN⟩, ⟨hdvd, hk0⟩⟩ := hp
      have hd1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hm1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd1
      have hmul : p.2 * (p.1 / p.2) = p.1 := Nat.mul_div_cancel' hdvd
      refine ⟨⟨hm1, le_trans (Nat.div_le_self _ _) hkN⟩, ⟨hd1, ?_⟩⟩
      exact (Nat.le_div_iff_mul_le hm1).mpr (by nlinarith)
    · intro p hp q hq heq
      simp only [mem_coe, mem_sigma, mem_Icc, Nat.mem_divisors] at hp hq
      have h2 : p.2 = q.2 := congrArg Sigma.snd heq
      have h1' : p.1 / p.2 = q.1 / q.2 := congrArg Sigma.fst heq
      have hp1 : p.1 = p.2 * (p.1 / p.2) := (Nat.mul_div_cancel' hp.2.1).symm
      have hq1 : q.1 = q.2 * (q.1 / q.2) := (Nat.mul_div_cancel' hq.2.1).symm
      exact Sigma.ext (by rw [hp1, hq1, h1', h2]) (heq_of_eq h2)
    · intro q hq
      simp only [mem_coe, mem_sigma, mem_Icc] at hq
      obtain ⟨⟨hm1, hmN⟩, ⟨hd1, hdle⟩⟩ := hq
      have hmulN : q.2 * q.1 ≤ N := (Nat.le_div_iff_mul_le hm1).mp hdle
      refine ⟨⟨q.2 * q.1, q.2⟩, ?_, ?_⟩
      · simp only [mem_coe, mem_sigma, mem_Icc, Nat.mem_divisors]
        exact ⟨⟨by nlinarith, hmulN⟩, dvd_mul_right _ _, by nlinarith⟩
      · simp [Nat.mul_div_cancel_left q.1 hd1]
    · intro p _; rfl
  rw [h1]
  refine sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hfl : ⌊x / (d : ℝ)⌋₊ = N / d := floor_div_nat hx hd1
  rw [psi_eq_sum_Icc, hfl, show Icc 0 (N / d) = insert 0 (Icc 1 (N / d)) by
    ext k; simp [mem_Icc]; omega, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]

private noncomputable def A30 (x : ℝ) : ℝ :=
  T x - T (x / 2) - T (x / 3) - T (x / 5) + T (x / 30)

private def S30 (m : ℕ) : ℤ :=
  (m : ℤ) - (m / 2 : ℕ) - (m / 3 : ℕ) - (m / 5 : ℕ) + (m / 30 : ℕ)

private lemma S30_bounds (m : ℕ) : 0 ≤ S30 m ∧ S30 m ≤ 1 := by
  unfold S30; omega

private lemma S30_eq_one_of_le_five {m : ℕ} (h1 : 1 ≤ m) (h5 : m ≤ 5) : S30 m = 1 := by
  unfold S30; omega

private lemma sum_psi_scaled (x : ℝ) (hx : 0 ≤ x) (c : ℕ) (hc : 1 ≤ c) :
    T (x / c) = ∑ m ∈ Icc 1 ⌊x⌋₊, (((m / c - (m - 1) / c : ℕ) : ℤ) : ℝ) * ψ (x / m) := by
  set N := ⌊x⌋₊
  have hfl : ⌊x / (c : ℝ)⌋₊ = N / c := floor_div_nat hx hc
  rw [T_eq_sum_psi (x / c) (by positivity), hfl]
  have hstep : ∀ m ∈ Icc 1 N,
      (((m / c - (m - 1) / c : ℕ) : ℤ) : ℝ) * ψ (x / m) =
        if c ∣ m then ψ (x / m) else 0 := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    by_cases hd : c ∣ m
    · obtain ⟨k, rfl⟩ := hd
      have hk1 : 1 ≤ k := by nlinarith
      have hdiv1 : c * k / c = k := Nat.mul_div_cancel_left k hc
      have hdiv2 : (c * k - 1) / c = k - 1 := by
        have hck : c * (k - 1) + c = c * k := by rw [← mul_add_one, Nat.sub_add_cancel hk1]
        have heq : c * k - 1 = c * (k - 1) + (c - 1) := by omega
        rw [heq, Nat.mul_add_div hc, Nat.div_eq_of_lt (by omega), add_zero]
      rw [if_pos (dvd_mul_right c k), hdiv1, hdiv2, show k - (k - 1) = 1 by omega]
      simp
    · rw [if_neg hd]
      have heq : m / c = (m - 1) / c := by
        have hr : m % c ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
        have hq := Nat.div_add_mod m c
        have hlt := Nat.mod_lt m hc
        have hsub : m - 1 = c * (m / c) + (m % c - 1) := by omega
        have h2 : (m - 1) / c = m / c := by
          calc (m - 1) / c = (c * (m / c) + (m % c - 1)) / c := congrArg (· / c) hsub
            _ = m / c + (m % c - 1) / c := Nat.mul_add_div hc (m / c) (m % c - 1)
            _ = m / c := by rw [Nat.div_eq_of_lt (show m % c - 1 < c by omega), add_zero]
        exact h2.symm
      rw [heq, Nat.sub_self]; simp
  rw [sum_congr rfl hstep, ← sum_filter]
  refine Finset.sum_nbij (fun k => c * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [mem_Icc, mem_filter] at hk ⊢
    exact ⟨⟨by nlinarith, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).mp hk.2⟩, dvd_mul_right c k⟩
  · intro k1 _ k2 _ h; exact Nat.eq_of_mul_eq_mul_left hc h
  · intro m hm
    simp only [mem_coe, mem_filter, mem_Icc] at hm
    obtain ⟨⟨hm1, hmN⟩, k, rfl⟩ := hm
    refine ⟨k, ?_, rfl⟩
    simp only [mem_coe, mem_Icc]
    exact ⟨by nlinarith, (Nat.le_div_iff_mul_le hc).mpr (by rw [mul_comm]; exact hmN)⟩
  · intro k _
    rw [div_div, Nat.cast_mul]

private lemma A30_abel (x : ℝ) (hx : 0 ≤ x) :
    A30 x = ∑ m ∈ Icc 1 ⌊x⌋₊, (S30 m : ℝ) * (ψ (x / m) - ψ (x / (m + 1 : ℕ))) := by
  set N := ⌊x⌋₊
  have hdiv_sub : ∀ (m c : ℕ), 1 ≤ c →
      ((m / c - (m - 1) / c : ℕ) : ℤ) = (m / c : ℕ) - ((m - 1) / c : ℕ) := by
    intro m c _
    have hle : (m - 1) / c ≤ m / c := Nat.div_le_div_right (Nat.sub_le m 1)
    omega
  have hA : A30 x = ∑ m ∈ Icc 1 N, ((S30 m - S30 (m - 1) : ℤ) : ℝ) * ψ (x / m) := by
    unfold A30
    have hT2 : T (x / 2) = ∑ m ∈ Icc 1 N, (((m / 2 - (m - 1) / 2 : ℕ) : ℤ) : ℝ) * ψ (x / m) := by
      simpa using sum_psi_scaled x hx 2 (by omega)
    have hT3 : T (x / 3) = ∑ m ∈ Icc 1 N, (((m / 3 - (m - 1) / 3 : ℕ) : ℤ) : ℝ) * ψ (x / m) := by
      simpa using sum_psi_scaled x hx 3 (by omega)
    have hT5 : T (x / 5) = ∑ m ∈ Icc 1 N, (((m / 5 - (m - 1) / 5 : ℕ) : ℤ) : ℝ) * ψ (x / m) := by
      simpa using sum_psi_scaled x hx 5 (by omega)
    have hT30 : T (x / 30) = ∑ m ∈ Icc 1 N, (((m / 30 - (m - 1) / 30 : ℕ) : ℤ) : ℝ) * ψ (x / m) := by
      simpa using sum_psi_scaled x hx 30 (by omega)
    rw [T_eq_sum_psi x hx, hT2, hT3, hT5, hT30]
    rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have h2 := hdiv_sub m 2 (by omega)
    have h3 := hdiv_sub m 3 (by omega)
    have h5 := hdiv_sub m 5 (by omega)
    have h30 := hdiv_sub m 30 (by omega)
    have hS : (S30 m - S30 (m - 1) : ℤ) = 1 - ((m / 2 - (m - 1) / 2 : ℕ) : ℤ) -
        ((m / 3 - (m - 1) / 3 : ℕ) : ℤ) - ((m / 5 - (m - 1) / 5 : ℕ) : ℤ) +
        ((m / 30 - (m - 1) / 30 : ℕ) : ℤ) := by
      unfold S30; omega
    rw [hS]
    push_cast
    ring
  rw [hA]
  have hzero : ψ (x / ((N + 1 : ℕ) : ℝ)) = 0 := by
    apply psi_eq_zero_of_lt_two
    have hlt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
    rw [div_lt_iff₀ hpos]; push_cast; linarith
  clear hA hdiv_sub
  have habel : ∀ n : ℕ, (∀ m, m = n → ψ (x / ((m + 1 : ℕ) : ℝ)) = 0) →
      ∑ m ∈ Icc 1 n, ((S30 m - S30 (m - 1) : ℤ) : ℝ) * ψ (x / m) =
        ∑ m ∈ Icc 1 n, (S30 m : ℝ) * (ψ (x / m) - ψ (x / (m + 1 : ℕ))) := by
    intro n hzn
    have hpart : ∀ k : ℕ,
        ∑ m ∈ Icc 1 k, ((S30 m - S30 (m - 1) : ℤ) : ℝ) * ψ (x / m) =
          (∑ m ∈ Icc 1 k, (S30 m : ℝ) * (ψ (x / m) - ψ (x / (m + 1 : ℕ)))) +
            (S30 k : ℝ) * ψ (x / (k + 1 : ℕ)) := by
      intro k
      induction k with
      | zero => simp [S30]
      | succ j ih =>
        rw [show Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) by ext t; simp [mem_Icc]; omega,
          sum_insert (by simp), sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        push_cast
        ring
    rw [hpart n, hzn n rfl, mul_zero, add_zero]
  exact habel N (fun _ heq => heq ▸ hzero)

private lemma A30_le_psi (x : ℝ) (hx : 0 ≤ x) : A30 x ≤ ψ x := by
  rw [A30_abel x hx]
  set N := ⌊x⌋₊
  have hle : ∑ m ∈ Icc 1 N, (S30 m : ℝ) * (ψ (x / m) - ψ (x / (m + 1 : ℕ))) ≤
      ∑ m ∈ Icc 1 N, (ψ (x / m) - ψ (x / (m + 1 : ℕ))) := by
    refine sum_le_sum fun m hm => ?_
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hdiff : 0 ≤ ψ (x / m) - ψ (x / (m + 1 : ℕ)) := by
      have : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left hx (by positivity) (by exact_mod_cast Nat.le_succ m)
      linarith [psi_mono this]
    have hS : (S30 m : ℝ) ≤ 1 := by exact_mod_cast (S30_bounds m).2
    nlinarith
  have htel : ∀ k : ℕ, ∑ m ∈ Icc 1 k, (ψ (x / m) - ψ (x / (m + 1 : ℕ))) =
      if k = 0 then 0 else ψ x - ψ (x / (k + 1 : ℕ)) := by
    intro k
    induction k with
    | zero => simp
    | succ j ih =>
      rw [show Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) by ext t; simp [mem_Icc]; omega,
        sum_insert (by simp), ih]
      cases j with
      | zero => simp
      | succ r => simp
  have hsum_le : ∑ m ∈ Icc 1 N, (ψ (x / m) - ψ (x / (m + 1 : ℕ))) ≤ ψ x := by
    rw [htel N]
    split_ifs
    · exact psi_nonneg x
    · linarith [psi_nonneg (x / (N + 1 : ℕ))]
  linarith

private lemma psi_sub_psi_div_six_le_A30 (x : ℝ) (hx : 6 ≤ x) :
    ψ x - ψ (x / 6) ≤ A30 x := by
  rw [A30_abel x (by linarith)]
  set N := ⌊x⌋₊
  have hN5 : 5 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hsub : Icc 1 5 ⊆ Icc 1 N := fun m hm => mem_Icc.mpr ⟨(mem_Icc.mp hm).1, le_trans (mem_Icc.mp hm).2 hN5⟩
  have hnonneg : ∀ m ∈ Icc 1 N, 0 ≤ (S30 m : ℝ) * (ψ (x / m) - ψ (x / (m + 1 : ℕ))) := by
    intro m hm
    have hm1 : 1 ≤ m := (mem_Icc.mp hm).1
    have hS : (0 : ℝ) ≤ (S30 m : ℝ) := by exact_mod_cast (S30_bounds m).1
    have hdiff : 0 ≤ ψ (x / m) - ψ (x / (m + 1 : ℕ)) := by
      have : x / ((m + 1 : ℕ) : ℝ) ≤ x / (m : ℝ) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) (by exact_mod_cast Nat.le_succ m)
      linarith [psi_mono this]
    exact mul_nonneg hS hdiff
  have hge := sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnonneg m hm)
  have h5 : ∑ m ∈ Icc (1 : ℕ) 5, (S30 m : ℝ) * (ψ (x / m) - ψ (x / (m + 1 : ℕ))) =
      ψ x - ψ (x / 6) := by
    have hEq : ∑ m ∈ Icc (1 : ℕ) 5, (S30 m : ℝ) * (ψ (x / m) - ψ (x / (m + 1 : ℕ))) =
        ∑ m ∈ Icc (1 : ℕ) 5, (ψ (x / m) - ψ (x / (m + 1 : ℕ))) := by
      refine sum_congr rfl fun m hm => ?_
      have := S30_eq_one_of_le_five (mem_Icc.mp hm).1 (mem_Icc.mp hm).2
      rw [this]; simp
    rw [hEq, show Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} by decide]
    simp only [sum_insert, mem_insert, mem_singleton, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      or_self, not_false_eq_true, sum_singleton]
    norm_num
  linarith

private noncomputable def α30 : ℝ :=
  (1 / 2 : ℝ) * log 2 + (1 / 3) * log 3 + (1 / 5) * log 5 - (1 / 30) * log 30

private lemma α30_bounds : (0.9212 : ℝ) < α30 ∧ α30 < 0.9213 := by
  unfold α30
  have h30 : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  rw [h30]
  have := log_two_gt_d9; have := log_two_lt_d9
  have := log_three_gt_d9; have := log_three_lt_d9
  have := log_five_gt_d9; have := log_five_lt_d9
  constructor <;> linarith

private lemma g_comb_eq (x : ℝ) (hx : 0 < x) :
    (x * log x - x) - ((x / 2) * log (x / 2) - x / 2) -
      ((x / 3) * log (x / 3) - x / 3) - ((x / 5) * log (x / 5) - x / 5) +
      ((x / 30) * log (x / 30) - x / 30) = α30 * x := by
  rw [log_div hx.ne' (by norm_num), log_div hx.ne' (by norm_num),
    log_div hx.ne' (by norm_num), log_div hx.ne' (by norm_num)]
  unfold α30; ring

private lemma A30_lower {x : ℝ} (hx : 30 ≤ x) : α30 * x - 5 * log x ≤ A30 x := by
  have hx0 : 0 < x := by linarith
  have h1 := (T_bounds (by linarith : (0 : ℝ) ≤ x)).1
  have h2 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 2)).2
  have h3 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 3)).2
  have h5 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 5)).2
  have h30 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 30)).1
  have hm1 : max 0 (log x) = log x := max_eq_right (log_nonneg (by linarith))
  have hm2 : max 0 (log (x / 2)) = log x - log 2 := by
    rw [max_eq_right (log_nonneg (by linarith)), log_div hx0.ne' (by norm_num)]
  have hm3 : max 0 (log (x / 3)) = log x - log 3 := by
    rw [max_eq_right (log_nonneg (by linarith)), log_div hx0.ne' (by norm_num)]
  have hm5 : max 0 (log (x / 5)) = log x - log 5 := by
    rw [max_eq_right (log_nonneg (by linarith)), log_div hx0.ne' (by norm_num)]
  have hm30 : max 0 (log (x / 30)) = log x - log 30 := by
    rw [max_eq_right (log_nonneg (by linarith)), log_div hx0.ne' (by norm_num)]
  rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3; rw [hm5] at h5; rw [hm30] at h30
  have h30eq : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  have hlg : 5 ≤ 2 * (log 2 + log 3 + log 5) := by
    have := log_two_gt_d9; have := log_three_gt_d9; have := log_five_gt_d9; linarith
  have hc := g_comb_eq x hx0
  unfold A30; linarith

private lemma A30_upper {x : ℝ} (hx : 6 ≤ x) : A30 x ≤ α30 * x + 5 * log x + 2 := by
  have hx0 : 0 < x := by linarith
  have h1 := (T_bounds (by linarith : (0 : ℝ) ≤ x)).2
  have h2 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 2)).1
  have h3 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 3)).1
  have h5 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 5)).1
  have h30 := (T_bounds (by linarith : (0 : ℝ) ≤ x / 30)).2
  have hm1 : max 0 (log x) = log x := max_eq_right (log_nonneg (by linarith))
  have hm2 : max 0 (log (x / 2)) = log x - log 2 := by
    rw [max_eq_right (log_nonneg (by linarith)), log_div hx0.ne' (by norm_num)]
  have hm3 : max 0 (log (x / 3)) = log x - log 3 := by
    rw [max_eq_right (log_nonneg (by linarith)), log_div hx0.ne' (by norm_num)]
  have hm5 : max 0 (log (x / 5)) = log x - log 5 := by
    rw [max_eq_right (log_nonneg (by linarith)), log_div hx0.ne' (by norm_num)]
  have hm30 : max 0 (log (x / 30)) ≤ log x := by
    apply max_le (log_nonneg (by linarith))
    exact log_le_log (by linarith) (by linarith)
  rw [hm1] at h1; rw [hm2] at h2; rw [hm3] at h3; rw [hm5] at h5
  have hlg : 3 ≤ log 2 + log 3 + log 5 := by
    have := log_two_gt_d9; have := log_three_gt_d9; have := log_five_gt_d9; linarith
  have hc := g_comb_eq x hx0
  unfold A30; linarith

private lemma psi_lower {x : ℝ} (hx : 30 ≤ x) : (0.9212 : ℝ) * x - 5 * log x ≤ ψ x := by
  have h1 := A30_lower hx
  have h2 := A30_le_psi x (by linarith)
  have h3 := α30_bounds.1
  nlinarith

private lemma psi_five_le : ψ 5 ≤ 4.1 := by
  rw [psi_eq_sum_Icc, show ⌊(5 : ℝ)⌋₊ = 5 by norm_num, show Icc 0 5 = {0, 1, 2, 3, 4, 5} by decide]
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton]
  have h0 : Λ 0 = 0 := ArithmeticFunction.map_zero
  have h1 : Λ 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
  have h2 : Λ 2 = log 2 := by simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have h3 : Λ 3 = log 3 := by simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  have h4 : Λ 4 = log 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]; norm_cast
  have h5 : Λ 5 = log 5 := by simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_five
  rw [h0, h1, h2, h3, h4, h5]
  have := log_two_lt_d9; have := log_three_lt_d9; have := log_five_lt_d9; linarith

private lemma psi_three_le : ψ 3 ≤ 1.8 := by
  rw [psi_eq_sum_Icc, show ⌊(3 : ℝ)⌋₊ = 3 by norm_num, show Icc 0 3 = {0, 1, 2, 3} by decide]
  simp only [sum_insert, mem_insert, mem_singleton, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, sum_singleton]
  have h0 : Λ 0 = 0 := ArithmeticFunction.map_zero
  have h1 : Λ 1 = 0 := ArithmeticFunction.vonMangoldt_apply_one
  have h2 : Λ 2 = log 2 := by simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
  have h3 : Λ 3 = log 3 := by simpa using ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_three
  rw [h0, h1, h2, h3]
  have := log_two_lt_d9; have := log_three_lt_d9; linarith

private lemma psi_upper {x : ℝ} (hx : 1 ≤ x) :
    ψ x ≤ (1.106 : ℝ) * x + 3.5 * (log x) ^ 2 := by
  suffices h : ∀ n : ℕ, ∀ y : ℝ, 1 ≤ y → ⌊y⌋₊ = n →
      ψ y ≤ (1.106 : ℝ) * y + 3.5 * (log y) ^ 2 from h ⌊x⌋₊ x hx rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro y hy hfl
    by_cases hy6 : y < 6
    · have hsq : 0 ≤ 3.5 * (log y) ^ 2 := by positivity
      by_cases hy2 : y < 2
      · rw [psi_eq_zero_of_lt_two hy2]; positivity
      by_cases hy4 : y < 4
      · have hle : ψ y ≤ ψ 3 := by
          rw [psi_eq_psi_coe_floor y]
          have : ⌊y⌋₊ ≤ 3 := Nat.lt_succ_iff.mp (Nat.floor_lt (by linarith) |>.mpr hy4)
          exact psi_mono (by exact_mod_cast this)
        linarith [psi_three_le]
      · have hle : ψ y ≤ ψ 5 := by
          rw [psi_eq_psi_coe_floor y]
          have : ⌊y⌋₊ ≤ 5 := Nat.lt_succ_iff.mp (Nat.floor_lt (by linarith) |>.mpr hy6)
          exact psi_mono (by exact_mod_cast this)
        linarith [psi_five_le]
    · push Not at hy6
      have hdiv_ge : 1 ≤ y / 6 := by linarith
      have hdiv_fl : ⌊y / 6⌋₊ < n := by
        rw [← hfl]
        have h1 : ⌊y / (6 : ℕ)⌋₊ = ⌊y⌋₊ / 6 := floor_div_nat (by linarith) (by omega)
        norm_cast at h1
        rw [h1]
        have hn6 : 6 ≤ ⌊y⌋₊ := Nat.le_floor hy6
        omega
      have hih := ih ⌊y / 6⌋₊ hdiv_fl (y / 6) hdiv_ge rfl
      have hsub := psi_sub_psi_div_six_le_A30 y hy6
      have hA := A30_upper hy6
      have hα := α30_bounds.2
      have hlog6 : log 6 = log 2 + log 3 := by
        rw [show (6 : ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) (by norm_num)]
      have hl6_lo : (1.791 : ℝ) < log 6 := by
        rw [hlog6]; have := log_two_gt_d9; have := log_three_gt_d9; linarith
      have hl6_hi : log 6 < (1.792 : ℝ) := by
        rw [hlog6]; have := log_two_lt_d9; have := log_three_lt_d9; linarith
      have hlogy : log 6 ≤ log y := log_le_log (by norm_num) hy6
      have hlogdiv : log (y / 6) = log y - log 6 := log_div (by linarith) (by norm_num)
      rw [hlogdiv] at hih
      nlinarith

/-! ### Part 2: Explicit upper and lower bounds on π(N) -/

private lemma int_inv_log_sq_150 {x : ℝ} (hx : 150 ≤ x) :
    ∫ t in (150 : ℝ)..x, 1 / (log t) ^ 2 ≤ x / (log x) ^ 2 + 5 * x / (log x) ^ 3 := by
  let F : ℝ → ℝ := fun t => t / (log t) ^ 2 + 5 * t / (log t) ^ 3
  have hlog150 : (5 : ℝ) < log 150 := by
    rw [show (150 : ℝ) = 2 * 3 * 5 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    have := log_two_gt_d9; have := log_three_gt_d9; have := log_five_gt_d9; linarith
  have hderiv : ∀ t ∈ Set.uIcc (150 : ℝ) x,
      HasDerivAt F (1 / (log t) ^ 2 + 3 * (log t - 5) / (log t) ^ 4) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlt : 5 < log t := lt_of_lt_of_le hlog150 (log_le_log (by norm_num) ht.1)
    have hl0 : log t ≠ 0 := by linarith
    have hlog : HasDerivAt log t⁻¹ t := hasDerivAt_log ht0
    have h2 : HasDerivAt (fun s => (log s) ^ 2) (2 * (log t) ^ 1 * t⁻¹) t := hlog.pow 2
    have h3 : HasDerivAt (fun s => (log s) ^ 3) (3 * (log t) ^ 2 * t⁻¹) t := hlog.pow 3
    have hF1 : HasDerivAt (fun s => s / (log s) ^ 2)
        ((1 * (log t) ^ 2 - t * (2 * (log t) ^ 1 * t⁻¹)) / ((log t) ^ 2) ^ 2) t :=
      (hasDerivAt_id t).div h2 (pow_ne_zero 2 hl0)
    have hF2 : HasDerivAt (fun s => 5 * s / (log s) ^ 3)
        ((5 * 1 * (log t) ^ 3 - 5 * t * (3 * (log t) ^ 2 * t⁻¹)) / ((log t) ^ 3) ^ 2) t :=
      ((hasDerivAt_id t).const_mul 5).div h3 (pow_ne_zero 3 hl0)
    exact (hF1.add hF2).congr_deriv (by field_simp; ring)
  have hcont : ContinuousOn (fun t => 1 / (log t) ^ 2 + 3 * (log t - 5) / (log t) ^ 4)
      (Set.uIcc (150 : ℝ) x) := by
    rw [Set.uIcc_of_le hx]
    refine ContinuousOn.add ?_ ?_
    · refine continuousOn_const.div ((continuousOn_log.mono ?_).pow 2) ?_
      · intro t ht; exact ne_of_gt (by linarith [ht.1])
      · intro t ht; exact pow_ne_zero 2 (ne_of_gt (lt_trans (by norm_num)
          (lt_of_lt_of_le hlog150 (log_le_log (by norm_num) ht.1))))
    · refine (continuousOn_const.mul ((continuousOn_log.mono ?_).sub continuousOn_const)).div
        ((continuousOn_log.mono ?_).pow 4) ?_
      · intro t ht; exact ne_of_gt (by linarith [ht.1])
      · intro t ht; exact ne_of_gt (by linarith [ht.1])
      · intro t ht; exact pow_ne_zero 4 (ne_of_gt (lt_trans (by norm_num)
          (lt_of_lt_of_le hlog150 (log_le_log (by norm_num) ht.1))))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hmono : ∫ t in (150 : ℝ)..x, 1 / (log t) ^ 2 ≤
      ∫ t in (150 : ℝ)..x, (1 / (log t) ^ 2 + 3 * (log t - 5) / (log t) ^ 4) := by
    refine intervalIntegral.integral_mono_on hx
      (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith))
      hcont.intervalIntegrable fun t ht => ?_
    have hlt : 5 < log t := lt_of_lt_of_le hlog150 (log_le_log (by norm_num) ht.1)
    have hnn : 0 ≤ 3 * (log t - 5) / (log t) ^ 4 := div_nonneg (by linarith) (by positivity)
    linarith
  have hF150 : 0 ≤ F 150 := by
    dsimp [F]; positivity
  linarith

private lemma theta_intervalIntegrable {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => θ t / (t * (log t) ^ 2)) MeasureTheory.volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set (Set.Icc_subset_Icc_left ha))

private lemma pi_upper_150 {N : ℕ} (hN : 150 ≤ N) (hpi60 : Nat.primeCounting 60 = 17) :
    (Nat.primeCounting N : ℝ) ≤
      8 + 1.106 * ((N : ℝ) / log N + N / (log N) ^ 2 + 5 * N / (log N) ^ 3) + 7 * log N := by
  have hN150 : (150 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog60 : (4 : ℝ) < log 60 := by
    rw [show (60 : ℝ) = 2 * 2 * 3 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    have := log_two_gt_d9; have := log_three_gt_d9; have := log_five_gt_d9; linarith
  have hlog150 : (5 : ℝ) < log 150 := by
    rw [show (150 : ℝ) = 2 * 3 * 5 * 5 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    have := log_two_gt_d9; have := log_three_gt_d9; have := log_five_gt_d9; linarith
  have hlogN : (5 : ℝ) < log N := lt_of_lt_of_le hlog150 (log_le_log (by norm_num) hN150)
  have hpcN := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (N : ℝ)) (by linarith)
  have hpc60 := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (60 : ℝ)) (by norm_num)
  rw [Nat.floor_natCast] at hpcN
  rw [show ⌊(60 : ℝ)⌋₊ = 60 by norm_num, hpi60] at hpc60
  have hint_2_60 := theta_intervalIntegrable (a := 2) (b := 60) le_rfl (by norm_num)
  have hint_60_150 := theta_intervalIntegrable (a := 60) (b := 150) (by norm_num) (by norm_num)
  have hint_150_N := theta_intervalIntegrable (a := 150) (b := N) (by norm_num) hN150
  have hint_60_N := theta_intervalIntegrable (a := 60) (b := N) (by norm_num) (by linarith)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_2_60 hint_60_N
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hint_60_150 hint_150_N
  have hI1 : ∫ t in (60 : ℝ)..150, θ t / (t * (log t) ^ 2) ≤ 8 := by
    have hbound : ∫ t in (60 : ℝ)..150, θ t / (t * (log t) ^ 2) ≤
        ∫ _ in (60 : ℝ)..150, (log 4 / 16 : ℝ) := by
      refine intervalIntegral.integral_mono_on (by norm_num) hint_60_150
        intervalIntegrable_const fun t ht => ?_
      have htpos : (0 : ℝ) < t := by linarith [ht.1]
      have hth : θ t ≤ log 4 * t := Chebyshev.theta_le_log4_mul_x htpos.le
      have hlt : 4 < log t := lt_of_lt_of_le hlog60 (log_le_log (by norm_num) ht.1)
      have hsq : (16 : ℝ) ≤ (log t) ^ 2 := by nlinarith
      calc θ t / (t * (log t) ^ 2) ≤ (log 4 * t) / (t * (log t) ^ 2) :=
            div_le_div_of_nonneg_right hth (by positivity)
        _ = log 4 / (log t) ^ 2 := by field_simp
        _ ≤ log 4 / 16 := div_le_div_of_nonneg_left (log_nonneg (by norm_num)) (by norm_num) hsq
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    have hl4 : log 4 < 1.387 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
      linarith [log_two_lt_d9]
    exact le_trans hbound (by linarith only [hl4])
  have hI2 : ∫ t in (150 : ℝ)..N, θ t / (t * (log t) ^ 2) ≤
      1.106 * ((N : ℝ) / (log N) ^ 2 + 5 * N / (log N) ^ 3) + 3.5 * (log N - log 150) := by
    have hinv_int : IntervalIntegrable (fun t : ℝ => 3.5 * t⁻¹) MeasureTheory.volume 150 N :=
      (intervalIntegral.intervalIntegrable_inv (fun t ht => by
        rw [Set.uIcc_of_le hN150] at ht; simp only [id_eq]; linarith [ht.1]) continuousOn_id).const_mul 3.5
    have hlog_int : IntervalIntegrable (fun t : ℝ => 1.106 * (1 / (log t) ^ 2))
        MeasureTheory.volume 150 N :=
      (Chebyshev.intervalIntegrable_one_div_log_sq (by norm_num) (by linarith)).const_mul 1.106
    have hbound : ∫ t in (150 : ℝ)..N, θ t / (t * (log t) ^ 2) ≤
        ∫ t in (150 : ℝ)..N, (1.106 * (1 / (log t) ^ 2) + 3.5 * t⁻¹) := by
      refine intervalIntegral.integral_mono_on hN150 hint_150_N (hlog_int.add hinv_int) fun t ht => ?_
      have ht1 : 1 ≤ t := by linarith [ht.1]
      have ht0 : 0 < t := by linarith
      have hlt : 0 < log t := lt_trans (by norm_num) (lt_of_lt_of_le hlog150 (log_le_log (by norm_num) ht.1))
      have hth : θ t ≤ 1.106 * t + 3.5 * (log t) ^ 2 :=
        (Chebyshev.theta_le_psi t).trans (psi_upper ht1)
      calc θ t / (t * (log t) ^ 2) ≤ (1.106 * t + 3.5 * (log t) ^ 2) / (t * (log t) ^ 2) :=
            div_le_div_of_nonneg_right hth (by positivity)
        _ = 1.106 * (1 / (log t) ^ 2) + 3.5 * t⁻¹ := by field_simp
    rw [intervalIntegral.integral_add hlog_int hinv_int, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul,
      integral_inv_of_pos (by norm_num) (by linarith), log_div (by linarith) (by norm_num)] at hbound
    have hF := mul_le_mul_of_nonneg_left (int_inv_log_sq_150 hN150) (by norm_num : (0 : ℝ) ≤ 1.106)
    exact le_trans hbound (add_le_add hF le_rfl)
  have hthN : θ (N : ℝ) / log N ≤ 1.106 * (N : ℝ) / log N + 3.5 * log N := by
    have h1 : θ (N : ℝ) ≤ 1.106 * N + 3.5 * (log N) ^ 2 :=
      (Chebyshev.theta_le_psi N).trans (psi_upper (by linarith))
    calc θ (N : ℝ) / log N ≤ (1.106 * N + 3.5 * (log N) ^ 2) / log N :=
          div_le_div_of_nonneg_right h1 (by linarith)
      _ = 1.106 * N / log N + 3.5 * log N := by field_simp
  have hth60_nn : 0 ≤ θ 60 / log 60 := div_nonneg (Chebyshev.theta_nonneg 60) (by linarith)
  push_cast at hpc60
  rw [← hsplit1, ← hsplit2] at hpcN
  set I1 := ∫ t in (60 : ℝ)..150, θ t / (t * (log t) ^ 2)
  set I2 := ∫ t in (150 : ℝ)..N, θ t / (t * (log t) ^ 2)
  set I0 := ∫ t in (2 : ℝ)..60, θ t / (t * (log t) ^ 2)
  have hdist : 1.106 * ((N : ℝ) / log N + N / (log N) ^ 2 + 5 * N / (log N) ^ 3) =
      1.106 * (N : ℝ) / log N + 1.106 * ((N : ℝ) / (log N) ^ 2 + 5 * N / (log N) ^ 3) := by ring
  linarith only [hpcN, hpc60, hI1, hI2, hthN, hth60_nn, hlog150, hdist]

private lemma log_pow_div_anti (p : ℕ) {a b : ℝ} (ha : exp p ≤ a) (hab : a ≤ b) :
    (log b) ^ p / b ≤ (log a) ^ p / a := by
  have hanti : AntitoneOn (fun t => (log t) ^ p / t) (Set.Ici (exp p)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _)
    · refine ((continuousOn_log.mono ?_).pow p).div continuousOn_id ?_
      · intro t ht; exact ne_of_gt (lt_of_lt_of_le (exp_pos _) ht)
      · intro t ht; exact ne_of_gt (lt_of_lt_of_le (exp_pos _) ht)
    · intro t ht
      have ht0 : 0 < t := lt_of_lt_of_le (exp_pos _) (le_of_lt (by simpa using ht))
      exact (((hasDerivAt_log ht0.ne').pow p).div (hasDerivAt_id t) ht0.ne').differentiableAt.differentiableWithinAt
    · intro t ht
      have hgt : exp p < t := by simpa using ht
      have ht0 : 0 < t := lt_trans (exp_pos _) hgt
      have hderiv : HasDerivAt (fun s => (log s) ^ p / s)
          (((p : ℝ) * (log t) ^ (p - 1) * t⁻¹ * t - (log t) ^ p * 1) / t ^ 2) t :=
        ((hasDerivAt_log ht0.ne').pow p).div (hasDerivAt_id t) ht0.ne'
      rw [hderiv.deriv]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
      have hlt : (p : ℝ) ≤ log t := by rw [← log_exp (p : ℝ)]; exact log_le_log (exp_pos _) hgt.le
      cases p with
      | zero => simp
      | succ q =>
        simp only [Nat.add_sub_cancel]
        push_cast at hlt ⊢
        have h1 : ((q : ℝ) + 1) * (log t) ^ q * t⁻¹ * t = ((q : ℝ) + 1) * (log t) ^ q := by field_simp
        rw [h1, mul_one, pow_succ]
        have hnn : 0 ≤ (log t) ^ q := pow_nonneg (by linarith [show (0 : ℝ) ≤ (q : ℝ) + 1 by positivity]) q
        nlinarith
  exact hanti ha (le_trans ha hab) hab

private lemma theta_lower_30 {t : ℝ} (ht : 30 ≤ t) :
    0.9212 * t - 5 * log t - 3.318 * √t - 2.625 * (log t) ^ 2 ≤ θ t := by
  have ht0 : 0 < t := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have hsq1 : 1 ≤ √t := Real.one_le_sqrt.mpr (by linarith)
  have h13 : t ^ (3 : ℝ)⁻¹ ≤ t ^ (2 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h15 : t ^ (5 : ℝ)⁻¹ ≤ t ^ (2 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have h3psi : ψ t - θ t ≤ 3 * ψ √t := by
    have h1 := psi_mono h13
    have h2 := psi_mono h15
    have hsq : √t = t ^ (2 : ℝ)⁻¹ := by rw [Real.sqrt_eq_rpow, one_div]
    rw [hsq]
    linarith
  have hup := psi_upper hsq1
  rw [Real.log_sqrt ht0.le] at hup
  have hlo := psi_lower ht
  linarith

private lemma theta_ge_065 {t : ℝ} (ht : 1000 ≤ t) : 0.65 * t ≤ θ t := by
  have hth := theta_lower_30 (by linarith)
  have hl1000 : log 1000 < 6.91 := by
    rw [show (1000 : ℝ) = 2 ^ 3 * 5 ^ 3 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow, log_pow]
    have := log_two_lt_d9; have := log_five_lt_d9; push_cast; linarith
  have he1 : exp 1 ≤ (1000 : ℝ) := by
    have := Real.exp_one_lt_d9; linarith
  have he2 : exp 2 ≤ (1000 : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have := Real.exp_one_lt_d9; nlinarith [exp_pos 1]
  have h1 : log t / t ≤ log 1000 / 1000 := by
    simpa using log_pow_div_anti 1 (by simpa using he1) ht
  have h2 : (log t) ^ 2 / t ≤ (log 1000) ^ 2 / 1000 := by
    simpa using log_pow_div_anti 2 (by simpa using he2) ht
  have ht0 : 0 < t := by linarith
  have hlogt : log t ≤ 0.00691 * t := by
    have := (div_le_iff₀ ht0).mp h1; nlinarith
  have hlogt2 : (log t) ^ 2 ≤ 0.0478 * t := by
    have h := (div_le_iff₀ ht0).mp h2
    have hsq : (log 1000) ^ 2 < 47.8 := by nlinarith [log_nonneg (by norm_num : (1 : ℝ) ≤ 1000)]
    nlinarith
  have hsqt : √t ≤ 0.032 * t := by
    have h31 : (31.25 : ℝ) ≤ √t := by
      rw [Real.le_sqrt (by norm_num) ht0.le]; norm_num; linarith
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    nlinarith
  linarith

private lemma pi_lower_1000 {N : ℕ} (hN : 1000 ≤ N) :
    (0.9212 * (N : ℝ) - 5 * log N - 3.318 * √N - 2.625 * (log N) ^ 2) / log N +
      0.65 * ((N : ℝ) - 1000) / (log N) ^ 2 ≤ (Nat.primeCounting N : ℝ) := by
  have hN1000 : (1000 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < log N := log_pos (by linarith)
  have hpc := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (N : ℝ)) (by linarith)
  rw [Nat.floor_natCast] at hpc
  have hint_2_1000 := theta_intervalIntegrable (a := 2) (b := 1000) le_rfl (by norm_num)
  have hint_1000_N := theta_intervalIntegrable (a := 1000) (b := N) (by norm_num) hN1000
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint_2_1000 hint_1000_N
  have hI1_nn : 0 ≤ ∫ t in (2 : ℝ)..1000, θ t / (t * (log t) ^ 2) :=
    intervalIntegral.integral_nonneg (by norm_num) fun t ht =>
      div_nonneg (Chebyshev.theta_nonneg t) (mul_nonneg (by linarith [ht.1]) (sq_nonneg _))
  have hI2 : 0.65 * ((N : ℝ) - 1000) / (log N) ^ 2 ≤
      ∫ t in (1000 : ℝ)..N, θ t / (t * (log t) ^ 2) := by
    have hbound : ∫ _ in (1000 : ℝ)..N, (0.65 / (log N) ^ 2 : ℝ) ≤
        ∫ t in (1000 : ℝ)..N, θ t / (t * (log t) ^ 2) := by
      refine intervalIntegral.integral_mono_on hN1000 intervalIntegrable_const hint_1000_N fun t ht => ?_
      have ht0 : 0 < t := by linarith [ht.1]
      have hlt_pos : 0 < log t := log_pos (by linarith [ht.1])
      have hlt_le : log t ≤ log N := log_le_log ht0 ht.2
      have hsq : (log t) ^ 2 ≤ (log N) ^ 2 := by nlinarith
      calc 0.65 / (log N) ^ 2 ≤ 0.65 / (log t) ^ 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by positivity) hsq
        _ = (0.65 * t) / (t * (log t) ^ 2) := by field_simp
        _ ≤ θ t / (t * (log t) ^ 2) :=
            div_le_div_of_nonneg_right (theta_ge_065 ht.1) (by positivity)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbound
    exact le_trans (le_of_eq (by ring)) hbound
  have hth := div_le_div_of_nonneg_right (theta_lower_30 (by linarith : (30 : ℝ) ≤ N)) hlogN.le
  rw [← hsplit] at hpc
  set I1 := ∫ t in (2 : ℝ)..1000, θ t / (t * (log t) ^ 2)
  set I2 := ∫ t in (1000 : ℝ)..N, θ t / (t * (log t) ^ 2)
  linarith only [hpc, hI1_nn, hI2, hth]

/-! ### Part 3: Unified asymptotic criterion and small/large `n` cases -/

private lemma case_n_eq_1 {m : ℕ} : a 1 ≤ (f 1 m : WithTop ℤ) := by
  apply a_le_f_of_nat_ineq le_rfl le_rfl
  have h1 : Nat.primeCounting 1 = 0 := by decide
  simp [h1]

private lemma case_n_eq_2 {m : ℕ} (hm : 2 < m) : a 2 ≤ (f 2 m : WithTop ℤ) := by
  apply a_le_f_of_nat_ineq le_rfl (by omega : 1 ≤ 2)
  have h2 : Nat.primeCounting 2 = 1 := by decide
  have h1 : Nat.primeCounting 1 = 0 := by decide
  rw [mul_one, h2, h1, mul_zero, add_zero, one_mul]
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hpc : ∀ k, Nat.primeCounting k = ((Finset.range (k + 1)).filter Nat.Prime).card := fun k => by
    unfold Nat.primeCounting Nat.primeCounting'; rw [Nat.count_eq_card_filter_range]
  rw [hpc (2 * m), hpc m]
  have hsub : insert p ((Finset.range (m + 1)).filter Nat.Prime) ⊆
      (Finset.range (2 * m + 1)).filter Nat.Prime := by
    intro q hq
    simp only [mem_insert, mem_filter, mem_range] at hq ⊢
    rcases hq with rfl | ⟨hq1, hq2⟩
    · exact ⟨by omega, hp⟩
    · exact ⟨by omega, hq2⟩
  have hnotmem : p ∉ (Finset.range (m + 1)).filter Nat.Prime := by
    simp only [mem_filter, mem_range, not_and]; intro h; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hnotmem] at this
  omega

private lemma exp_three_le_21 : exp 3 ≤ (21 : ℝ) := by
  rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, Real.exp_add, Real.exp_add]
  have := Real.exp_one_lt_d9; nlinarith [exp_pos 1]

private lemma pi_upper_linear {m M : ℕ} (hM : 150 ≤ M) (hm : M ≤ m)
    (hpi60 : Nat.primeCounting 60 = 17)
    {lM_lo lM_hi d2 : ℝ} (hlM_lo : lM_lo ≤ log M) (hlM_hi : log M ≤ lM_hi)
    (hlM_pos : 0 < lM_lo)
    (hd2 : 1.106 + 5.53 / lM_lo + (9 * lM_hi ^ 2 + 7 * lM_hi ^ 3) / M ≤ d2) :
    (Nat.primeCounting m : ℝ) + 1 ≤ (1.106 + d2 / log m) * (m : ℝ) / log m := by
  have hm150 : 150 ≤ m := le_trans hM hm
  have hup := pi_upper_150 hm150 hpi60
  have hMm : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by positivity
  have hM_pos : (0 : ℝ) < M := by positivity
  have hlogm_ge : lM_lo ≤ log m := le_trans hlM_lo (log_le_log hM_pos hMm)
  have hlogm_pos : 0 < log m := lt_of_lt_of_le hlM_pos hlogm_ge
  have he2 : exp 2 ≤ (M : ℝ) := by
    have := exp_three_le_21
    have h23 : exp 2 ≤ exp 3 := exp_le_exp.mpr (by norm_num)
    have hM21 : (21 : ℝ) ≤ M := by exact_mod_cast (show 21 ≤ M by omega)
    linarith
  have he3 : exp 3 ≤ (M : ℝ) := le_trans exp_three_le_21 (by exact_mod_cast (show 21 ≤ M by omega))
  have hsq : (log m) ^ 2 / m ≤ lM_hi ^ 2 / M := by
    have h1 := log_pow_div_anti 2 (by simpa using he2) hMm
    have hlogM_nn : 0 ≤ log M := log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have h2 : (log M) ^ 2 ≤ lM_hi ^ 2 := by nlinarith
    exact le_trans h1 (div_le_div_of_nonneg_right h2 hM_pos.le)
  have hcu : (log m) ^ 3 / m ≤ lM_hi ^ 3 / M := by
    have h1 := log_pow_div_anti 3 (by simpa using he3) hMm
    have hlogM_nn : 0 ≤ log M := log_nonneg (by exact_mod_cast (show 1 ≤ M by omega))
    have h2 : (log M) ^ 3 ≤ lM_hi ^ 3 := pow_le_pow_left₀ hlogM_nn hlM_hi 3
    exact le_trans h1 (div_le_div_of_nonneg_right h2 hM_pos.le)
  have hdiv5 : 5.53 / log m ≤ 5.53 / lM_lo :=
    div_le_div_of_nonneg_left (by norm_num) hlM_pos hlogm_ge
  have hcomb : 1.106 + 5.53 / log m + (9 * ((log m) ^ 2 / m) + 7 * ((log m) ^ 3 / m)) ≤ d2 := by
    have heq : 9 * (lM_hi ^ 2 / M) + 7 * (lM_hi ^ 3 / M) = (9 * lM_hi ^ 2 + 7 * lM_hi ^ 3) / M := by ring
    linarith only [hd2, hdiv5, hsq, hcu, heq]
  have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ (m : ℝ) / (log m) ^ 2 by positivity)
  have hrhs : (1.106 + 5.53 / log m + (9 * ((log m) ^ 2 / m) + 7 * ((log m) ^ 3 / m))) *
      ((m : ℝ) / (log m) ^ 2) =
      1.106 * (m / (log m) ^ 2 + 5 * m / (log m) ^ 3) + 9 + 7 * log m := by
    field_simp; ring
  have hrhs2 : (1.106 + d2 / log m) * (m : ℝ) / log m =
      1.106 * (m / log m) + d2 * ((m : ℝ) / (log m) ^ 2) := by
    field_simp
  linarith only [hup, hmul, hrhs, hrhs2]

private lemma pi_lower_linear {N Nmin : ℕ} (hNmin : 1000 ≤ Nmin) (hN : Nmin ≤ N)
    {lN_hi sN_lo c1 c2 : ℝ} (hlN_hi : log Nmin ≤ lN_hi) (hsN_lo : sN_lo ≤ √Nmin)
    (hsN_pos : 0 < sN_lo)
    (hc1 : c1 ≤ 0.9212 - (5 * lN_hi + 2.625 * lN_hi ^ 2) / Nmin - 3.318 / sN_lo)
    (hc2 : c2 ≤ 0.65 * (1 - 1000 / (Nmin : ℝ))) :
    (c1 + c2 / log N) * (N : ℝ) / log N ≤ (Nat.primeCounting N : ℝ) := by
  have hlo := pi_lower_1000 (le_trans hNmin hN)
  have hNle : (Nmin : ℝ) ≤ N := by exact_mod_cast hN
  have hNmin_pos : (0 : ℝ) < Nmin := by exact_mod_cast (show 0 < Nmin by omega)
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le hNmin_pos hNle
  have hlogN_pos : 0 < log N := log_pos (by linarith [show (1000 : ℝ) ≤ Nmin by exact_mod_cast hNmin])
  have he1 : exp 1 ≤ (Nmin : ℝ) := by
    have := Real.exp_one_lt_d9
    have : (1000 : ℝ) ≤ Nmin := by exact_mod_cast hNmin
    linarith
  have he2 : exp 2 ≤ (Nmin : ℝ) := by
    have := exp_three_le_21
    have h23 : exp 2 ≤ exp 3 := exp_le_exp.mpr (by norm_num)
    have : (1000 : ℝ) ≤ Nmin := by exact_mod_cast hNmin
    linarith
  have hlogMin_nn : 0 ≤ log Nmin := log_nonneg (by exact_mod_cast (show 1 ≤ Nmin by omega))
  have h1 : log N / N ≤ lN_hi / Nmin :=
    le_trans (by simpa using log_pow_div_anti 1 (by simpa using he1) hNle)
      (div_le_div_of_nonneg_right hlN_hi hNmin_pos.le)
  have h2 : (log N) ^ 2 / N ≤ lN_hi ^ 2 / Nmin :=
    le_trans (by simpa using log_pow_div_anti 2 (by simpa using he2) hNle)
      (div_le_div_of_nonneg_right (by nlinarith) hNmin_pos.le)
  have hsq : 1 / √N ≤ 1 / sN_lo :=
    div_le_div_of_nonneg_left (by norm_num) hsN_pos (le_trans hsN_lo (Real.sqrt_le_sqrt hNle))
  have h1000 : 1 - 1000 / (Nmin : ℝ) ≤ 1 - 1000 / (N : ℝ) := by
    have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1000) hNmin_pos hNle
    linarith
  have hc1' : c1 ≤ 0.9212 - 5 * (log N / N) - 3.318 * (1 / √N) - 2.625 * ((log N) ^ 2 / N) := by
    have heq : (5 * lN_hi + 2.625 * lN_hi ^ 2) / Nmin =
        5 * (lN_hi / Nmin) + 2.625 * (lN_hi ^ 2 / Nmin) := by ring
    have h3 : 3.318 * (1 / √N) ≤ 3.318 / sN_lo := by
      have : 3.318 / sN_lo = 3.318 * (1 / sN_lo) := by ring
      linarith only [hsq, this]
    linarith only [hc1, h1, h2, h3, heq]
  have hc2' : c2 ≤ 0.65 * (1 - 1000 / (N : ℝ)) := by linarith only [hc2, h1000]
  have hmul1 := mul_le_mul_of_nonneg_right hc1' (show 0 ≤ (N : ℝ) / log N by positivity)
  have hmul2 := mul_le_mul_of_nonneg_right hc2' (show 0 ≤ (N : ℝ) / (log N) ^ 2 by positivity)
  have hsqN : √N * √N = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
  have hsq_pos : 0 < √N := Real.sqrt_pos.mpr hN_pos
  have heq1 : (0.9212 - 5 * (log N / N) - 3.318 * (1 / √N) - 2.625 * ((log N) ^ 2 / N)) *
      ((N : ℝ) / log N) =
      (0.9212 * N - 5 * log N - 3.318 * √N - 2.625 * (log N) ^ 2) / log N := by
    have hdiv : (1 / √N) * N = √N := by
      rw [one_div, inv_mul_eq_iff_eq_mul₀ hsq_pos.ne']; linarith
    have : (0.9212 - 5 * (log N / N) - 3.318 * (1 / √N) - 2.625 * ((log N) ^ 2 / N)) * N =
        0.9212 * N - 5 * log N - 3.318 * √N - 2.625 * (log N) ^ 2 := by
      have h1' : (log N / N) * N = log N := div_mul_cancel₀ _ hN_pos.ne'
      have h2' : ((log N) ^ 2 / N) * N = (log N) ^ 2 := div_mul_cancel₀ _ hN_pos.ne'
      calc (0.9212 - 5 * (log N / N) - 3.318 * (1 / √N) - 2.625 * ((log N) ^ 2 / N)) * N
          = 0.9212 * N - 5 * ((log N / N) * N) - 3.318 * ((1 / √N) * N) -
              2.625 * (((log N) ^ 2 / N) * N) := by ring
        _ = 0.9212 * N - 5 * log N - 3.318 * √N - 2.625 * (log N) ^ 2 := by rw [h1', hdiv, h2']
    rw [← mul_div_assoc, this]
  have heq2 : (0.65 * (1 - 1000 / (N : ℝ))) * ((N : ℝ) / (log N) ^ 2) =
      0.65 * ((N : ℝ) - 1000) / (log N) ^ 2 := by field_simp
  have heqL : (c1 + c2 / log N) * (N : ℝ) / log N =
      c1 * ((N : ℝ) / log N) + c2 * ((N : ℝ) / (log N) ^ 2) := by field_simp
  linarith only [hlo, hmul1, hmul2, heq1, heq2, heqL]

private lemma case_n_ge_1200 {n m : ℕ} (hn : 1200 ≤ n) (hnm : n < m)
    (hpi60 : Nat.primeCounting 60 = 17) : a n ≤ (f n m : WithTop ℤ) := by
  apply a_le_f_of_pi_add_one (by omega)
  have hl1200_lo : (7.09 : ℝ) ≤ log (1200 : ℕ) := by
    rw [show ((1200 : ℕ) : ℝ) = 2 ^ 4 * 3 * 5 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow, log_pow]
    have := log_two_gt_d9; have := log_three_gt_d9; have := log_five_gt_d9; push_cast; linarith
  have hl1200_hi : log (1200 : ℕ) ≤ (7.091 : ℝ) := by
    rw [show ((1200 : ℕ) : ℝ) = 2 ^ 4 * 3 * 5 ^ 2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow, log_pow]
    have := log_two_lt_d9; have := log_three_lt_d9; have := log_five_lt_d9; push_cast; linarith
  have hup_gen : ∀ k : ℕ, 1200 ≤ k → (Nat.primeCounting k : ℝ) + 1 ≤ 1.73 * (k : ℝ) / log k := by
    intro k hk
    have h1 := pi_upper_linear (M := 1200) (by omega) hk hpi60 hl1200_lo hl1200_hi
      (by norm_num) (d2 := 4.4) (by norm_num)
    have hlk : (7.09 : ℝ) ≤ log k := le_trans hl1200_lo (log_le_log (by norm_num) (by exact_mod_cast hk))
    have hcoeff : 1.106 + 4.4 / log k ≤ 1.73 := by
      have : 4.4 / log k ≤ 4.4 / 7.09 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlk
      linarith
    have hpos : 0 ≤ (k : ℝ) / log k := by positivity
    have := mul_le_mul_of_nonneg_right hcoeff hpos
    linarith [show (1.106 + 4.4 / log k) * ((k : ℝ) / log k) = (1.106 + 4.4 / log k) * (k : ℝ) / log k by ring,
      show (1.73 : ℝ) * ((k : ℝ) / log k) = 1.73 * (k : ℝ) / log k by ring]
  have hpn := hup_gen n hn
  have hpm := hup_gen m (by omega)
  have hnm_ge : (1200 * 1200 : ℕ) ≤ n * m := Nat.mul_le_mul hn (by omega)
  have hnm_lo : (0.92 : ℝ) * ((n * m : ℕ) : ℝ) / log ((n * m : ℕ) : ℝ) ≤ Nat.primeCounting (n * m) := by
    have hpsi := psi_lower (x := ((n * m : ℕ) : ℝ)) (by exact_mod_cast (show 30 ≤ n * m by nlinarith))
    have hle := Chebyshev.psi_le_primeCounting_mul_log (n * m)
    have hlpos : 0 < log ((n * m : ℕ) : ℝ) := log_pos (by exact_mod_cast (show 1 < n * m by nlinarith))
    have he1 : exp 1 ≤ ((1200 * 1200 : ℕ) : ℝ) := by
      have := Real.exp_one_lt_d9; norm_num; linarith
    have hlogdiv : log ((n * m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) ≤
        log ((1200 * 1200 : ℕ) : ℝ) / ((1200 * 1200 : ℕ) : ℝ) := by
      simpa using log_pow_div_anti 1 (by simpa using he1) (by exact_mod_cast hnm_ge)
    have hlog144 : log ((1200 * 1200 : ℕ) : ℝ) ≤ 14.2 := by
      rw [Nat.cast_mul, log_mul (by norm_num) (by norm_num)]; linarith
    have h5log : 5 * log ((n * m : ℕ) : ℝ) ≤ 0.0012 * ((n * m : ℕ) : ℝ) := by
      have hnm_pos : (0 : ℝ) < ((n * m : ℕ) : ℝ) := by positivity
      have h := (div_le_iff₀ hnm_pos).mp hlogdiv
      have : log ((1200 * 1200 : ℕ) : ℝ) / ((1200 * 1200 : ℕ) : ℝ) ≤ 0.00024 := by
        rw [div_le_iff₀ (by norm_num)]; norm_num at hlog144 ⊢; linarith
      nlinarith
    rw [div_le_iff₀ hlpos]; linarith
  have hln : (7.09 : ℝ) ≤ log n := le_trans hl1200_lo (log_le_log (by norm_num) (by exact_mod_cast hn))
  have hlm : (7.09 : ℝ) ≤ log m := le_trans hl1200_lo (log_le_log (by norm_num) (by exact_mod_cast (show 1200 ≤ m by omega)))
  have hreal : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
      (Nat.primeCounting (n * m) : ℝ) := by
    have h1 : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
        (1.73 * (n : ℝ) / log n) * (1.73 * (m : ℝ) / log m) :=
      mul_le_mul (by linarith) hpm (by positivity) (by positivity)
    have h2 : (1.73 * (n : ℝ) / log n) * (1.73 * (m : ℝ) / log m) ≤
        0.92 * ((n * m : ℕ) : ℝ) / log ((n * m : ℕ) : ℝ) := by
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
      rw [Nat.cast_mul, log_mul hn_ne hm_ne]
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hquad : 1.73 * 1.73 * (log n + log m) ≤ 0.92 * (log n * log m) := by nlinarith only [hln, hlm]
      have hnm_nn : (0 : ℝ) ≤ (n : ℝ) * m := by positivity
      nlinarith only [hquad, hnm_nn]
    linarith only [h1, h2, hnm_lo]
  exact_mod_cast hreal

private lemma case_400_1199 {n m : ℕ} (hn400 : 400 ≤ n) (hnm : n < m)
    (hpi60 : Nat.primeCounting 60 = 17) (hr : (Nat.primeCounting n : ℝ) ≤ 0.198 * n) :
    a n ≤ (f n m : WithTop ℤ) := by
  apply a_le_f_of_pi_add_one (by omega)
  have hl2 := log_two_gt_d9; have hl2' := log_two_lt_d9; have hl5 := log_five_gt_d9; have hl5' := log_five_lt_d9
  have hl400_lo : (5.991 : ℝ) ≤ log (400 : ℕ) := by
    rw [show ((400 : ℕ) : ℝ) = 2 ^ 4 * 5 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow, log_pow]; push_cast; linarith
  have hl400_hi : log (400 : ℕ) ≤ (5.992 : ℝ) := by
    rw [show ((400 : ℕ) : ℝ) = 2 ^ 4 * 5 ^ 2 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow, log_pow]; push_cast; linarith
  have hl160k : log (160000 : ℕ) ≤ (11.984 : ℝ) := by
    rw [show ((160000 : ℕ) : ℝ) = 2 ^ 8 * 5 ^ 4 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow, log_pow]; push_cast; linarith
  have hup := pi_upper_linear (M := 400) (by omega) (by omega : 400 ≤ m) hpi60 hl400_lo hl400_hi
    (by norm_num) (d2 := 6.7) (by norm_num)
  have hlo := pi_lower_linear (Nmin := 160000) (by omega) (by nlinarith : 160000 ≤ n * m)
    hl160k (sN_lo := 400) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
    (c1 := 0.91) (by norm_num) (c2 := 0) (by norm_num)
  have hlm_ge : (5.991 : ℝ) ≤ log m := le_trans hl400_lo (log_le_log (by norm_num) (by exact_mod_cast (show 400 ≤ m by omega)))
  have hln_le : log n ≤ log m := log_le_log (by positivity) (by exact_mod_cast hnm.le)
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hreal : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
      (Nat.primeCounting (n * m) : ℝ) := by
    have h1 : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
        (0.198 * n) * ((1.106 + 6.7 / log m) * m / log m) :=
      mul_le_mul hr hup (by positivity) (by positivity)
    have hcoeff : 0.198 * (1.106 + 6.7 / log m) * 2 ≤ 0.91 := by
      have : 6.7 / log m ≤ 6.7 / 5.991 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hlm_ge
      linarith
    have h2 : (0.198 * n) * ((1.106 + 6.7 / log m) * m / log m) ≤
        0.91 * ((n * m : ℕ) : ℝ) / log ((n * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul, log_mul hn_ne hm_ne]
      have hlnm_le : log n + log m ≤ 2 * log m := by linarith
      have hdiv : 1 / (2 * log m) ≤ 1 / (log n + log m) :=
        div_le_div_of_nonneg_left (by norm_num)
          (by linarith [log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))]) hlnm_le
      have hnm_nn : (0 : ℝ) ≤ (n : ℝ) * m := by positivity
      have hA : (0.198 * n) * ((1.106 + 6.7 / log m) * m / log m) =
          ((n : ℝ) * m) * ((0.198 * (1.106 + 6.7 / log m) * 2) * (1 / (2 * log m))) := by field_simp
      have hB : 0.91 * ((n : ℝ) * m) / (log n + log m) =
          ((n : ℝ) * m) * (0.91 * (1 / (log n + log m))) := by ring
      rw [hA, hB]
      refine mul_le_mul_of_nonneg_left ?_ hnm_nn
      exact mul_le_mul hcoeff hdiv (by positivity) (by norm_num)
    simp only [zero_div, add_zero] at hlo
    linarith only [h1, h2, hlo]
  exact_mod_cast hreal

private lemma asymptotic_bucket {n m M Nmin : ℕ} (hn : 1 ≤ n)
    (hM : 150 ≤ M) (hm : M ≤ m) (hNmin : 1000 ≤ Nmin) (hN : Nmin ≤ n * m)
    (hpi60 : Nat.primeCounting 60 = 17)
    {r lN_hi lM_lo lM_hi lNmin_hi sN_lo c1 c2 d2 : ℝ}
    (hr : (Nat.primeCounting n : ℝ) ≤ r * n) (hr_nn : 0 ≤ r)
    (hlN_hi : log n ≤ lN_hi) (hlM_lo : lM_lo ≤ log M) (hlM_hi : log M ≤ lM_hi)
    (hlM_pos : 0 < lM_lo)
    (hlNmin_hi : log Nmin ≤ lNmin_hi) (hsN_lo : sN_lo ≤ √Nmin) (hsN_pos : 0 < sN_lo)
    (hd2 : 1.106 + 5.53 / lM_lo + (9 * lM_hi ^ 2 + 7 * lM_hi ^ 3) / M ≤ d2)
    (hc1 : c1 ≤ 0.9212 - (5 * lNmin_hi + 2.625 * lNmin_hi ^ 2) / Nmin - 3.318 / sN_lo)
    (hc2 : c2 ≤ 0.65 * (1 - 1000 / (Nmin : ℝ)))
    (hd2_nn : 0 ≤ d2) (hc2_nn : 0 ≤ c2)
    (ha3 : 0 ≤ c1 - r * 1.106)
    (hP2 : 0 ≤ 3 * (c1 - r * 1.106) * lM_lo + (c1 * lN_hi + c2 - r * (2 * 1.106 * lN_hi + d2)))
    (hP1 : 0 ≤ 3 * (c1 - r * 1.106) * lM_lo ^ 2 +
      2 * (c1 * lN_hi + c2 - r * (2 * 1.106 * lN_hi + d2)) * lM_lo -
      r * (1.106 * lN_hi ^ 2 + 2 * d2 * lN_hi))
    (hP0 : 0 ≤ (c1 - r * 1.106) * lM_lo ^ 3 +
      (c1 * lN_hi + c2 - r * (2 * 1.106 * lN_hi + d2)) * lM_lo ^ 2 -
      r * (1.106 * lN_hi ^ 2 + 2 * d2 * lN_hi) * lM_lo - r * d2 * lN_hi ^ 2) :
    a n ≤ (f n m : WithTop ℤ) := by
  apply a_le_f_of_pi_add_one hn
  have hup := pi_upper_linear hM hm hpi60 hlM_lo hlM_hi hlM_pos hd2
  have hlo := pi_lower_linear hNmin hN hlNmin_hi hsN_lo hsN_pos hc1 hc2
  have hln_nn : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have hlm_ge : lM_lo ≤ log m := le_trans hlM_lo (log_le_log (by positivity) (by exact_mod_cast hm))
  have hlm_pos : 0 < log m := lt_of_lt_of_le hlM_pos hlm_ge
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hreal : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
      (Nat.primeCounting (n * m) : ℝ) := by
    have h1 : (Nat.primeCounting n : ℝ) * ((Nat.primeCounting m : ℝ) + 1) ≤
        (r * n) * ((1.106 + d2 / log m) * m / log m) :=
      mul_le_mul hr hup (by positivity) (by positivity)
    have h2 : (r * n) * ((1.106 + d2 / log m) * m / log m) ≤
        (c1 + c2 / log ((n * m : ℕ) : ℝ)) * ((n * m : ℕ) : ℝ) / log ((n * m : ℕ) : ℝ) := by
      rw [Nat.cast_mul, log_mul hn_ne hm_ne]
      have hnm_nn : (0 : ℝ) ≤ (n : ℝ) * m := by positivity
      have hsum_pos : 0 < log n + log m := by linarith
      have hsum_hi_pos : 0 < lN_hi + log m := by linarith
      have hLHS : (r * n) * ((1.106 + d2 / log m) * m / log m) =
          ((n : ℝ) * m) * (r * (1.106 + d2 / log m) / log m) := by ring
      have hRHS : (c1 + c2 / (log n + log m)) * ((n : ℝ) * m) / (log n + log m) =
          ((n : ℝ) * m) * ((c1 + c2 / (log n + log m)) / (log n + log m)) := by ring
      rw [hLHS, hRHS]
      refine mul_le_mul_of_nonneg_left ?_ hnm_nn
      have hmono_n : (c1 + c2 / (lN_hi + log m)) / (lN_hi + log m) ≤
          (c1 + c2 / (log n + log m)) / (log n + log m) := by
        have hinv : c2 / (lN_hi + log m) ≤ c2 / (log n + log m) :=
          div_le_div_of_nonneg_left hc2_nn hsum_pos (by linarith)
        have hnum_nn : 0 ≤ c1 + c2 / (lN_hi + log m) := by
          have : 0 ≤ c1 := by nlinarith only [ha3, hr_nn]
          positivity
        exact le_trans (div_le_div_of_nonneg_left hnum_nn hsum_pos (by linarith))
          (div_le_div_of_nonneg_right (by linarith) hsum_pos.le)
      refine le_trans ?_ hmono_n
      set x := log m
      have hA : r * (1.106 + d2 / x) / x = r * (1.106 * x + d2) / x ^ 2 := by field_simp
      have hB : (c1 + c2 / (lN_hi + x)) / (lN_hi + x) =
          (c1 * (lN_hi + x) + c2) / (lN_hi + x) ^ 2 := by field_simp
      rw [hA, hB, div_le_div_iff₀ (by positivity) (by positivity)]
      set a3 := c1 - r * 1.106
      set a2 := c1 * lN_hi + c2 - r * (2 * 1.106 * lN_hi + d2)
      set a1 := -(r * (1.106 * lN_hi ^ 2 + 2 * d2 * lN_hi))
      set a0 := -(r * d2 * lN_hi ^ 2)
      set dx := x - lM_lo
      have hdx : 0 ≤ dx := by dsimp [dx, x]; linarith
      have htaylor : (c1 * (lN_hi + x) + c2) * x ^ 2 - r * (1.106 * x + d2) * (lN_hi + x) ^ 2 =
          (a3 * lM_lo ^ 3 + a2 * lM_lo ^ 2 + a1 * lM_lo + a0) +
          (3 * a3 * lM_lo ^ 2 + 2 * a2 * lM_lo + a1) * dx +
          (3 * a3 * lM_lo + a2) * dx ^ 2 + a3 * dx ^ 3 := by
        dsimp [a3, a2, a1, a0, dx]; ring
      have ht0 : 0 ≤ a3 * lM_lo ^ 3 + a2 * lM_lo ^ 2 + a1 * lM_lo + a0 := by
        dsimp [a1, a0]; linarith only [hP0]
      have ht1 : 0 ≤ (3 * a3 * lM_lo ^ 2 + 2 * a2 * lM_lo + a1) * dx :=
        mul_nonneg (by dsimp [a1]; linarith only [hP1]) hdx
      have ht2 : 0 ≤ (3 * a3 * lM_lo + a2) * dx ^ 2 :=
        mul_nonneg hP2 (sq_nonneg dx)
      have ht3 : 0 ≤ a3 * dx ^ 3 := mul_nonneg ha3 (pow_nonneg hdx 3)
      linarith only [htaylor, ht0, ht1, ht2, ht3]
    linarith only [h1, h2, hlo]
  exact_mod_cast hreal

/-! ### Part 4: Zero-data kernel sieve, SWAR popcount, dynamic prefix tree, and adaptive checker -/

private def repMask (step count : ℕ) : ℕ :=
  ((1 <<< (step * count)) - 1) / ((1 <<< step) - 1)

private lemma repMask_eq_sum (step count : ℕ) (hs : 0 < step) :
    repMask step count = ∑ j ∈ Finset.range count, 2 ^ (step * j) := by
  unfold repMask
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
  have hpos : 0 < 2 ^ step - 1 := by
    have : 2 ≤ 2 ^ step := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hs)
    omega
  refine Nat.div_eq_of_eq_mul_left hpos ?_
  induction count with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, add_mul, ← ih]
    have h1 : 1 ≤ 2 ^ (step * m) := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ step := Nat.one_le_two_pow
    have hmul : 2 ^ (step * m) * 2 ^ step = 2 ^ (step * (m + 1)) := by
      rw [← pow_add, mul_add, mul_one]
    zify [h1, h2, Nat.one_le_two_pow]
    have hmulZ : ((2 ^ (step * m) : ℕ) : ℤ) * ((2 ^ step : ℕ) : ℤ) =
        ((2 ^ (step * (m + 1)) : ℕ) : ℤ) := by exact_mod_cast hmul
    linarith

private lemma testBit_add_mul_two_pow {a b M k : ℕ} (ha : a < 2 ^ M) :
    (a + b * 2 ^ M).testBit k = if k < M then a.testBit k else b.testBit (k - M) := by
  by_cases hk : k < M
  · rw [if_pos hk, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hsplit : M = k + (M - k) := by omega
    have hd : (a + b * 2 ^ M) / 2 ^ k = a / 2 ^ k + b * 2 ^ (M - k) := by
      conv_lhs => rw [hsplit, pow_add, show b * (2 ^ k * 2 ^ (M - k)) = b * 2 ^ (M - k) * 2 ^ k by ring]
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    rw [hd, Nat.and_comm 1, Nat.and_one_is_mod, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
    have h2 : 2 ∣ b * 2 ^ (M - k) := dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) b
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd h2, add_zero, Nat.mod_mod]
  · rw [if_neg hk, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hsplit : k = M + (k - M) := by omega
    conv_lhs => rw [hsplit, pow_add, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos M), Nat.div_eq_of_lt ha, zero_add]

private lemma testBit_repMask (step count k : ℕ) (hs : 0 < step) :
    (repMask step count).testBit k = decide (k < step * count ∧ step ∣ k) := by
  rw [repMask_eq_sum step count hs]
  induction count generalizing k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ', mul_zero, pow_zero, add_comm]
    have hsum : ∑ j ∈ Finset.range m, 2 ^ (step * (j + 1)) =
        (∑ j ∈ Finset.range m, 2 ^ (step * j)) * 2 ^ step := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_add, mul_add, mul_one]
    rw [hsum, testBit_add_mul_two_pow (by
      have : 2 ≤ 2 ^ step := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hs); omega)]
    by_cases hk : k < step
    · rw [if_pos hk]
      cases k with
      | zero => simp; omega
      | succ r =>
        have hndvd : ¬ step ∣ r + 1 := fun h => by
          have := Nat.le_of_dvd (by omega) h; omega
        have htb1 : (1 : ℕ).testBit (r + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by
            have : 2 ^ 1 ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega)]
          rfl
        simp [hndvd, htb1]
    · rw [if_neg hk, ih (k - step)]
      apply decide_eq_decide.mpr
      have hm1 : step * (m + 1) = step * m + step := by ring
      constructor
      · rintro ⟨hlt, ⟨q, hq⟩⟩
        have hq1 : step * (q + 1) = step * q + step := by ring
        exact ⟨by omega, q + 1, by omega⟩
      · rintro ⟨hlt, ⟨q, hq⟩⟩
        have hq1 : 1 ≤ q := by nlinarith
        have hqsub : step * (q - 1) + step = step * q := by rw [← mul_add_one, Nat.sub_add_cancel hq1]
        exact ⟨by omega, q - 1, by omega⟩

private def swarStep (w m x : ℕ) : ℕ :=
  let mask := ((1 <<< w) - 1) * repMask (2 * w) m
  (x &&& mask) + ((x >>> w) &&& mask)

private def swarPopcount : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, w, x => swarPopcount k (2 * w) (swarStep w (1 <<< k) x)

private def popcount1024 (x : ℕ) : ℕ := swarPopcount 10 1 x

private lemma nat_shiftRight_add (x a b : ℕ) : (x >>> a) >>> b = x >>> (a + b) := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, pow_add]

private lemma and_add_mul_two_pow {a b c d M : ℕ} (ha : a < 2 ^ M) (hc : c < 2 ^ M) :
    (a + b * 2 ^ M) &&& (c + d * 2 ^ M) = (a &&& c) + (b &&& d) * 2 ^ M := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hac : (a &&& c) < 2 ^ M := by rw [Nat.and_comm]; exact Nat.and_lt_two_pow c ha
  rw [Nat.testBit_and, testBit_add_mul_two_pow ha, testBit_add_mul_two_pow hc,
    testBit_add_mul_two_pow hac]
  by_cases hk : k < M <;> simp [hk, Nat.testBit_and]

private lemma and_low_mask {a w : ℕ} : a &&& ((1 <<< w) - 1) = a % 2 ^ w := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]

private lemma swarStep_succ (w m x : ℕ) (hw : 0 < w) :
    swarStep w (m + 1) x =
      ((x % 2 ^ w) + ((x >>> w) % 2 ^ w)) +
      swarStep w m (x >>> (2 * w)) * 2 ^ (2 * w) := by
  set B := 2 ^ (2 * w)
  set H := 2 ^ w
  have hB : B = H * H := by dsimp [B, H]; rw [← pow_add]; congr 1; omega
  have hmask : ((1 <<< w) - 1) * repMask (2 * w) (m + 1) =
      ((1 <<< w) - 1) + (((1 <<< w) - 1) * repMask (2 * w) m) * B := by
    rw [repMask_eq_sum (2 * w) (m + 1) (by omega), repMask_eq_sum (2 * w) m (by omega)]
    have hsum : ∑ j ∈ Finset.range (m + 1), 2 ^ (2 * w * j) =
        1 + (∑ j ∈ Finset.range m, 2 ^ (2 * w * j)) * B := by
      rw [Finset.sum_range_succ', mul_zero, pow_zero, add_comm, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_add, mul_add, mul_one]
    rw [hsum]; ring
  have hm_lt : (1 <<< w) - 1 < B := by
    rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 2 ^ w ≤ B := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    omega
  have hpart : ∀ y : ℕ, y &&& (((1 <<< w) - 1) + (((1 <<< w) - 1) * repMask (2 * w) m) * B) =
      (y % H) + ((y >>> (2 * w)) &&& (((1 <<< w) - 1) * repMask (2 * w) m)) * B := by
    intro y
    have hy : y = y % B + (y >>> (2 * w)) * B := by
      rw [Nat.shiftRight_eq_div_pow, mul_comm, Nat.mod_add_div]
    conv_lhs => rw [hy]
    rw [and_add_mul_two_pow (Nat.mod_lt y (Nat.two_pow_pos (2 * w))) hm_lt, and_low_mask,
      Nat.mod_mod_of_dvd y (show H ∣ B by rw [hB]; exact dvd_mul_right H H)]
  unfold swarStep; dsimp only
  rw [hmask, hpart x, hpart (x >>> w), nat_shiftRight_add, add_comm w (2 * w), ← nat_shiftRight_add]
  ring

private def swarBlockSum (w n x : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (x >>> (i * w)) % 2 ^ w

private def swarLaneBound (w n x : ℕ) : Prop :=
  x < 2 ^ (n * w) ∧ ∀ i < n, (x >>> (i * w)) % 2 ^ w ≤ w

private lemma two_mul_lt_two_pow_two_mul (w : ℕ) (hw : 1 ≤ w) : 2 * w < 2 ^ (2 * w) := by
  induction w with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · norm_num
    · have := ih (by omega)
      have : 2 ^ (2 * (k + 1)) = 4 * 2 ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]; norm_num; ring
      omega

private lemma swarStep_sound (w m x : ℕ) (hw : 1 ≤ w) (hb : swarLaneBound w (2 * m) x) :
    swarLaneBound (2 * w) m (swarStep w m x) ∧
    swarBlockSum (2 * w) m (swarStep w m x) = swarBlockSum w (2 * m) x := by
  induction m generalizing x with
  | zero =>
    have hx0 : x = 0 := by have := hb.1; simp at this; omega
    subst hx0
    exact ⟨⟨by simp [swarStep, repMask], fun i hi => by omega⟩, by simp [swarBlockSum]⟩
  | succ k ih =>
    set B := 2 ^ (2 * w)
    set H := 2 ^ w
    set lo0 := x % H
    set lo1 := (x >>> w) % H
    set hi := x >>> (2 * w)
    have hlo0_le : lo0 ≤ w := by simpa [lo0, H] using hb.2 0 (by omega)
    have hlo1_le : lo1 ≤ w := by simpa [lo1, H] using hb.2 1 (by omega)
    have hlo_sum_le : lo0 + lo1 ≤ 2 * w := by omega
    have hlo_sum_lt : lo0 + lo1 < B := lt_of_le_of_lt hlo_sum_le (two_mul_lt_two_pow_two_mul w hw)
    have hhi_bound : swarLaneBound w (2 * k) hi := by
      refine ⟨?_, fun i hi_lt => ?_⟩
      · dsimp only [hi]
        rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos (2 * w)),
          ← pow_add, show 2 * k * w + 2 * w = 2 * (k + 1) * w by ring]
        exact hb.1
      · dsimp only [hi]
        rw [nat_shiftRight_add, show 2 * w + i * w = (i + 2) * w by ring]
        exact hb.2 (i + 2) (by omega)
    obtain ⟨hih_b, hih_s⟩ := ih hi hhi_bound
    have hstep : swarStep w (k + 1) x = (lo0 + lo1) + swarStep w k hi * B := swarStep_succ w k x hw
    have hsr_succ : ∀ j, ((lo0 + lo1) + swarStep w k hi * B) >>> ((j + 1) * (2 * w)) =
        swarStep w k hi >>> (j * (2 * w)) := fun j => by
      rw [show (j + 1) * (2 * w) = 2 * w + j * (2 * w) by ring, ← nat_shiftRight_add,
        Nat.shiftRight_eq_div_pow _ (2 * w), Nat.add_mul_div_right _ _ (Nat.two_pow_pos (2 * w)),
        Nat.div_eq_of_lt hlo_sum_lt, zero_add]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hstep]
      have hmul := Nat.mul_le_mul_right B (show swarStep w k hi + 1 ≤ 2 ^ (k * (2 * w)) from hih_b.1)
      rw [add_mul, one_mul, ← pow_add, show k * (2 * w) + 2 * w = (k + 1) * (2 * w) by ring] at hmul
      omega
    · intro i hi_lt
      rw [hstep]
      cases i with
      | zero =>
        rw [zero_mul, Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_sum_lt]
        exact hlo_sum_le
      | succ j => rw [hsr_succ j]; exact hih_b.2 j (by omega)
    · unfold swarBlockSum
      rw [Finset.sum_range_succ']
      have h0 : (swarStep w (k + 1) x >>> (0 * (2 * w))) % B = lo0 + lo1 := by
        rw [hstep, zero_mul, Nat.shiftRight_zero, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_sum_lt]
      have hrest : ∑ i ∈ Finset.range k, (swarStep w (k + 1) x >>> ((i + 1) * (2 * w))) % B =
          swarBlockSum (2 * w) k (swarStep w k hi) := by
        refine Finset.sum_congr rfl fun j _ => ?_; rw [hstep, hsr_succ j]
      rw [h0, hrest, hih_s]
      unfold swarBlockSum
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
      have hshift : ∑ i ∈ Finset.range (2 * k), (hi >>> (i * w)) % H =
          ∑ i ∈ Finset.range (2 * k), (x >>> ((i + 1 + 1) * w)) % H := by
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [hi]; rw [nat_shiftRight_add, show 2 * w + i * w = (i + 1 + 1) * w by ring]
      rw [hshift]
      simp only [zero_mul, zero_add, one_mul, Nat.shiftRight_zero, lo0, lo1, H]
      omega

private lemma swarPopcount_sound (k w x : ℕ) (hw : 1 ≤ w)
    (hb : swarLaneBound w (2 ^ k) x) :
    swarPopcount k w x = swarBlockSum w (2 ^ k) x := by
  induction k generalizing w x with
  | zero =>
    unfold swarPopcount swarBlockSum
    simp only [pow_zero, Finset.range_one, Finset.sum_singleton, zero_mul, Nat.shiftRight_zero]
    exact (Nat.mod_eq_of_lt (by simpa using hb.1)).symm
  | succ k ih =>
    unfold swarPopcount
    have hshift : 1 <<< k = 2 ^ k := by rw [Nat.shiftLeft_eq, one_mul]
    rw [hshift]
    have hb2 : swarLaneBound w (2 * 2 ^ k) x := by
      simpa [pow_succ, mul_comm] using hb
    obtain ⟨hb', hs'⟩ := swarStep_sound w (2 ^ k) x hw hb2
    rw [ih (2 * w) (swarStep w (2 ^ k) x) (by omega) hb', hs']
    rw [pow_succ, mul_comm]

private lemma popcount1024_eq (x : ℕ) (hx : x < 2 ^ 1024) :
    popcount1024 x = ((Finset.range 1024).filter (fun i => x.testBit i)).card := by
  have h0 : swarLaneBound 1 (2 ^ 10) x := ⟨by rw [show 2 ^ 10 * 1 = 1024 by norm_num]; exact hx,
    fun i _ => by have := Nat.mod_lt (x >>> (i * 1)) (by norm_num : 0 < 2 ^ 1); omega⟩
  have hpop := swarPopcount_sound 10 1 x le_rfl h0
  change popcount1024 x = swarBlockSum 1 (2 ^ 10) x at hpop
  rw [hpop]
  unfold swarBlockSum
  rw [show (2 : ℕ) ^ 10 = 1024 by norm_num, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_one, pow_one, Nat.testBit, Nat.and_comm 1, Nat.and_one_is_mod]
  cases h : (x >>> i) % 2 with
  | zero => simp
  | succ r =>
    have hr : r = 0 := by have := Nat.mod_lt (x >>> i) (by norm_num : 0 < 2); omega
    subst hr; simp

private def smallPrimes443 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443]

private def isPrime448 (p : ℕ) : Bool :=
  decide (2 ≤ p) && (p == 2 || p % 2 != 0) && (p == 3 || p % 3 != 0) &&
    (p == 5 || p % 5 != 0) && (p == 7 || p % 7 != 0) &&
    (p == 11 || p % 11 != 0) && (p == 13 || p % 13 != 0) &&
    (p == 17 || p % 17 != 0) && (p == 19 || p % 19 != 0)

private lemma isPrime448_iff (p : ℕ) (hp : p ≤ 448) :
    isPrime448 p = true ↔ Nat.Prime p := by
  unfold isPrime448
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hp2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩
    by_contra hnp
    have hmp : (Nat.minFac p).Prime := Nat.minFac_prime (by omega)
    have hmd : Nat.minFac p ∣ p := Nat.minFac_dvd p
    have hmsq : Nat.minFac p ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hmle : Nat.minFac p ≤ 21 := by nlinarith
    have hmlt : Nat.minFac p < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun h => hnp (h ▸ hmp))
    have h2ge : 2 ≤ Nat.minFac p := hmp.two_le
    have hq : Nat.minFac p = 2 ∨ Nat.minFac p = 3 ∨ Nat.minFac p = 5 ∨ Nat.minFac p = 7 ∨
        Nat.minFac p = 11 ∨ Nat.minFac p = 13 ∨ Nat.minFac p = 17 ∨ Nat.minFac p = 19 := by
      have hne : ∀ c d, 2 ≤ d → d < c → d ∣ c → Nat.minFac p ≠ c := fun c d hd1 hd2 hdc heq => by
        have := (heq ▸ hmp).eq_one_or_self_of_dvd d hdc; omega
      have := hne 4 2 (by omega) (by omega) (by omega)
      have := hne 6 2 (by omega) (by omega) (by omega)
      have := hne 8 2 (by omega) (by omega) (by omega)
      have := hne 9 3 (by omega) (by omega) (by omega)
      have := hne 10 2 (by omega) (by omega) (by omega)
      have := hne 12 2 (by omega) (by omega) (by omega)
      have := hne 14 2 (by omega) (by omega) (by omega)
      have := hne 15 3 (by omega) (by omega) (by omega)
      have := hne 16 2 (by omega) (by omega) (by omega)
      have := hne 18 2 (by omega) (by omega) (by omega)
      have := hne 20 2 (by omega) (by omega) (by omega)
      have := hne 21 3 (by omega) (by omega) (by omega)
      omega
    have hmod : p % Nat.minFac p = 0 := Nat.mod_eq_zero_of_dvd hmd
    rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> rw [hq] at hmod hmlt <;> omega
  · intro hpr
    have hchk : ∀ q, 2 ≤ q → p = q ∨ p % q ≠ 0 := fun q hq => by
      by_cases h0 : p % q = 0
      · left; have := hpr.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h0); omega
      · right; exact h0
    exact ⟨⟨⟨⟨⟨⟨⟨⟨hpr.two_le, hchk 2 (by omega)⟩, hchk 3 (by omega)⟩, hchk 5 (by omega)⟩,
      hchk 7 (by omega)⟩, hchk 11 (by omega)⟩, hchk 13 (by omega)⟩, hchk 17 (by omega)⟩, hchk 19 (by omega)⟩

private def checkPrimeListRange : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => isPrime448 lo == smallPrimes443.contains lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then isPrime448 lo == smallPrimes443.contains lo
    else
      let mid := (lo + hi) / 2
      checkPrimeListRange fuel lo mid && checkPrimeListRange fuel (mid + 1) hi

private lemma checkPrimeListRange_ok : checkPrimeListRange 9 0 448 = true := by rfl

private lemma checkPrimeListRange_sound (fuel lo hi : ℕ)
    (hok : checkPrimeListRange fuel lo hi = true) (hfuel : hi - lo < 2 ^ fuel) :
    ∀ p, lo ≤ p → p ≤ hi → (isPrime448 p = true ↔ p ∈ smallPrimes443) := by
  induction fuel generalizing lo hi with
  | zero =>
    intro p h1 h2
    have heq : p = lo := by simp at hfuel; omega
    subst heq
    simp only [checkPrimeListRange, beq_iff_eq] at hok
    rw [hok, List.contains_iff_mem]
  | succ f ih =>
    unfold checkPrimeListRange at hok
    by_cases h : hi ≤ lo
    · simp only [h, ↓reduceIte, beq_iff_eq] at hok
      intro p h1 h2
      have heq : p = lo := by omega
      subst heq
      rw [hok, List.contains_iff_mem]
    · simp only [h, ↓reduceIte, Bool.and_eq_true] at hok
      intro p h1 h2
      set mid := (lo + hi) / 2
      by_cases hpm : p ≤ mid
      · exact ih lo mid hok.1 (by rw [pow_succ] at hfuel; omega) p h1 hpm
      · exact ih (mid + 1) hi hok.2 (by rw [pow_succ] at hfuel; omega) p (by omega) h2

private lemma smallPrimes443_spec (p : ℕ) (hp : p ≤ 448) :
    Nat.Prime p ↔ p ∈ smallPrimes443 := by
  rw [← isPrime448_iff p hp]
  exact checkPrimeListRange_sound 9 0 448 checkPrimeListRange_ok (by norm_num) p (Nat.zero_le p) hp

private def orMultiples (l : List ℕ) (init : ℕ) : ℕ :=
  l.foldl (fun acc p => acc ||| (repMask p (200000 / p + 1) <<< (2 * p))) init

private def primeMask : ℕ :=
  let full := (1 <<< 200001) - 1
  let c1 := orMultiples (smallPrimes443.take 43) 3
  let c2 := orMultiples (smallPrimes443.drop 43) 0
  full ^^^ ((c1 ||| c2) &&& full)

private lemma foldl_or_testBit (l : List ℕ) (f : ℕ → ℕ) (init k : ℕ) :
    (l.foldl (fun acc p => acc ||| f p) init).testBit k =
      (init.testBit k || l.any (fun p => (f p).testBit k)) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih => simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

private lemma testBit_primeMask (k : ℕ) (hk : k ≤ 200000) :
    primeMask.testBit k = true ↔ Nat.Prime k := by
  unfold primeMask orMultiples
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  have hmask : (((1 <<< 200001) - 1 : ℕ)).testBit k = true := by
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
  rw [hmask, Bool.and_true, Bool.true_xor, Bool.not_eq_true', foldl_or_testBit, foldl_or_testBit]
  have hany : ((smallPrimes443.take 43).any (fun p => (repMask p (200000 / p + 1) <<< (2 * p)).testBit k) ||
      (smallPrimes443.drop 43).any (fun p => (repMask p (200000 / p + 1) <<< (2 * p)).testBit k)) =
      smallPrimes443.any (fun p => (repMask p (200000 / p + 1) <<< (2 * p)).testBit k) := by
    rw [← List.any_append, List.take_append_drop]
  simp only [Nat.zero_testBit, Bool.false_or, Bool.or_assoc, hany]
  simp only [Bool.or_eq_false_iff, List.any_eq_false]
  have h3 : (3 : ℕ).testBit k = false ↔ 2 ≤ k := by
    rw [show (3 : ℕ) = 2 ^ 2 - 1 by norm_num, Nat.testBit_two_pow_sub_one]
    simp only [decide_eq_false_iff_not, not_lt]
  rw [h3]
  constructor
  · rintro ⟨hk2, hno⟩
    by_contra hnp
    have hp_prime : (Nat.minFac k).Prime := Nat.minFac_prime (by omega)
    have hp_dvd : Nat.minFac k ∣ k := Nat.minFac_dvd k
    have hp_sq : Nat.minFac k ^ 2 ≤ k := Nat.minFac_sq_le_self (by omega) hnp
    have hp_le : Nat.minFac k ≤ 448 := by nlinarith
    have hp_mem : Nat.minFac k ∈ smallPrimes443 := (smallPrimes443_spec _ hp_le).mp hp_prime
    have hbit := hno (Nat.minFac k) hp_mem
    have h2p : 2 * Nat.minFac k ≤ k := by have := hp_prime.two_le; nlinarith
    rw [Nat.testBit_shiftLeft, decide_eq_true h2p, Bool.true_and,
      testBit_repMask _ _ _ hp_prime.pos] at hbit
    have hlt : k - 2 * Nat.minFac k < Nat.minFac k * (200000 / Nat.minFac k + 1) := by
      have := Nat.lt_mul_div_succ 200000 hp_prime.pos; omega
    have hdvd : Nat.minFac k ∣ k - 2 * Nat.minFac k :=
      Nat.dvd_sub hp_dvd (dvd_mul_left _ 2)
    exact hbit (decide_eq_true ⟨hlt, hdvd⟩)
  · intro hk_prime
    refine ⟨hk_prime.two_le, fun p hp_mem => ?_⟩
    have hp_le : p ≤ 448 := by
      have : smallPrimes443.all (fun q => decide (q ≤ 448)) = true := by rfl
      rw [List.all_eq_true] at this
      exact of_decide_eq_true (this p hp_mem)
    have hp_prime : p.Prime := (smallPrimes443_spec p hp_le).mpr hp_mem
    rw [Nat.testBit_shiftLeft, testBit_repMask _ _ _ hp_prime.pos]
    intro htrue
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htrue
    obtain ⟨h2p, _, hdvd⟩ := htrue
    have hp_dvd_k : p ∣ k := by
      rw [← Nat.sub_add_cancel h2p]
      exact dvd_add hdvd (dvd_mul_left p 2)
    have heq := (hk_prime.dvd_iff_eq hp_prime.ne_one).mp hp_dvd_k
    have := hp_prime.pos
    omega

private inductive SumTree where
  | leaf (cnt : ℕ)
  | node (tot : ℕ) (l r : SumTree)

private def SumTree.total : SumTree → ℕ
  | .leaf c => c
  | .node t _ _ => t

private def buildTree : ℕ → ℕ → SumTree
  | 0, mask => .leaf (popcount1024 (mask &&& ((1 <<< 1024) - 1)))
  | d + 1, mask =>
    let l := buildTree d mask
    let r := buildTree d (mask >>> (1024 <<< d))
    .node (l.total + r.total) l r

private def queryTree : ℕ → SumTree → ℕ → ℕ
  | 0, _, _ => 0
  | d + 1, .node _ l r, blk =>
    let half := 1 <<< d
    if blk < half then queryTree d l blk
    else l.total + queryTree d r (blk - half)
  | _, _, _ => 0

private lemma card_filter_range_add (a b : ℕ) (P : ℕ → Bool) :
    ((Finset.range (a + b)).filter (fun i => P i)).card =
      ((Finset.range a).filter (fun i => P i)).card +
      ((Finset.range b).filter (fun i => P (a + i))).card := by
  have hsplit : Finset.range (a + b) = Finset.range a ∪ (Finset.range b).image (fun i => a + i) := by
    ext x; simp only [mem_range, mem_union, mem_image]
    constructor
    · intro hx; by_cases h : x < a
      · left; exact h
      · right; exact ⟨x - a, by omega, by omega⟩
    · rintro (h | ⟨i, hi, rfl⟩) <;> omega
  have hdisj : Disjoint ((Finset.range a).filter (fun i => P i))
      (((Finset.range b).image (fun i => a + i)).filter (fun i => P i)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter, mem_range, mem_image] at hx1 hx2
    obtain ⟨⟨i, _, rfl⟩, _⟩ := hx2; omega
  rw [hsplit, Finset.filter_union, Finset.card_union_of_disjoint hdisj, Finset.filter_image,
    Finset.card_image_of_injective _ (fun i j h => by omega)]

private lemma popcount1024_mask_chunk (mask r : ℕ) (hr : r ≤ 1024) :
    popcount1024 (mask &&& ((1 <<< r) - 1)) =
      ((Finset.range r).filter (fun i => mask.testBit i)).card := by
  have hlt : mask &&& ((1 <<< r) - 1) < 2 ^ 1024 := by
    have h1 : mask &&& ((1 <<< r) - 1) < 2 ^ r := by
      rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (Nat.two_pow_pos r)
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hr)
  rw [popcount1024_eq _ hlt]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range, Nat.testBit_and, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2, h1⟩

private lemma buildTree_total (d mask : ℕ) :
    (buildTree d mask).total =
      ((Finset.range (1024 * 2 ^ d)).filter (fun i => mask.testBit i)).card := by
  induction d generalizing mask with
  | zero =>
    simp only [buildTree, SumTree.total, pow_zero, mul_one]
    exact popcount1024_mask_chunk mask 1024 le_rfl
  | succ d ih =>
    change (buildTree d mask).total + (buildTree d (mask >>> (1024 <<< d))).total = _
    rw [ih mask, ih (mask >>> (1024 <<< d))]
    have hsh : 1024 <<< d = 1024 * 2 ^ d := Nat.shiftLeft_eq 1024 d
    rw [hsh, show 1024 * 2 ^ (d + 1) = 1024 * 2 ^ d + 1024 * 2 ^ d by ring, card_filter_range_add]
    congr 1
    apply congrArg Finset.card
    ext i
    simp [Nat.testBit_shiftRight]

private lemma queryTree_eq (d mask blk : ℕ) (hblk : blk < 2 ^ d) :
    queryTree d (buildTree d mask) blk =
      ((Finset.range (1024 * blk)).filter (fun i => mask.testBit i)).card := by
  induction d generalizing mask blk with
  | zero =>
    have hb : blk = 0 := by simp at hblk; omega
    subst hb; simp [queryTree]
  | succ d ih =>
    simp only [buildTree, queryTree]
    have hhalf : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
    have hsh : 1024 <<< d = 1024 * 2 ^ d := Nat.shiftLeft_eq 1024 d
    rw [hhalf, hsh]
    split_ifs with hlt
    · exact ih mask blk hlt
    · rw [buildTree_total d mask, ih (mask >>> (1024 * 2 ^ d)) (blk - 2 ^ d) (by rw [pow_succ] at hblk; omega)]
      rw [show 1024 * blk = 1024 * 2 ^ d + 1024 * (blk - 2 ^ d) by
        rw [← mul_add, Nat.add_sub_cancel' (by omega)], card_filter_range_add]
      congr 1
      apply congrArg Finset.card
      ext i
      simp [Nat.testBit_shiftRight]

private def piFast (tree : SumTree) (x : ℕ) : ℕ :=
  let blk := (x + 1) / 1024
  let rem := (x + 1) % 1024
  queryTree 8 tree blk + popcount1024 ((primeMask >>> (1024 * blk)) &&& ((1 <<< rem) - 1))

private lemma piFast_eq (x : ℕ) (hx : x ≤ 200000) :
    piFast (buildTree 8 primeMask) x = Nat.primeCounting x := by
  unfold piFast
  dsimp only
  set blk := (x + 1) / 1024
  set rem := (x + 1) % 1024
  have hblk : blk < 2 ^ 8 := by dsimp [blk]; omega
  have hrem : rem ≤ 1024 := le_of_lt (Nat.mod_lt _ (by norm_num))
  rw [queryTree_eq 8 primeMask blk hblk, popcount1024_mask_chunk _ rem hrem]
  have hr : ((Finset.range rem).filter (fun i => (primeMask >>> (1024 * blk)).testBit i)).card =
      ((Finset.range rem).filter (fun i => primeMask.testBit (1024 * blk + i))).card := by
    apply congrArg Finset.card; ext i; simp [Nat.testBit_shiftRight]
  have hsplit : x + 1 = 1024 * blk + rem := (Nat.div_add_mod (x + 1) 1024).symm
  have hpc : Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
    unfold Nat.primeCounting Nat.primeCounting'; rw [Nat.count_eq_card_filter_range]
  rw [hr, ← card_filter_range_add (1024 * blk) rem (fun i => primeMask.testBit i), ← hsplit, hpc]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨hi, hb⟩; exact ⟨hi, (testBit_primeMask i (by omega)).mp hb⟩
  · rintro ⟨hi, hp⟩; exact ⟨hi, (testBit_primeMask i (by omega)).mpr hp⟩

private def finM (n : ℕ) : ℕ :=
  if n == 3 then 32000
  else if n == 7 then 15000
  else if n ≤ 19 then 8000
  else if n ≤ 49 then 3000
  else if n ≤ 99 then 1500
  else if n ≤ 199 then 900
  else if n ≤ 299 then 600
  else if n ≤ 399 then 480
  else 0

private def witnessK (n : ℕ) : ℕ :=
  if n == 4 then 3 else if n == 6 then 5 else min n 7

private def checkRange (tree : SumTree) (n pn pnk0 pk0 : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else if pnk0 + pn * piFast tree hi ≤ piFast tree (n * lo) + pn * pk0 then true
    else if lo == hi then false
    else
      let mid := (lo + hi) / 2
      checkRange tree n pn pnk0 pk0 fuel lo mid &&
        checkRange tree n pn pnk0 pk0 fuel (mid + 1) hi

private def checkOneN (tree : SumTree) (n : ℕ) : Bool :=
  if n == 5 then true
  else
    let k0 := witnessK n
    checkRange tree n (piFast tree n) (piFast tree (n * k0)) (piFast tree k0) 16 (n + 1) (finM n - 1)

private def checkRangeN (tree : SumTree) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => checkOneN tree lo
  | fuel + 1, lo, hi =>
    if hi ≤ lo then checkOneN tree lo
    else
      let mid := (lo + hi) / 2
      checkRangeN tree fuel lo mid && checkRangeN tree fuel (mid + 1) hi

private def checkRatioOne (tree : SumTree) (n num den : ℕ) : Bool :=
  if n == 5 || n == 7 then true else piFast tree n * den ≤ n * num

private def checkRatioRange (tree : SumTree) (num den : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, lo, _ => checkRatioOne tree lo num den
  | fuel + 1, lo, hi =>
    if hi ≤ lo then checkRatioOne tree lo num den
    else
      let mid := (lo + hi) / 2
      checkRatioRange tree num den fuel lo mid && checkRatioRange tree num den fuel (mid + 1) hi

private def checkAll : Bool :=
  let tree := buildTree 8 primeMask
  checkRangeN tree 9 3 399 &&
  checkRatioRange tree 1 2 5 4 19 &&
  checkRatioRange tree 2 5 5 20 49 &&
  checkRatioRange tree 302 1000 6 50 99 &&
  checkRatioRange tree 267 1000 7 100 199 &&
  checkRatioRange tree 230 1000 7 200 299 &&
  checkRatioRange tree 209 1000 7 300 399 &&
  checkRatioRange tree 198 1000 10 400 1199 &&
  (piFast tree 60 == 17)

private lemma checkAll_ok : checkAll = true := by rfl

private lemma checkRange_sound (n pn pnk0 pk0 fuel lo hi : ℕ)
    (hpn : pn = Nat.primeCounting n)
    (hpnk0 : pnk0 = Nat.primeCounting (n * witnessK n))
    (hpk0 : pk0 = Nat.primeCounting (witnessK n))
    (hlim : n * hi ≤ 200000) (hn1 : 1 ≤ n)
    (hok : checkRange (buildTree 8 primeMask) n pn pnk0 pk0 fuel lo hi = true) :
    ∀ m, lo ≤ m → m ≤ hi →
      Nat.primeCounting (n * witnessK n) + Nat.primeCounting n * Nat.primeCounting m ≤
        Nat.primeCounting (n * m) + Nat.primeCounting n * Nat.primeCounting (witnessK n) := by
  induction fuel generalizing lo hi with
  | zero => simp [checkRange] at hok
  | succ f ih =>
    unfold checkRange at hok
    by_cases hhl : hi < lo
    · intro m h1 h2; omega
    · simp only [hhl, ↓reduceIte] at hok
      by_cases hpass : pnk0 + pn * piFast (buildTree 8 primeMask) hi ≤
          piFast (buildTree 8 primeMask) (n * lo) + pn * pk0
      · intro m h1 h2
        have hhi_le : hi ≤ 200000 := le_trans (Nat.le_mul_of_pos_left hi hn1) hlim
        have hnlo_le : n * lo ≤ 200000 := le_trans (Nat.mul_le_mul_left n (by omega)) hlim
        rw [piFast_eq hi hhi_le, piFast_eq (n * lo) hnlo_le, hpn, hpnk0, hpk0] at hpass
        have hpm : Nat.primeCounting m ≤ Nat.primeCounting hi := Nat.monotone_primeCounting h2
        have hpnm : Nat.primeCounting (n * lo) ≤ Nat.primeCounting (n * m) :=
          Nat.monotone_primeCounting (Nat.mul_le_mul_left n h1)
        have : Nat.primeCounting n * Nat.primeCounting m ≤ Nat.primeCounting n * Nat.primeCounting hi :=
          Nat.mul_le_mul_left _ hpm
        omega
      · simp only [hpass, ↓reduceIte] at hok
        by_cases heq : lo = hi
        · simp [heq] at hok
        · have hbeq : (lo == hi) = false := beq_false_of_ne heq
          rw [hbeq] at hok
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
          intro m h1 h2
          set mid := (lo + hi) / 2
          by_cases hmm : m ≤ mid
          · exact ih lo mid (le_trans (Nat.mul_le_mul_left n (by omega)) hlim) hok.1 m h1 hmm
          · exact ih (mid + 1) hi hlim hok.2 m (by omega) h2

private lemma checkRangeN_sound (fuel lo hi : ℕ)
    (hok : checkRangeN (buildTree 8 primeMask) fuel lo hi = true) (hfuel : hi - lo < 2 ^ fuel) :
    ∀ n, lo ≤ n → n ≤ hi → checkOneN (buildTree 8 primeMask) n = true := by
  induction fuel generalizing lo hi with
  | zero =>
    intro n h1 h2; have : n = lo := by simp at hfuel; omega
    subst this; exact hok
  | succ f ih =>
    unfold checkRangeN at hok
    by_cases h : hi ≤ lo
    · simp only [h, ↓reduceIte] at hok
      intro n h1 h2; have : n = lo := by omega
      subst this; exact hok
    · simp only [h, ↓reduceIte, Bool.and_eq_true] at hok
      intro n h1 h2
      set mid := (lo + hi) / 2
      by_cases hnm : n ≤ mid
      · exact ih lo mid hok.1 (by rw [pow_succ] at hfuel; omega) n h1 hnm
      · exact ih (mid + 1) hi hok.2 (by rw [pow_succ] at hfuel; omega) n (by omega) h2

private lemma checkRatioRange_sound (num den fuel lo hi : ℕ) (hden : 0 < den)
    (hok : checkRatioRange (buildTree 8 primeMask) num den fuel lo hi = true)
    (hfuel : hi - lo < 2 ^ fuel) (hhi : hi ≤ 200000) :
    ∀ n, lo ≤ n → n ≤ hi → n ≠ 5 → n ≠ 7 →
      (Nat.primeCounting n : ℝ) ≤ ((num : ℝ) / (den : ℝ)) * n := by
  induction fuel generalizing lo hi with
  | zero =>
    intro n h1 h2 h5 h7
    have : n = lo := by simp at hfuel; omega
    subst this
    unfold checkRatioRange checkRatioOne at hok
    have h5' : (n == 5) = false := beq_false_of_ne h5
    have h7' : (n == 7) = false := beq_false_of_ne h7
    rw [h5', h7'] at hok
    simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
    rw [piFast_eq n (by omega)] at hok
    have hR : (Nat.primeCounting n : ℝ) * den ≤ (n : ℝ) * num := by exact_mod_cast hok
    have hdpos : (0 : ℝ) < den := by exact_mod_cast hden
    rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]; linarith
  | succ f ih =>
    unfold checkRatioRange at hok
    by_cases h : hi ≤ lo
    · simp only [h, ↓reduceIte] at hok
      intro n h1 h2 h5 h7
      have : n = lo := by omega
      subst this
      unfold checkRatioOne at hok
      have h5' : (n == 5) = false := beq_false_of_ne h5
      have h7' : (n == 7) = false := beq_false_of_ne h7
      rw [h5', h7'] at hok
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hok
      rw [piFast_eq n (by omega)] at hok
      have hR : (Nat.primeCounting n : ℝ) * den ≤ (n : ℝ) * num := by exact_mod_cast hok
      have hdpos : (0 : ℝ) < den := by exact_mod_cast hden
      rw [div_mul_eq_mul_div, le_div_iff₀ hdpos]; linarith
    · simp only [h, ↓reduceIte, Bool.and_eq_true] at hok
      intro n h1 h2 h5 h7
      set mid := (lo + hi) / 2
      by_cases hnm : n ≤ mid
      · exact ih lo mid hok.1 (by rw [pow_succ] at hfuel; omega) (by omega) n h1 hnm h5 h7
      · exact ih (mid + 1) hi hok.2 (by rw [pow_succ] at hfuel; omega) hhi n (by omega) h2 h5 h7

private lemma pi60_eq : Nat.primeCounting 60 = 17 := by
  have h := checkAll_ok
  unfold checkAll at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rw [piFast_eq 60 (by omega)] at h
  exact h.2

private lemma case_finite {n m : ℕ} (hn3 : 3 ≤ n) (hn399 : n ≤ 399) (hn5 : n ≠ 5)
    (hnm : n < m) (hm : m < finM n) : a n ≤ (f n m : WithTop ℤ) := by
  have h := checkAll_ok
  unfold checkAll at h
  simp only [Bool.and_eq_true] at h
  have hone := checkRangeN_sound 9 3 399 h.1.1.1.1.1.1.1.1 (by norm_num) n hn3 hn399
  unfold checkOneN at hone
  simp only [beq_iff_eq, hn5, ↓reduceIte] at hone
  have hk_bounds : 1 ≤ witnessK n ∧ witnessK n ≤ n := by
    simp only [witnessK, beq_iff_eq]; split_ifs <;> omega
  have hlim : n * (finM n - 1) ≤ 200000 := by
    simp only [finM, beq_iff_eq]; split_ifs <;> omega
  have hnk_le : n * witnessK n ≤ 200000 :=
    le_trans (Nat.mul_le_mul hn399 hk_bounds.2) (by omega)
  have hk_le : witnessK n ≤ 200000 := by omega
  have hineq := checkRange_sound n _ _ _ 16 (n + 1) (finM n - 1)
    (piFast_eq n (by omega)) (piFast_eq _ hnk_le) (piFast_eq _ hk_le)
    hlim (by omega) hone m (by omega) (by omega)
  exact a_le_f_of_nat_ineq hk_bounds.1 hk_bounds.2 hineq

private lemma log_235 (N a b c : ℕ) (h : N = 2 ^ a * 3 ^ b * 5 ^ c) :
    log (N : ℕ) = a * log 2 + b * log 3 + c * log 5 := by
  rw [h]; push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow]

private lemma log_le_235 {n N : ℕ} (a b c : ℕ) (hn : 1 ≤ n) (hle : n ≤ N)
    (h : N = 2 ^ a * 3 ^ b * 5 ^ c) :
    log (n : ℕ) ≤ a * log 2 + b * log 3 + c * log 5 :=
  (log_le_log (by positivity) (by exact_mod_cast hle)).trans_eq (log_235 N a b c h)

private lemma main_proved : type_of% @OMA.S_oeis_a294509.main := by
  intro n hn1 hn5 m hnm
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · exact case_n_eq_1
  rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
  · exact case_n_eq_2 hnm
  by_cases h1200 : 1200 ≤ n
  · exact case_n_ge_1200 h1200 hnm pi60_eq
  have hall := checkAll_ok
  unfold checkAll at hall
  simp only [Bool.and_eq_true] at hall
  have hpi60 := pi60_eq
  have hl2 := log_two_gt_d9; have hl2' := log_two_lt_d9
  have hl3 := log_three_gt_d9; have hl3' := log_three_lt_d9
  have hl5 := log_five_gt_d9; have hl5' := log_five_lt_d9
  by_cases h400 : 400 ≤ n
  · have hr := checkRatioRange_sound 198 1000 10 400 1199 (by omega) hall.1.2 (by norm_num) (by omega)
      n h400 (by omega) hn5 (by omega)
    exact case_400_1199 h400 hnm hpi60 (by simpa [show (198 : ℝ) / 1000 = 0.198 by norm_num] using hr)
  by_cases hfin : m < finM n
  · exact case_finite hn3 (by omega) hn5 hnm hfin
  have hfin_ge : finM n ≤ m := by omega
  by_cases h3 : n = 3
  · subst h3
    have hm : 32000 ≤ m := by simpa [finM] using hfin_ge
    have hr : (Nat.primeCounting 3 : ℝ) ≤ (2 / 3 : ℝ) * (3 : ℕ) := by
      have : Nat.primeCounting 3 = 2 := by decide
      rw [this]; norm_num
    have hM := log_235 32000 8 0 3 (by norm_num)
    have hNm := log_235 96000 8 1 3 (by norm_num)
    exact asymptotic_bucket (M := 32000) (Nmin := 96000) (by omega) (by omega) hm
      (by omega) (by omega) hpi60 hr (by norm_num) (lN_hi := 1.099) (by push_cast; linarith)
      (lM_lo := 10.373) (by push_cast at hM; linarith) (lM_hi := 10.374) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 11.473) (by push_cast at hNm; linarith)
      (sN_lo := 309) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 1.92) (by norm_num) (c1 := 0.906) (by norm_num) (c2 := 0.643) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : n = 7
  · subst h7
    have hm : 15000 ≤ m := by simpa [finM] using hfin_ge
    have hr : (Nat.primeCounting 7 : ℝ) ≤ (4 / 7 : ℝ) * (7 : ℕ) := by
      have : Nat.primeCounting 7 = 4 := by decide
      rw [this]; norm_num
    have hN := log_le_235 (n := 7) (N := 8) 3 0 0 (by omega) (by omega) (by norm_num)
    have hM := log_235 15000 3 1 4 (by norm_num)
    have hNm := log_le_235 (n := 105000) (N := 120000) 6 1 4 (by omega) (by omega) (by norm_num)
    exact asymptotic_bucket (M := 15000) (Nmin := 105000) (by omega) (by omega) hm
      (by omega) (by omega) hpi60 hr (by norm_num) (lN_hi := 2.08) (by push_cast at hN; linarith)
      (lM_lo := 9.615) (by push_cast at hM; linarith) (lM_hi := 9.616) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 11.696) (by push_cast at hNm; linarith)
      (sN_lo := 324) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 2.2) (by norm_num) (c1 := 0.906) (by norm_num) (c2 := 0.643) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h19 : n ≤ 19
  · have hm : 8000 ≤ m := by
      have : finM n = 8000 := by unfold finM; simp [h3, h7, h19]
      omega
    have hr := checkRatioRange_sound 1 2 5 4 19 (by omega) hall.1.1.1.1.1.1.1.2 (by norm_num) (by omega)
      n (by omega) h19 hn5 h7
    have hN := log_le_235 (n := n) (N := 20) 2 0 1 (by omega) (by omega) (by norm_num)
    have hM := log_235 8000 6 0 3 (by norm_num)
    have hNm := log_235 32000 8 0 3 (by norm_num)
    exact asymptotic_bucket (M := 8000) (Nmin := 32000) (by omega) (by omega) hm
      (by omega) (Nat.mul_le_mul (by omega : 4 ≤ n) hm) hpi60 hr (by norm_num)
      (lN_hi := 2.996) (by push_cast at hN; linarith)
      (lM_lo := 8.987) (by push_cast at hM; linarith) (lM_hi := 8.988) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 10.374) (by push_cast at hNm; linarith)
      (sN_lo := 178) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 2.5) (by norm_num) (c1 := 0.892) (by norm_num) (c2 := 0.629) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h49 : n ≤ 49
  · have hm : 3000 ≤ m := by
      have : finM n = 3000 := by unfold finM; simp [h3, h7, show ¬ n ≤ 19 by omega, h49]
      omega
    have hr := checkRatioRange_sound 2 5 5 20 49 (by omega) hall.1.1.1.1.1.1.2 (by norm_num) (by omega)
      n (by omega) h49 hn5 h7
    have hN := log_le_235 (n := n) (N := 50) 1 0 2 (by omega) (by omega) (by norm_num)
    have hM := log_235 3000 3 1 3 (by norm_num)
    have hNm := log_235 60000 5 1 4 (by norm_num)
    exact asymptotic_bucket (M := 3000) (Nmin := 60000) (by omega) (by omega) hm
      (by omega) (Nat.mul_le_mul (by omega : 20 ≤ n) hm) hpi60 hr (by norm_num)
      (lN_hi := 3.913) (by push_cast at hN; linarith)
      (lM_lo := 8.006) (by push_cast at hM; linarith) (lM_hi := 8.007) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 11.003) (by push_cast at hNm; linarith)
      (sN_lo := 244) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 3.25) (by norm_num) (c1 := 0.901) (by norm_num) (c2 := 0.639) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h99 : n ≤ 99
  · have hm : 1500 ≤ m := by
      have : finM n = 1500 := by
        unfold finM; simp [h3, h7, show ¬ n ≤ 19 by omega, show ¬ n ≤ 49 by omega, h99]
      omega
    have hr := checkRatioRange_sound 302 1000 6 50 99 (by omega) hall.1.1.1.1.1.2 (by norm_num) (by omega)
      n (by omega) h99 hn5 h7
    have hN := log_le_235 (n := n) (N := 100) 2 0 2 (by omega) (by omega) (by norm_num)
    have hM := log_235 1500 2 1 3 (by norm_num)
    have hNm := log_235 75000 3 1 5 (by norm_num)
    exact asymptotic_bucket (M := 1500) (Nmin := 75000) (by omega) (by omega) hm
      (by omega) (Nat.mul_le_mul (by omega : 50 ≤ n) hm) hpi60 hr (by norm_num)
      (lN_hi := 4.606) (by push_cast at hN; linarith)
      (lM_lo := 7.313) (by push_cast at hM; linarith) (lM_hi := 7.314) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 11.226) (by push_cast at hNm; linarith)
      (sN_lo := 273) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 4.05) (by norm_num) (c1 := 0.903) (by norm_num) (c2 := 0.641) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h199 : n ≤ 199
  · have hm : 900 ≤ m := by
      have : finM n = 900 := by
        unfold finM; simp [h3, h7, show ¬ n ≤ 19 by omega, show ¬ n ≤ 49 by omega,
          show ¬ n ≤ 99 by omega, h199]
      omega
    have hr := checkRatioRange_sound 267 1000 7 100 199 (by omega) hall.1.1.1.1.2 (by norm_num) (by omega)
      n (by omega) h199 hn5 h7
    have hN := log_le_235 (n := n) (N := 200) 3 0 2 (by omega) (by omega) (by norm_num)
    have hM := log_235 900 2 2 2 (by norm_num)
    have hNm := log_235 90000 4 2 4 (by norm_num)
    exact asymptotic_bucket (M := 900) (Nmin := 90000) (by omega) (by omega) hm
      (by omega) (Nat.mul_le_mul (by omega : 100 ≤ n) hm) hpi60 hr (by norm_num)
      (lN_hi := 5.299) (by push_cast at hN; linarith)
      (lM_lo := 6.802) (by push_cast at hM; linarith) (lM_hi := 6.803) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 11.408) (by push_cast at hNm; linarith)
      (sN_lo := 300) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 4.9) (by norm_num) (c1 := 0.905) (by norm_num) (c2 := 0.642) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h299 : n ≤ 299
  · have hm : 600 ≤ m := by
      have : finM n = 600 := by
        unfold finM; simp [h3, h7, show ¬ n ≤ 19 by omega, show ¬ n ≤ 49 by omega,
          show ¬ n ≤ 99 by omega, show ¬ n ≤ 199 by omega, h299]
      omega
    have hr := checkRatioRange_sound 230 1000 7 200 299 (by omega) hall.1.1.1.2 (by norm_num) (by omega)
      n (by omega) h299 hn5 h7
    have hN := log_le_235 (n := n) (N := 300) 2 1 2 (by omega) (by omega) (by norm_num)
    have hM := log_235 600 3 1 2 (by norm_num)
    have hNm := log_235 120000 6 1 4 (by norm_num)
    exact asymptotic_bucket (M := 600) (Nmin := 120000) (by omega) (by omega) hm
      (by omega) (Nat.mul_le_mul (by omega : 200 ≤ n) hm) hpi60 hr (by norm_num)
      (lN_hi := 5.704) (by push_cast at hN; linarith)
      (lM_lo := 6.396) (by push_cast at hM; linarith) (lM_hi := 6.397) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 11.696) (by push_cast at hNm; linarith)
      (sN_lo := 346) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 5.7) (by norm_num) (c1 := 0.908) (by norm_num) (c2 := 0.644) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have hm : 480 ≤ m := by
      have : finM n = 480 := by
        unfold finM
        simp [h3, h7, show ¬ n ≤ 19 by omega, show ¬ n ≤ 49 by omega,
          show ¬ n ≤ 99 by omega, show ¬ n ≤ 199 by omega, show ¬ n ≤ 299 by omega,
          show n ≤ 399 by omega]
      omega
    have hr := checkRatioRange_sound 209 1000 7 300 399 (by omega) hall.1.1.2 (by norm_num) (by omega)
      n (by omega) (by omega) hn5 h7
    have hN := log_le_235 (n := n) (N := 400) 4 0 2 (by omega) (by omega) (by norm_num)
    have hM := log_235 480 5 1 1 (by norm_num)
    have hNm := log_235 144000 7 2 3 (by norm_num)
    exact asymptotic_bucket (M := 480) (Nmin := 144000) (by omega) (by omega) hm
      (by omega) (Nat.mul_le_mul (by omega : 300 ≤ n) hm) hpi60 hr (by norm_num)
      (lN_hi := 5.992) (by push_cast at hN; linarith)
      (lM_lo := 6.173) (by push_cast at hM; linarith) (lM_hi := 6.174) (by push_cast at hM; linarith)
      (by norm_num) (lNmin_hi := 11.878) (by push_cast at hNm; linarith)
      (sN_lo := 379) (by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num) (by norm_num)
      (d2 := 6.2) (by norm_num) (c1 := 0.909) (by norm_num) (c2 := 0.645) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OMA.P_oeis_a294509

theorem OMA.solution : type_of% @OMA.S_oeis_a294509.main :=
  OMA.P_oeis_a294509.main_proved
