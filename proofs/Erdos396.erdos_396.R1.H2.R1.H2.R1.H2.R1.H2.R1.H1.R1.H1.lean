import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# The limiting density for each offset in the fixed-cutoff sieve

For K = 2As and W = Ks, the proportion of the dyadic block admitting a
prime above K tends to log 2, uniformly for integer slopes from 1 to A.
A finite disjoint count bounds the discrepancy by the number of primes in
(K, K²]. The original three-quarters assertion follows for all eighteen offsets.

The Mertens estimates are adapted from the proof of PR 2471 by @senamakel,
through the balanced-primes proof credited to @ivillar, as in PR 82594.
-/

/- The log-two reciprocal density on prime shells above a scaled square root.
The partial summation estimates are from @ryouiki's PR #82594, following
@senamakel (PR #2471) and @ivillar (BalancedPrimes). The fixed M=2 carry
case was proposed by @cfopuser in PR #81395. -/

namespace OMA.E396Marg

open scoped Classical
open Real Finset Filter

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring


end OMA.E396Marg

/- A two-sided version of the prime reciprocal estimate in PR #82594, using
its Mertens and partial summation bounds. -/

namespace OMA.CarryDensityAnalytic
open Finset Filter Real
open OMA.E396Marg
open scoped Topology

private theorem interval_abs {K N : ℕ} (hk : 2≤K) (le : K≤N) :
    |mertensG N-mertensG K| ≤ (mertens1Const+1)*(1/Real.log K-1/Real.log N) := by
  induction N, le using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    calc
      _ ≤ |mertensG (n+1)-mertensG n|+|mertensG n-mertensG K| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (mertensG_step n (hk.trans hn)) ih
      _ = _ := by ring

/-- Uniform Mertens error for any two integer endpoints. -/
theorem shell_error {K N : ℕ} (hk : 2≤K) (le : K≤N) :
    |(∑p∈(Nat.primesLE N).filter (K<·),(1:ℝ)/p) -
      (Real.log (Real.log N) - Real.log (Real.log K))| ≤ (3*mertens1Const+1)/Real.log K := by
  have hc : 0 ≤ mertens1Const := (abs_nonneg _).trans (abs_sum_log_div_sub_log_le_nat 2)
  have hkp : 0<Real.log K := Real.log_pos (by exact_mod_cast (show 1<K by omega))
  have hkn : Real.log K≤Real.log N := Real.log_le_log (by positivity) (by exact_mod_cast le)
  have hnp := lt_of_lt_of_le hkp hkn
  have hsub : Nat.primesLE K ⊆ Nat.primesLE N := fun p hp =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans le,(Nat.mem_primesLE.mp hp).2⟩
  have region : (Nat.primesLE N).filter (K<·) = Nat.primesLE N \ Nat.primesLE K := by
    ext p
    by_cases hp : p.Prime <;> simp [Nat.mem_primesLE,hp]
  rw [region,Finset.sum_sdiff_eq_sub hsub]
  have hg := interval_abs hk le
  have gc : |mertensG N-mertensG K| ≤ (mertens1Const+1)/Real.log K := by
    apply hg.trans
    calc
      _ ≤ (mertens1Const+1)*(1/Real.log K) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (one_div_nonneg.mpr hnp.le)) (by linarith)
      _ = _ := by ring
  have endpoint (m : ℕ) (mp : 0<Real.log m) (km : Real.log K≤Real.log m) :
      |((∑p∈Nat.primesLE m, Real.log p/p)-Real.log m) / Real.log m| ≤ mertens1Const/Real.log K := by
    rw [abs_div,abs_of_pos mp]
    exact (div_le_div_of_nonneg_right (abs_sum_log_div_sub_log_le_nat m) mp.le).trans
      (div_le_div_of_nonneg_left hc hkp km)
  have hN := abs_le.mp (endpoint N hnp hkn)
  have hK := abs_le.mp (endpoint K hkp le_rfl)
  have g := abs_le.mp gc
  unfold mertensG at g
  have identity : (3*mertens1Const+1)/Real.log K =
      (mertens1Const+1)/Real.log K + mertens1Const/Real.log K + mertens1Const/Real.log K := by ring
  rw [identity, abs_le]
  constructor <;> linarith only [g.1,g.2,hN.1,hN.2,hK.1,hK.2]

/-- A shell with a growing lower endpoint inherits its log-log endpoint limit. -/
theorem shell_of_endpoints {K N : ℕ→ℕ} {a : ℝ}
    (kg : Tendsto K atTop atTop) (le : ∀ᶠ t in atTop, K t ≤ N t)
    (main : Tendsto (fun t => Real.log (Real.log (N t)) - Real.log (Real.log (K t))) atTop (𝓝 a)) :
    Tendsto (fun t => ∑p∈(Nat.primesLE (N t)).filter (K t<·),(1:ℝ)/p) atTop (𝓝 a) := by
  let f := fun t => Real.log (Real.log (N t)) - Real.log (Real.log (K t))
  let e := fun t => (3*mertens1Const+1)/Real.log (K t)
  have lg : Tendsto (fun t => Real.log (K t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp kg)
  have eps : Tendsto e atTop (𝓝 0) := by
    simpa [e,div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp lg).const_mul (3*mertens1Const+1)
  have a1 : Tendsto (fun t => f t-e t) atTop (𝓝 a) := by simpa [f] using main.sub eps
  have a2 : Tendsto (fun t => f t+e t) atTop (𝓝 a) := by simpa [f] using main.add eps
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' a1 a2
  · filter_upwards [kg.eventually_ge_atTop 2, le] with t low between
    have b := (abs_le.mp (shell_error low between)).1
    change _ ≤ _
    dsimp only [e,f]
    linarith only [b]
  · filter_upwards [kg.eventually_ge_atTop 2, le] with t low between
    have b := (abs_le.mp (shell_error low between)).2
    dsimp only [e,f]
    linarith only [b]

/-- The number of endpoint rounding errors per row tends to zero. -/
theorem prime_count {M : ℕ} (hM : 0<M) :
    Tendsto (fun T : ℕ => ((Nat.primesLE (M*T)).card : ℝ)/(T:ℝ)) atTop (𝓝 0) := by
  have scale : Tendsto (fun T : ℕ => ((M*T:ℕ):ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b,fun t ht => ht.trans (Nat.le_mul_of_pos_left _ hM)⟩
  have upper := scale.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  have lg := Real.tendsto_log_atTop.comp scale
  have small : Tendsto (fun T : ℕ => ((Real.log 4+1)*(M:ℝ))/Real.log ((M*T:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp lg).const_mul ((Real.log 4+1)*(M:ℝ))
  apply squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) _ small
  filter_upwards [upper,eventually_ge_atTop 1] with t ht tp
  simp only [Nat.floor_natCast] at ht
  rw [Nat.primesLE_card_eq_primeCounting]
  calc
    _ ≤ ((Real.log 4+1)*((M*t:ℕ):ℝ)/Real.log ((M*t:ℕ):ℝ))/(t:ℝ) :=
      div_le_div_of_nonneg_right ht (by positivity)
    _ = _ := by
      have tn : (t:ℝ)≠0 := by exact_mod_cast (show t≠0 by omega)
      push_cast
      field_simp

end OMA.CarryDensityAnalytic

/-
Distinct primes above the square root cutoff cannot divide the same positive
linear form. This gives an exact decomposition of the bad offsets in the
dyadic interval of #82594 and an explicit error bound for their number.
-/

/- A linear divisibility condition coprime to its modulus selects a single
residue class. In every half-open interval its exact count differs from the
interval length divided by the modulus by strictly less than one. -/

namespace OMA.AnnularProgressionFiber

open Finset

theorem interval {a L c p : ℕ} (hc : 0 < c) (hp : p.Prime) (small : c < p) :
    |(((Ico a (a+L)).filter (fun u => p∣c*(u+1)-1)).card : ℝ) - (L : ℝ)/p| < 1 := by
  have cop : p.Coprime c := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hc small)
  obtain ⟨u,_,hu⟩ := Nat.exists_mul_mod_eq_of_coprime 1 cop.symm hp.ne_zero
  let r := (u+p-1)%p
  have shift : r+1 ≡ u [MOD p] := calc
    r+1 ≡ (u+p-1)+1 [MOD p] := (Nat.mod_modEq (u+p-1) p).add_right 1
    _ = u+p := by have := hp.pos; omega
    _ ≡ u [MOD p] := by simp [Nat.ModEq]
  have hit : c*(r+1) ≡ 1 [MOD p] := (shift.mul_left c).trans hu
  have eq (t : ℕ) : p∣c*(t+1)-1 ↔ t ≡ r [MOD p] := by
    have pos : 1≤c*(t+1) := Nat.mul_pos hc (Nat.succ_pos _)
    constructor
    · intro hd
      have one := ((Nat.modEq_iff_dvd' pos).mpr hd).symm.trans hit.symm
      exact Nat.ModEq.add_right_cancel' 1 (Nat.ModEq.cancel_left_of_coprime cop one)
    · intro ht
      exact (((ht.add_right 1).mul_left c).trans hit).symm.dvd'
  have same := Finset.filter_congr (s := Ico a (a+L)) (fun t _ => eq t)
  rw [same]
  let H := ((Ico a (a+L)).filter (fun t => t ≡ r [MOD p])).card
  let U : ℚ := (((a+L:ℕ):ℚ)-r)/p
  let D : ℚ := ((a:ℚ)-r)/p
  have pr : (0:ℚ) < p := by exact_mod_cast hp.pos
  have delta : U-D = (L:ℚ)/p := by dsimp [U,D]; push_cast; ring
  have sorted : D ≤ U := by
    have non : 0 ≤ (L:ℚ)/p := by positivity
    linarith only [delta,non]
  have cards : (H:ℤ) = ⌈U⌉-⌈D⌉ := by
    have h := Nat.Ico_filter_modEq_card a (a+L) hp.pos r
    change (H:ℤ) = max (⌈U⌉-⌈D⌉) 0 at h
    rwa [max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil sorted))] at h
  have cq : (H:ℚ) = (⌈U⌉:ℚ)-(⌈D⌉:ℚ) := by exact_mod_cast cards
  have erat : |(H:ℚ)-(L:ℚ)/p| < 1 := by
    apply abs_lt.mpr
    constructor <;> linarith only [cq,delta,Int.le_ceil U,Int.le_ceil D,
      Int.ceil_lt_add_one U,Int.ceil_lt_add_one D]
  have ereal : ((|(H:ℚ)-(L:ℚ)/p|:ℚ):ℝ) < ((1:ℚ):ℝ) := by exact_mod_cast erat
  simpa [H] using ereal

theorem bound {W c p : ℕ} (_hW : 0 < W) (hc : 0 < c) (hp : p.Prime) (small : c < p) :
    |(((Ico W (2*W)).filter (fun u => p∣c*(u+1)-1)).card : ℝ) - (W : ℝ)/p| ≤ 1 := by
  simpa only [two_mul] using (interval (a:=W) (L:=W) hc hp small).le

end OMA.AnnularProgressionFiber


namespace OMA.AnnularBadCount

open Finset
open scoped Classical

theorem bound
    {c K W : ℕ} (hc : 0 < c) (hW : 0 < W) (hK : c ≤ K) (hcap : 2*c*W ≤ K^2) :
    |(((Ico W (2*W)).filter (fun u => ∃ k ≤ K, ∃ p : ℕ,
      p.Prime ∧ K<p ∧ c*(u+1)-1=p*k)).card : ℝ) -
        (W : ℝ) * (∑ p ∈ (Nat.primesLE (K^2)).filter (K<·), (1 : ℝ)/p)| ≤
      (((Nat.primesLE (K^2)).filter (K<·)).card : ℝ) := by
  let S := (Nat.primesLE (K^2)).filter (K<·)
  let F (p : ℕ) := (Ico W (2*W)).filter (fun u => p ∣ c*(u+1)-1)
  let B := (Ico W (2*W)).filter (fun u => ∃ k ≤ K, ∃ p : ℕ,
    p.Prime ∧ K<p ∧ c*(u+1)-1=p*k)
  have size {u : ℕ} (hu : u ∈ Ico W (2*W)) :
      0 < c*(u+1)-1 ∧ c*(u+1)-1 ≤ K^2 := by
    have a := (mem_Ico.mp hu).1
    have b := (mem_Ico.mp hu).2
    have low : u+1 ≤ c*(u+1) := Nat.le_mul_of_pos_left _ hc
    have hi := Nat.mul_le_mul_left c (show u+1 ≤ 2*W by omega)
    have cap : c * (2*W) ≤ K^2 := by simpa only [← Nat.mul_assoc, Nat.mul_comm c 2] using hcap
    omega
  have info {p : ℕ} (hp : p ∈ S) : p.Prime ∧ K < p := by
    exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩
  have sep {p q : ℕ} (hp : K < p) (hq : K < q) : K^2 < p*q := by
    have big := Nat.mul_le_mul (show K+1 ≤ p by omega) (show K+1 ≤ q by omega)
    nlinarith
  have union_eq : B = S.biUnion F := by
    ext u
    constructor
    · intro hu
      obtain ⟨hui, k, _, p, hp, hKp, hval⟩ := mem_filter.mp hu
      have hd : p ∣ c*(u+1)-1 := ⟨k,hval⟩
      have hs := size hui
      have hpX := (Nat.le_of_dvd hs.1 hd).trans hs.2
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpX,hp⟩, hKp⟩,
        mem_filter.mpr ⟨hui, hd⟩⟩
    · intro hu
      obtain ⟨p, hp, hpu⟩ := mem_biUnion.mp hu
      obtain ⟨hui, k, hval⟩ := mem_filter.mp hpu
      have pr := info hp
      have bnd := (size hui).2
      have hk : k ≤ K := by
        by_contra! h
        have := sep pr.2 h
        omega
      exact mem_filter.mpr ⟨hui, k, hk, p, pr.1, pr.2, hval⟩
  have disjoint : (S : Set ℕ).PairwiseDisjoint F := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have pu := (mem_filter.mp hu).2
    have qu := (mem_filter.mp hv).2
    have hp' := info hp
    have hq' := info hq
    have hs := size (mem_filter.mp hu).1
    have d := ((Nat.coprime_primes hp'.1 hq'.1).mpr ne).mul_dvd_of_dvd_of_dvd pu qu
    exact (sep hp'.2 hq'.2).not_ge ((Nat.le_of_dvd hs.1 d).trans hs.2)
  have count : B.card = ∑ p ∈ S, (F p).card := by rw [union_eq, card_biUnion disjoint]
  change |(B.card : ℝ) - (W : ℝ) * ∑ p ∈ S, (1 : ℝ) / p| ≤ (S.card : ℝ)
  rw [count, Nat.cast_sum, mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ S, |((F p).card : ℝ) - (W : ℝ) * (1 / p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, (1 : ℝ) := by
      apply sum_le_sum
      intro p hp
      have pr := info hp
      simpa only [F, mul_one_div] using OMA.AnnularProgressionFiber.bound hW hc pr.1 (lt_of_le_of_lt hK pr.2)
    _ = (S.card : ℝ) := by simp

end OMA.AnnularBadCount

/- The bad set and the parameterization are those of PR #82594. The reciprocal
sum over the prime shell tends to log 2 by the Mertens estimate of @senamakel and
@ivillar used there. The discrepancy below comes from exact counting in the annulus. -/

namespace OMA.AnnularBadLimit

open Finset Filter Real
open scoped Topology Classical

private theorem prime_shell :
    Tendsto (fun K : ℕ => ∑p∈(Nat.primesLE (K^2)).filter (K<·),(1:ℝ)/p)
      atTop (𝓝 (Real.log 2)) := by
  apply OMA.CarryDensityAnalytic.shell_of_endpoints (K := fun K => K)
    (N := fun K => K^2) tendsto_id
    (Eventually.of_forall (fun K : ℕ => Nat.le_self_pow (by decide) K))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with K hK
  have hpos : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < K by omega))
  rw [Nat.cast_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  rw [Real.log_mul (by norm_num) hpos.ne']
  ring

/-- The density converges uniformly in every integer slope between 1 and A. -/
theorem uniform
    (A : ℕ) (ha : 0<A) (ε : ℝ) (he : 0<ε) :
    ∀ᶠ s : ℕ in atTop, ∀ c : ℕ, 0<c → c≤A →
      let K := 2*A*s
      let W := K*s
      |(((Ico W (2*W)).filter (fun u => ∃ k ≤ K, ∃ p : ℕ,
        p.Prime ∧ K<p ∧ c*(u+1)-1=p*k)).card : ℝ)/(W:ℝ) - Real.log 2| < ε := by
  let K := fun s : ℕ => 2*A*s
  let W := fun s : ℕ => K s*s
  have gK : Tendsto K atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    exact ⟨b,fun s hs => hs.trans (Nat.le_mul_of_pos_left s (by positivity : 0<2*A))⟩
  have gW : Tendsto W atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨max 1 b,fun s hs => ?_⟩
    have sp : 0<s := (le_max_left 1 b).trans hs
    exact ((le_max_right 1 b).trans hs).trans (Nat.le_mul_of_pos_left s
      (by dsimp [K]; positivity))
  have hshell := (Metric.tendsto_nhds.mp (prime_shell.comp gK)) (ε/2) (by linarith)
  have prime := (OMA.CarryDensityAnalytic.prime_count (M:=2*A) (by positivity)).comp gW
  have herr := (Metric.tendsto_nhds.mp prime) (ε/2) (by linarith)
  filter_upwards [hshell,herr,eventually_ge_atTop (1:ℕ)] with s hsh hcount hs
  intro c hc hca
  let U := (Nat.primesLE ((K s)^2)).filter (K s<·)
  let H := ∑p∈U,(1:ℝ)/p
  let D := ((Ico (W s) (2*(W s))).filter (fun u => ∃ k≤K s, ∃p:ℕ,
    p.Prime ∧ K s<p ∧ c*(u+1)-1=p*k)).card
  have hpK : 0<K s := by dsimp [K]; positivity
  have wp : 0<W s := Nat.mul_pos hpK hs
  have wr : (0:ℝ)<W s := by exact_mod_cast wp
  have shape : (K s)^2=2*A*(W s) := by dsimp [K,W]; ring
  have ak : A ≤ K s := by
    unfold K
    calc A ≤ 2*A := by omega
         _ ≤ _ := Nat.le_mul_of_pos_right _ hs
  have cap : 2*c*(W s) ≤ (K s)^2 := by rw [shape]; gcongr
  have discrepancy := OMA.AnnularBadCount.bound hc wp (hca.trans ak) cap
  change |(D:ℝ)-(W s:ℝ)*H| ≤ (U.card:ℝ) at discrepancy
  have hratio : |(D:ℝ)/(W s:ℝ)-H| ≤ (U.card:ℝ)/(W s:ℝ) := by
    have eq : (D:ℝ)/(W s:ℝ)-H=((D:ℝ)-(W s:ℝ)*H)/(W s:ℝ) := by field_simp
    rw [eq,abs_div,abs_of_pos wr]
    exact div_le_div_of_nonneg_right discrepancy wr.le
  have HU : (U.card:ℝ) ≤ ((Nat.primesLE (2*A*(W s))).card : ℝ) := by
    exact_mod_cast (show U.card ≤ _ by dsimp [U]; rw [shape]; exact card_filter_le ..)
  change dist H (Real.log 2) < ε/2 at hsh
  rw [Real.dist_eq] at hsh
  change dist (((Nat.primesLE (2*A*(W s))).card:ℝ)/(W s:ℝ)) 0 < ε/2 at hcount
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hcount
  have close := (hratio.trans (div_le_div_of_nonneg_right HU wr.le)).trans_lt hcount
  change |(D:ℝ)/(W s:ℝ)-Real.log 2| < ε
  exact (abs_sub_le ((D:ℝ)/(W s:ℝ)) H (Real.log 2)).trans_lt (by linarith)

/-- The normalized bad-set densities of all eighteen original offsets converge
simultaneously to log 2 at every fixed cutoff B. -/
theorem all_offsets (B : ℕ) (ε : ℝ) (he : 0<ε) :
    let M := 2431 * Nat.factorial 18
    let A := M * B.factorial
    ∀ᶠ s : ℕ in atTop,
      let K := 2*A*s
      let W := K*s
      let bad := fun i : ℕ => (Ico W (2*W)).filter (fun u =>
        ∃ k ≤ K, ∃ p : ℕ, p.Prime ∧ K<p ∧ M/(i+1)*(B.factorial*(u+1))-1=p*k)
      ∀ i<18, |((bad i).card:ℝ)/(W:ℝ)-Real.log 2|<ε := by
  intro M A
  have ha : 0<A := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos 18)) (Nat.factorial_pos B)
  filter_upwards [uniform A ha ε he] with s hs
  dsimp only
  intro i hi
  let c := (M/(i+1))*B.factorial
  have hM : i+1≤M := by
    have := Nat.factorial_pos 18
    change i+1≤2431*Nat.factorial 18
    omega
  have cp : 0<c := Nat.mul_pos (Nat.div_pos hM (by omega)) (Nat.factorial_pos B)
  have cb : c≤A := Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  simpa only [c, A, M, Nat.mul_assoc] using hs c cp cb

end OMA.AnnularBadLimit

open Filter Finset
open scoped Classical

/-- The original three-quarters estimate follows from the sharp marginal limit. -/
theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro B _
  let M := 2431*Nat.factorial 18
  let A := M*B.factorial
  have ha : 0<A := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.factorial_pos 18)) (Nat.factorial_pos B)
  have gap : 0<(3/4:ℝ)-Real.log 2 := by linarith [Real.log_two_lt_d9]
  obtain ⟨s₀,h₀⟩ := eventually_atTop.mp (OMA.AnnularBadLimit.all_offsets B _ gap)
  refine ⟨max 1 s₀,?_⟩
  intro s hs
  have sp : 0<s := (le_max_left 1 s₀).trans hs
  let K := 2*A*s
  let W := K*s
  let D := fun i : ℕ => ((Ico W (2*W)).filter (fun u =>
    ∃ k≤K, ∃p:ℕ, p.Prime ∧ K<p ∧ M/(i+1)*(B.factorial*(u+1))-1=p*k)).card
  change ∀ i<18, 4*D i ≤ 3*W
  intro i hi
  have hi' := h₀ s ((le_max_right 1 s₀).trans hs) i hi
  change |(D i:ℝ)/(W:ℝ)-Real.log 2| < (3/4:ℝ)-Real.log 2 at hi'
  have wp : (0:ℝ)<W := by
    exact_mod_cast (show 0<W by dsimp [W,K]; positivity)
  have bd := (div_lt_iff₀ wp).mp (show (D i:ℝ)/(W:ℝ)<3/4 by linarith [(abs_lt.mp hi').2])
  exact_mod_cast (show (4:ℝ)*D i ≤ 3*W by linarith)
