import OMAStatements.S_oeis_a271834
import Mathlib

/-!
Proof for A271834 (Sykora's average ratio). The limit is 1 - 6/π^2.

Outline. Write b(n) for the sum of the reduced binomials, so r(n) = 1 - b(n)/2^n.
* The terms with gcd(n,m) > 1 contribute at most (n+1) 2^(n/2) to b(n) (`EE_le`), which is
  negligible against 2^n (`EE_tendsto`).
* The terms with gcd(n,m) = 1 are the unreduced binomials; by Moebius inversion their sum is
  the sum over d | n of μ(d) A(n,d), where A(n,d) is the sum of binomial(n,m) over the multiples
  m of d (`SS_eq`).
* Equidistribution: |d A(n,d) - 2^n| ≤ 2 d binomial(n, n/2) (`equidist`), by Abel summation
  (`abel_bound`) and the unimodality of the binomials (`tv_choose`); and
  binomial(n, n/2)/2^n ≤ 1/sqrt(n) (`mid_real`).
* So |sum_{gcd=1} binomial(n,m)/2^n - sum_{d|n} μ(d)/d| ≤ sum_{d|n} 2/sqrt(n) (`f1_bound`), and
  the sum of these bounds over n ≤ N is at most 4 sqrt(N) (1 + log N) = o(N) (`tau_sum`,
  `harm_le`, `log_sqrt_tendsto`).
* The average of sum_{d|n} μ(d)/d over n ≤ N tends to the sum of μ(d)/d^2 (`main_term_eq`,
  `main_term_close`), which is 1/ζ(2) = 6/π^2 (`L_value`).
-/

namespace OMA.P_oeis_a271834
open Finset OMA.S_oeis_a271834 Filter Topology

theorem abel_bound (w g : ℕ → ℝ) (B : ℝ) (hP : ∀ m, |∑ j ∈ range m, w j| ≤ B) (m : ℕ) :
    |∑ j ∈ range m, w j * g j - (∑ j ∈ range m, w j) * g m|
      ≤ B * ∑ j ∈ range m, |g (j + 1) - g j| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e1 : ∑ j ∈ range (m + 1), w j * g j = ∑ j ∈ range m, w j * g j + w m * g m :=
      sum_range_succ _ _
    have e2 : ∑ j ∈ range (m + 1), |g (j + 1) - g j|
        = ∑ j ∈ range m, |g (j + 1) - g j| + |g (m + 1) - g m| := sum_range_succ _ _
    have e3 : ∑ j ∈ range (m + 1), w j = ∑ j ∈ range m, w j + w m := sum_range_succ _ _
    have h1 : ∑ j ∈ range (m + 1), w j * g j - (∑ j ∈ range (m + 1), w j) * g (m + 1)
        = (∑ j ∈ range m, w j * g j - (∑ j ∈ range m, w j) * g m)
          + (∑ j ∈ range (m + 1), w j) * (g m - g (m + 1)) := by
      rw [e1, e3]; ring
    rw [h1, e2, mul_add]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    rw [abs_mul, abs_sub_comm (g m)]
    exact mul_le_mul_of_nonneg_right (hP (m + 1)) (abs_nonneg _)

theorem choose_succ_le_of_half_le {n j : ℕ} (h : n / 2 ≤ j) :
    n.choose (j + 1) ≤ n.choose j := by
  have h1 := Nat.choose_succ_right_eq n j
  have h2 : n - j ≤ j + 1 := by omega
  have h3 : n.choose (j + 1) * (j + 1) ≤ n.choose j * (j + 1) := by
    rw [h1]; exact Nat.mul_le_mul_left _ h2
  exact Nat.le_of_mul_le_mul_right h3 (Nat.succ_pos j)

theorem tv_choose (n m : ℕ) :
    ∑ j ∈ range m, |(n.choose (j + 1) : ℝ) - n.choose j| ≤
      if m ≤ n / 2 then (n.choose m : ℝ) else 2 * (n.choose (n / 2) : ℝ) - n.choose m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    by_cases h : m + 1 ≤ n / 2
    · have hm : m ≤ n / 2 := by omega
      rw [if_pos hm] at ih
      rw [if_pos h]
      have h5 : (n.choose m : ℝ) ≤ n.choose (m + 1) := by
        exact_mod_cast Nat.choose_le_succ_of_lt_half_left (by omega)
      rw [abs_of_nonneg (by linarith)]; linarith
    · have h5 : (n.choose (m + 1) : ℝ) ≤ n.choose m := by
        exact_mod_cast choose_succ_le_of_half_le (by omega)
      rw [if_neg h, abs_of_nonpos (by linarith)]
      by_cases hm : m ≤ n / 2
      · rw [if_pos hm] at ih
        have h6 : m = n / 2 := by omega
        rw [← h6]
        linarith
      · rw [if_neg hm] at ih; linarith

theorem prefix_w (d : ℕ) (hd : 0 < d) (m : ℕ) :
    ∃ q : ℕ, m ≤ q * d ∧ q * d < m + d ∧
      ∑ j ∈ range m, (if d ∣ j then (d : ℝ) - 1 else -1) = (q * d : ℝ) - m := by
  induction m with
  | zero => exact ⟨0, by simp, by simpa using hd, by simp⟩
  | succ m ih =>
    obtain ⟨q, h1, h2, h3⟩ := ih
    rw [sum_range_succ, h3]
    by_cases hdm : d ∣ m
    · obtain ⟨k, rfl⟩ := hdm
      have hq : q = k := by
        have h4 : k * d ≤ q * d := by linarith [mul_comm d k]
        have h5 : q * d < (k + 1) * d := by linarith [mul_comm d k, add_mul k 1 d]
        have h6 := Nat.le_of_mul_le_mul_right h4 hd
        have h7 := Nat.lt_of_mul_lt_mul_right h5
        omega
      subst hq
      refine ⟨q + 1, by linarith [add_mul q 1 d], by linarith [add_mul q 1 d], ?_⟩
      rw [if_pos (dvd_mul_right _ _)]; push_cast; ring
    · have h4 : m ≠ q * d := fun h => hdm (h ▸ dvd_mul_left _ _)
      refine ⟨q, by omega, by omega, ?_⟩
      rw [if_neg hdm]; push_cast; ring

theorem equidist (n d : ℕ) (hd : 0 < d) :
    |(d : ℝ) * ∑ j ∈ (range (n + 1)).filter (d ∣ ·), (n.choose j : ℝ) - 2 ^ n|
      ≤ 2 * d * n.choose (n / 2) := by
  have hP : ∀ m, |∑ j ∈ range m, (if d ∣ j then (d : ℝ) - 1 else -1)| ≤ d := by
    intro m
    obtain ⟨q, h1, h2, h3⟩ := prefix_w d hd m
    rw [h3, abs_le]
    have h1' : (m : ℝ) ≤ q * d := by exact_mod_cast h1
    have h2' : (q * d : ℝ) < m + d := by exact_mod_cast h2
    constructor <;> linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have key := abel_bound (fun j => if d ∣ j then (d : ℝ) - 1 else -1)
    (fun j => (n.choose j : ℝ)) d hP (n + 1)
  have htv := tv_choose n (n + 1)
  have h0 : (n.choose (n + 1) : ℝ) = 0 := by simp
  have hsum : ∑ j ∈ range (n + 1), (if d ∣ j then (d : ℝ) - 1 else -1) * (n.choose j : ℝ)
      = (d : ℝ) * ∑ j ∈ (range (n + 1)).filter (d ∣ ·), (n.choose j : ℝ) - 2 ^ n := by
    have h2n : (2 : ℝ) ^ n = ∑ j ∈ range (n + 1), (n.choose j : ℝ) := by
      rw [← Nat.cast_sum, Nat.sum_range_choose]; norm_num
    rw [h2n, sum_filter, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hne : ¬ (n + 1 ≤ n / 2) := by omega
  rw [if_neg hne, h0] at htv
  simp only [h0, mul_zero, sub_zero] at key
  rw [hsum] at key
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  calc _ ≤ (d : ℝ) * ∑ j ∈ range (n + 1), |(n.choose (j + 1) : ℝ) - n.choose j| := key
    _ ≤ (d : ℝ) * (2 * (n.choose (n / 2) : ℝ) - 0) := mul_le_mul_of_nonneg_left htv hd0
    _ = 2 * d * n.choose (n / 2) := by ring

theorem cb_bound (m : ℕ) : (2 * m + 1) * (Nat.centralBinom m) ^ 2 ≤ 16 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have h8 : 4 * (2 * m + 3) * (2 * m + 1) ≤ (m + 1) ^ 2 * 16 := by nlinarith
    have h9 : (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.centralBinom (m + 1)) ^ 2)
        ≤ (m + 1) ^ 2 * 16 ^ (m + 1) := by
      calc (m + 1) ^ 2 * ((2 * (m + 1) + 1) * (Nat.centralBinom (m + 1)) ^ 2)
          = (2 * m + 3) * ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 := by ring
        _ = (2 * m + 3) * (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 := by rw [h]
        _ = 4 * (2 * m + 3) * (2 * m + 1) * ((2 * m + 1) * (Nat.centralBinom m) ^ 2) := by ring
        _ ≤ 4 * (2 * m + 3) * (2 * m + 1) * 16 ^ m := Nat.mul_le_mul_left _ ih
        _ ≤ (m + 1) ^ 2 * 16 * 16 ^ m := Nat.mul_le_mul_right _ h8
        _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_left h9 (by positivity)

theorem mid_bound (n : ℕ) : (n + 1) * (n.choose (n / 2)) ^ 2 ≤ 4 ^ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := cb_bound m
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have h1 : 2 * m / 2 = m := by omega
    have h2 : (4 : ℕ) ^ (2 * m) = 16 ^ m := by rw [pow_mul]; norm_num
    rw [h1, h2]; exact h
  · have h := cb_bound (m + 1)
    rw [Nat.centralBinom_eq_two_mul_choose] at h
    have e : (2 * (m + 1)).choose (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (4 : ℕ) ^ (2 * m + 1) = 4 * 16 ^ m := by rw [pow_succ, pow_mul]; norm_num; ring
    have h3 : (16 : ℕ) ^ (m + 1) = 16 * 16 ^ m := by ring
    rw [e, h3] at h
    rw [h1, h2]
    nlinarith

theorem mid_real (n : ℕ) (hn : 1 ≤ n) :
    (n.choose (n / 2) : ℝ) / 2 ^ n ≤ 1 / Real.sqrt n := by
  have h := mid_bound n
  have hr : ((n : ℝ) + 1) * (n.choose (n / 2) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    have : ((2 : ℝ) ^ n) ^ 2 = ((4 ^ n : ℕ) : ℝ) := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]; exact_mod_cast h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hss : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn'.le
  rw [div_le_div_iff₀ (by positivity) hs, one_mul]
  have hc : (0 : ℝ) ≤ n.choose (n / 2) := Nat.cast_nonneg _
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, hss]
  nlinarith [sq_nonneg (n.choose (n / 2) : ℝ)]


/-- Sum of the binomials with gcd(n,m) = 1. -/
def SS (n : ℕ) : ℤ := ∑ m ∈ range (n + 1), if Nat.Coprime n m then (n.choose m : ℤ) else 0

/-- Sum of the reduced binomials with gcd(n,m) > 1. -/
def EE (n : ℕ) : ℤ :=
  ∑ m ∈ range (n + 1),
    if Nat.Coprime n m then 0 else ((n / n.gcd m).choose (m / n.gcd m) : ℤ)

theorem a_split (n : ℕ) : a n = 2 ^ n - SS n - EE n := by
  unfold a SS EE
  rw [sub_sub, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun m _ => ?_
  by_cases h : Nat.Coprime n m
  · rw [if_pos h, if_pos h, add_zero, Nat.Coprime.gcd_eq_one h]; simp
  · rw [if_neg h, if_neg h, zero_add]

theorem moebius_sum (k : ℕ) :
    ∑ d ∈ k.divisors, ArithmeticFunction.moebius d = if k = 1 then 1 else 0 := by
  rw [← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
    ArithmeticFunction.one_apply]

theorem SS_eq (n : ℕ) (hn : 1 ≤ n) :
    SS n = ∑ d ∈ n.divisors, ArithmeticFunction.moebius d *
      ∑ m ∈ (range (n + 1)).filter (d ∣ ·), (n.choose m : ℤ) := by
  unfold SS
  have h1 : ∀ m ∈ range (n + 1), (if Nat.Coprime n m then (n.choose m : ℤ) else 0)
      = ∑ d ∈ n.divisors, if d ∣ m then ArithmeticFunction.moebius d * (n.choose m : ℤ) else 0 := by
    intro m _
    rw [← sum_filter, ← sum_mul]
    have h2 : n.divisors.filter (· ∣ m) = (n.gcd m).divisors := by
      ext d
      simp only [mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨Nat.dvd_gcd h1 h3, Nat.gcd_ne_zero_left h2⟩
      · rintro ⟨h1, _⟩
        exact ⟨⟨h1.trans (Nat.gcd_dvd_left _ _), by omega⟩, h1.trans (Nat.gcd_dvd_right _ _)⟩
    rw [h2, moebius_sum]
    by_cases h : Nat.Coprime n m
    · rw [if_pos h, if_pos h]; ring
    · rw [if_neg h, if_neg h]; ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [mul_sum, sum_filter]

theorem EE_nonneg (n : ℕ) : 0 ≤ EE n :=
  sum_nonneg fun m _ => by split_ifs <;> positivity

theorem EE_le (n : ℕ) (hn : 1 ≤ n) : EE n ≤ (n + 1) * 2 ^ (n / 2) := by
  unfold EE
  have h1 : ∀ m ∈ range (n + 1),
      (if Nat.Coprime n m then 0 else ((n / n.gcd m).choose (m / n.gcd m) : ℤ))
        ≤ (2 : ℤ) ^ (n / 2) := by
    intro m _
    split_ifs with h
    · positivity
    · have hg : 2 ≤ n.gcd m := by
        have h3 : n.gcd m ≠ 0 := Nat.gcd_ne_zero_left (by omega)
        have h4 : n.gcd m ≠ 1 := h
        omega
      have h5 : (n / n.gcd m).choose (m / n.gcd m) ≤ 2 ^ (n / 2) :=
        (Nat.choose_le_two_pow _ _).trans
          (Nat.pow_le_pow_right (by norm_num) (Nat.div_le_div_left hg (by norm_num)))
      exact_mod_cast h5
  refine (sum_le_sum h1).trans ?_
  simp

theorem r_split (n : ℕ) : r n = 1 - (SS n : ℝ) / 2 ^ n - (EE n : ℝ) / 2 ^ n := by
  unfold r
  rw [a_split]
  push_cast
  field_simp

theorem f1_bound (n : ℕ) (hn : 1 ≤ n) :
    |(SS n : ℝ) / 2 ^ n - ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / d|
      ≤ ∑ _d ∈ n.divisors, 2 / Real.sqrt n := by
  rw [SS_eq n hn]
  push_cast
  rw [sum_div, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have he := equidist n d hd0
  have hm := mid_real n hn
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have e : (ArithmeticFunction.moebius d : ℝ) *
        (∑ m ∈ (range (n + 1)).filter (d ∣ ·), (n.choose m : ℝ)) / 2 ^ n
        - (ArithmeticFunction.moebius d : ℝ) / d
      = (ArithmeticFunction.moebius d : ℝ) *
        (((d : ℝ) * ∑ m ∈ (range (n + 1)).filter (d ∣ ·), (n.choose m : ℝ) - 2 ^ n)
          / (d * 2 ^ n)) := by
    field_simp
  rw [e, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < d * 2 ^ n)]
  have h3 : |(d : ℝ) * ∑ m ∈ (range (n + 1)).filter (d ∣ ·), (n.choose m : ℝ) - 2 ^ n|
      / (d * 2 ^ n) ≤ 2 / Real.sqrt n := by
    calc _ ≤ (2 * (d : ℝ) * (n.choose (n / 2) : ℝ)) / ((d : ℝ) * 2 ^ n) :=
          div_le_div_of_nonneg_right he (by positivity)
      _ = 2 * ((n.choose (n / 2) : ℝ) / 2 ^ n) := by field_simp
      _ ≤ 2 * (1 / Real.sqrt n) := by linarith
      _ = 2 / Real.sqrt n := by ring
  calc _ ≤ 1 * (2 / Real.sqrt n) :=
        mul_le_mul hmu h3 (by positivity) zero_le_one
    _ = 2 / Real.sqrt n := one_mul _


theorem sum_divisors_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F n d
      = ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), F (d * k) d := by
  have h1 : ∀ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F n d
      = ∑ d ∈ Icc 1 N, if d ∣ n then F n d else 0 := by
    intro n hn
    rw [← sum_filter]
    have hn' := mem_Icc.1 hn
    have h2 : n.divisors = (Icc 1 N).filter (· ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc]
      constructor
      · rintro ⟨h1, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h1 (by omega),
          (Nat.le_of_dvd (by omega) h1).trans hn'.2⟩, h1⟩
      · rintro ⟨_, h1⟩
        exact ⟨h1, by omega⟩
    rw [h2]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.1 hd).1
  rw [← sum_filter]
  have h3 : (Icc 1 N).filter (d ∣ ·) = (Icc 1 (N / d)).image (d * ·) := by
    ext n
    simp only [mem_filter, mem_Icc, mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, k, rfl⟩
      refine ⟨k, ⟨?_, ?_⟩, rfl⟩
      · rcases k with _ | k
        · simp at h1
        · omega
      · exact (Nat.le_div_iff_mul_le hd0).2 (by rw [mul_comm]; exact h2)
    · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
      have h4 := (Nat.le_div_iff_mul_le hd0).1 h2
      exact ⟨⟨Nat.mul_pos hd0 h1, by rw [mul_comm]; exact h4⟩, dvd_mul_right _ _⟩
  rw [h3, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd0 h)]

theorem sum_inv_sqrt (M : ℕ) : ∑ k ∈ Icc 1 M, 1 / Real.sqrt k ≤ 2 * Real.sqrt M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hs : Real.sqrt M ^ 2 = M := Real.sq_sqrt (Nat.cast_nonneg M)
    have ht : Real.sqrt ((M + 1 : ℕ) : ℝ) ^ 2 = (M : ℝ) + 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have htp : 0 < Real.sqrt ((M + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h1 : 1 / Real.sqrt ((M + 1 : ℕ) : ℝ)
        ≤ 2 * Real.sqrt ((M + 1 : ℕ) : ℝ) - 2 * Real.sqrt M := by
      rw [div_le_iff₀ htp]
      nlinarith [sq_nonneg (Real.sqrt ((M + 1 : ℕ) : ℝ) - Real.sqrt M)]
    linarith

theorem tau_sum (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ _d ∈ n.divisors, 2 / Real.sqrt n
      ≤ 4 * Real.sqrt N * ∑ d ∈ Icc 1 N, 1 / (d : ℝ) := by
  rw [sum_divisors_swap N (fun n _ => 2 / Real.sqrt n), mul_sum]
  refine sum_le_sum fun d hd => ?_
  have hd0 : 0 < d := (mem_Icc.1 hd).1
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hdr
  have hdd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hdr.le
  have e : ∀ k ∈ Icc 1 (N / d), 2 / Real.sqrt ((d * k : ℕ) : ℝ)
      = (2 / Real.sqrt d) * (1 / Real.sqrt k) := by
    intro k _
    rw [Nat.cast_mul, Real.sqrt_mul hdr.le]
    ring
  rw [sum_congr rfl e, ← mul_sum]
  have h2 := sum_inv_sqrt (N / d)
  have h3 : Real.sqrt ((N / d : ℕ) : ℝ) ≤ Real.sqrt N / Real.sqrt d := by
    rw [← Real.sqrt_div (Nat.cast_nonneg N)]
    exact Real.sqrt_le_sqrt Nat.cast_div_le
  have h4 : (0 : ℝ) ≤ 2 / Real.sqrt d := by positivity
  calc (2 / Real.sqrt d) * ∑ k ∈ Icc 1 (N / d), 1 / Real.sqrt k
      ≤ (2 / Real.sqrt d) * (2 * (Real.sqrt N / Real.sqrt d)) :=
        mul_le_mul_of_nonneg_left (by linarith) h4
    _ = 4 * Real.sqrt N * (1 / (Real.sqrt d * Real.sqrt d)) := by field_simp; ring
    _ = 4 * Real.sqrt N * (1 / d) := by rw [hdd]

theorem harm_le (N : ℕ) : ∑ d ∈ Icc 1 N, 1 / (d : ℝ) ≤ 1 + Real.log N := by
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc] at h
  simpa [one_div] using h

theorem log_sqrt_tendsto :
    Tendsto (fun N : ℕ => (1 + Real.log N) / Real.sqrt N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => 1 / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have h3 := (h2.add h1).comp tendsto_natCast_atTop_atTop
  rw [add_zero] at h3
  refine h3.congr fun N => ?_
  simp only [Function.comp, Real.sqrt_eq_rpow]
  ring

theorem main_term_eq (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / d
      = ∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / d * ((N / d : ℕ) : ℝ) := by
  rw [sum_divisors_swap N (fun _ d => (ArithmeticFunction.moebius d : ℝ) / d)]
  refine sum_congr rfl fun d _ => ?_
  simp [mul_comm]

theorem main_term_close (N : ℕ) (hN : 1 ≤ N) :
    |(∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / d * ((N / d : ℕ) : ℝ)) / N
        - ∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2|
      ≤ (∑ d ∈ Icc 1 N, 1 / (d : ℝ)) / N := by
  rw [sum_div, ← sum_sub_distrib, sum_div]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hd0 : 0 < d := (mem_Icc.1 hd).1
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmu : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have h1 : (((N / d : ℕ) : ℝ)) * d ≤ N := by exact_mod_cast Nat.div_mul_le_self N d
  have h2 : (N : ℝ) < d * (((N / d : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.lt_mul_div_succ N hd0
  have e : (ArithmeticFunction.moebius d : ℝ) / d * ((N / d : ℕ) : ℝ) / N
        - (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2
      = (ArithmeticFunction.moebius d : ℝ) *
        ((((N / d : ℕ) : ℝ) * d - N) / (d ^ 2 * N)) := by
    field_simp
  rw [e, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < d ^ 2 * N)]
  have h3 : |((N / d : ℕ) : ℝ) * d - N| ≤ d := by
    rw [abs_le]; constructor <;> nlinarith
  calc _ ≤ 1 * ((d : ℝ) / (d ^ 2 * N)) :=
        mul_le_mul hmu (div_le_div_of_nonneg_right h3 (by positivity)) (by positivity)
          zero_le_one
    _ = 1 / (d : ℝ) / N := by field_simp

theorem sum_Icc_shift (f : ℕ → ℝ) (N : ℕ) :
    ∑ d ∈ Icc 1 N, f d = ∑ k ∈ range N, f (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega), sum_range_succ, ih]

theorem summable_mu :
    Summable (fun k : ℕ => (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
  refine Summable.of_norm_bounded (g := fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) ^ 2) ?_ ?_
  · exact (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  · intro k
    have hmu : |(ArithmeticFunction.moebius (k + 1) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ 2)]
    exact div_le_div_of_nonneg_right hmu (by positivity)

theorem EE_tendsto : Tendsto (fun m : ℕ => (EE (m + 1) : ℝ) / 2 ^ (m + 1)) atTop (𝓝 0) := by
  have hh : Tendsto (fun k : ℕ => 2 * ((k : ℝ) ^ 1 / 2 ^ k) + 2 * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
    have a1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
    have a2 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    simpa using (a1.const_mul 2).add (a2.const_mul 2)
  have hdiv : Tendsto (fun m : ℕ => (m + 1) / 2) atTop atTop :=
    tendsto_atTop_mono (fun m => by omega) (Nat.tendsto_div_const_atTop (by norm_num : (2 : ℕ) ≠ 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hh.comp hdiv)
    (fun m => ?_) (fun m => ?_)
  · have := EE_nonneg (m + 1)
    have h0 : (0 : ℝ) ≤ EE (m + 1) := by exact_mod_cast this
    positivity
  · have h1 : (EE (m + 1) : ℝ) ≤ ((m + 1 : ℕ) + 1) * 2 ^ ((m + 1) / 2) := by
      exact_mod_cast EE_le (m + 1) (by omega)
    simp only [Function.comp]
    set k := (m + 1) / 2 with hk
    have hk2 : 2 * k ≤ m + 1 := by omega
    have hk3 : m + 1 ≤ 2 * k + 1 := by omega
    have hp : (2 : ℝ) ^ k * 2 ^ k ≤ 2 ^ (m + 1) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hk3' : ((m + 1 : ℕ) : ℝ) ≤ 2 * k + 1 := by exact_mod_cast hk3
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have e : 2 * ((k : ℝ) ^ 1 / 2 ^ k) + 2 * ((1 / 2 : ℝ) ^ k) = (2 * k + 2) / 2 ^ k := by
      rw [one_div, inv_pow]; field_simp
    rw [e, div_le_div_iff₀ (by positivity) h2k]
    calc (EE (m + 1) : ℝ) * 2 ^ k ≤ (((m + 1 : ℕ) : ℝ) + 1) * 2 ^ k * 2 ^ k :=
          mul_le_mul_of_nonneg_right h1 h2k.le
      _ ≤ (2 * k + 2) * (2 ^ k * 2 ^ k) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (2 * k + 2) * 2 ^ (m + 1) := mul_le_mul_of_nonneg_left hp (by positivity)


theorem L_value :
    ∑' k : ℕ, (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2
      = 6 / Real.pi ^ 2 := by
  have h2 : 1 < (2 : ℂ).re := by simp
  have hz := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius h2
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta h2, riemannZeta_two] at hz
  have hsum := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h2
  have hL : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) 2
      = ((∑' k : ℕ, (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 : ℝ)
          : ℂ) := by
    unfold LSeries
    rw [Summable.tsum_eq_zero_add hsum, LSeries.term_zero, zero_add, Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero k)]
    push_cast
    simp
  rw [hL] at hz
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  generalize (∑' k : ℕ, (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) = T
    at hz ⊢
  have h3 : (T : ℂ) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by
    push_cast
    field_simp
    linear_combination 6 * hz
  exact_mod_cast h3

theorem aux_sqrt (s c n : ℝ) (hs : s * s = n) (hsp : 0 < s) :
    4 * s * c / n = 4 * (c / s) := by
  subst hs; field_simp

theorem final_tendsto :
    Tendsto (fun n : ℕ => (∑ m ∈ Icc 1 n, r m) / (n : ℝ)) atTop
      (𝓝 (1 - ∑' k : ℕ, (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
  have hX : Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, ((SS m : ℝ) / 2 ^ m
      - ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d)) / N) atTop (𝓝 0) := by
    have hb : Tendsto (fun N : ℕ => 4 * ((1 + Real.log N) / Real.sqrt N)) atTop (𝓝 0) := by
      simpa using log_sqrt_tendsto.const_mul 4
    refine squeeze_zero_norm (fun N => ?_) hb
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : |∑ m ∈ Icc 1 N, ((SS m : ℝ) / 2 ^ m
        - ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d)|
        ≤ 4 * Real.sqrt N * (1 + Real.log N) := by
      calc _ ≤ ∑ m ∈ Icc 1 N, |(SS m : ℝ) / 2 ^ m
              - ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Icc 1 N, ∑ _d ∈ m.divisors, 2 / Real.sqrt m :=
            sum_le_sum fun m hm => f1_bound m (mem_Icc.1 hm).1
        _ ≤ 4 * Real.sqrt N * ∑ d ∈ Icc 1 N, 1 / (d : ℝ) := tau_sum N
        _ ≤ 4 * Real.sqrt N * (1 + Real.log N) :=
            mul_le_mul_of_nonneg_left (harm_le N) (by positivity)
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
    have hsp : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
    calc _ ≤ 4 * Real.sqrt N * (1 + Real.log N) / N := div_le_div_of_nonneg_right h1 hNr.le
      _ = 4 * ((1 + Real.log N) / Real.sqrt N) := aux_sqrt _ _ _ hs hsp
  have hY : Tendsto (fun N : ℕ =>
      (∑ m ∈ Icc 1 N, ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) / d) / N
        - ∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N => ?_) log_sqrt_tendsto
    rw [Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN
    have hs : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
    have hsp : 0 < Real.sqrt N := Real.sqrt_pos.2 hNr
    have hs1 : 1 ≤ Real.sqrt N := Real.one_le_sqrt.2 (by exact_mod_cast hN)
    have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    rw [main_term_eq]
    calc _ ≤ (∑ d ∈ Icc 1 N, 1 / (d : ℝ)) / N := main_term_close N hN
      _ ≤ (1 + Real.log N) / N := div_le_div_of_nonneg_right (harm_le N) hNr.le
      _ ≤ (1 + Real.log N) / Real.sqrt N :=
          div_le_div_of_nonneg_left (by linarith) hsp (by nlinarith)
  have hZ : Tendsto (fun N : ℕ =>
      ∑ d ∈ Icc 1 N, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) atTop
      (𝓝 (∑' k : ℕ, (ArithmeticFunction.moebius (k + 1) : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have h := summable_mu.hasSum.tendsto_sum_nat
    refine h.congr fun N => ?_
    rw [sum_Icc_shift]
  have hW : Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, (EE m : ℝ) / 2 ^ m) / N) atTop (𝓝 0) := by
    refine EE_tendsto.cesaro.congr fun N => ?_
    rw [sum_Icc_shift, div_eq_inv_mul]
  have hall := ((((tendsto_const_nhds (x := (1 : ℝ)) (f := (atTop : Filter ℕ))).sub hX).sub
    hY).sub hZ).sub hW
  rw [sub_zero, sub_zero, sub_zero] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have e : ∑ m ∈ Icc 1 N, r m = N - ∑ m ∈ Icc 1 N, (SS m : ℝ) / 2 ^ m
      - ∑ m ∈ Icc 1 N, (EE m : ℝ) / 2 ^ m := by
    simp_rw [r_split, sum_sub_distrib]
    simp
  rw [e, sum_sub_distrib]
  field_simp
  ring

end OMA.P_oeis_a271834

theorem OMA.solution : type_of% @OMA.S_oeis_a271834.main := by
  refine ⟨1 - 6 / Real.pi ^ 2, ?_, ?_, ?_⟩
  · rw [← OMA.P_oeis_a271834.L_value]
    exact OMA.P_oeis_a271834.final_tendsto
  · have h1 := Real.pi_gt_d2
    have hp : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have h2 : 6 / Real.pi ^ 2 ≤ 0.6095 := by
      rw [div_le_iff₀ hp]; nlinarith
    linarith
  · have h1 := Real.pi_lt_d4
    have h0 := Real.pi_pos
    have hp : (0 : ℝ) < Real.pi ^ 2 := by positivity
    have h2 : 0.6075 ≤ 6 / Real.pi ^ 2 := by
      rw [le_div_iff₀ hp]; nlinarith
    linarith
