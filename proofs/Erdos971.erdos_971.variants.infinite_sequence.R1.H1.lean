import OMAReductions.R_Erdos971_erdos_971_variants_infinite_sequence_R1

-- The Selberg sieve, Mertens estimates and prime-pair bound are adapted from
-- @senamakel, Erdős 851, PR 2394, commit 118de52. The mean singular weight
-- argument follows @marcusbuffett, PR 3352. We average the pair count over
-- multipliers, then discard small moduli and moduli with small totient.

section
open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem q24 (N : ℕ) :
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

theorem q21 {p : ℕ} (hp : p.Prime) (N : ℕ) :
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

theorem q27 (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem q63 (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem q64 (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem q26 :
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
    rw [q24]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := q27 N p hpp.pos
      _ ≤ _ := by exact_mod_cast q21 hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := q63 N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def q10 : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem q9 (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ q10 := by
  apply q26.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem q58 (N : ℕ) :
    Real.log N - 1 - q10 ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := q9 ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [q24]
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
  have hK := q9 (Nat.primesLE N)
  have hf := q64 N
  have : (N : ℝ) * (Real.log N - 1 - q10) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem q19 : 0 ≤ q10 := by
  have := q9 ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def q4 : ℝ := Real.log 4 + 1 + q10

theorem q12 (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ q4 := by
  have h1 := sum_log_div_le_nat N
  have h2 := q58 N
  have h3 := q19
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold q4; constructor <;> linarith

theorem q51 (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

theorem q69 (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem q82 (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [q69, q69]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem q43 {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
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
noncomputable def q5 (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem q74 (N : ℕ) (hN : 2 ≤ N) :
    |q5 (N + 1) - q5 N| ≤
      (q4 + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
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
  have hstep : F1 - F0 = (S1 - S0) / b := q82 N
  have hR : |S0 - a| ≤ q4 := q12 N
  have hdiff : q5 (N + 1) - q5 N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : q5 (N + 1) - q5 N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [q5]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := q43 ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ q4 * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (q4 + 1) * (1 / a - 1 / b) := by ring

theorem q54 (N : ℕ) (hN : 2 ≤ N) :
    |q5 N - q5 2| ≤ (q4 + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := q74 n hn
    calc |q5 (n + 1) - q5 2|
        = |(q5 (n + 1) - q5 n) + (q5 n - q5 2)| := by ring_nf
      _ ≤ |q5 (n + 1) - q5 n| + |q5 n - q5 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def q18 : ℝ :=
  |q5 2| + (2 * q4 + 1) / Real.log 2

theorem q52 : 0 ≤ q4 := by
  have := q19
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold q4; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ q18`. -/
theorem q22 (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ q18 := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := q54 N hN
  have hR := q12 N
  have hC := q52
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      q5 2 + (q5 N - q5 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show q5 2 + (q5 N - q5 2) = q5 N by ring]
    unfold q5; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      q4 / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ q4 / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ q4 / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (q4 + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (q4 + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (q4 + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (q4 + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (q4 + 1)]
    exact this
  have h3 : q18 =
      |q5 2| + (q4 + 1) / Real.log 2 + q4 / Real.log 2 := by
    unfold q18; ring
  rw [h3]
  calc _ ≤ |q5 2 + (q5 N - q5 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |q5 2| + |q5 N - q5 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem q65 (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := q51 x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := q18 + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem q29 (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := q22 ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := q65 x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem q20 {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        Real.log (1 - 1 / (p : ℝ)) ∧
      Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (mertens2Const) / log z`
with `c = mertens2Const + q10 / log 2`. -/
theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    Real.exp (-(mertens2Const + q10 / Real.log 2)) / Real.log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ Real.exp mertens2Const / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := Real.log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => (q20 (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - q10 / Real.log 2 ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := q9 (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        q10 / Real.log 2 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := Finset.sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (q20 (Nat.mem_primesLE.mp hp).2).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
    linarith
  have hM := q29 z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, Real.exp t / Real.log z = Real.exp (t - Real.log (Real.log z)) := by
    intro t
    rw [Real.exp_sub, Real.exp_log hlz]
  rw [hexp, hexp, ← Real.exp_log hPpos]
  constructor
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]

end OMALib.Mertens


open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]

/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def q34 (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def q8 (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, q34 g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def q6 (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / q8 g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, q34 g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem q35 {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset, mem_coe] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset, coe_filter, mem_coe] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

theorem q87 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < q34 g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

theorem q37 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, q34 g p :=
  prod_pos fun p hp => q87 hg0 hg1 (hS hp)

/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem q16 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ q8 g D := by
  unfold q8
  have := single_le_sum (f := fun S => ∏ p ∈ S, q34 g p)
    (fun S hS => (q37 hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem q44 (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    q6 g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / q8 g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, q34 g p := by
  unfold q6
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / q8 g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, q34 g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem q88 (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, q6 g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, q34 g p) / q8 g D else 0 := by
  set G := q8 g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, q34 g p
  have e1 : ∑ S ∈ D with U ⊆ S, q6 g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, q44 hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, q35 hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem q75 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, q34 g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, q34 g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (q34 g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold q34; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, q34 g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, q34 g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem q66 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, q6 g D S₁ * q6 g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / q8 g D := by
  set G := q8 g D with hG
  set a : Finset ι → ℝ := fun S => q6 g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, q34 g p)⁻¹
  have hG1 : 1 ≤ G := q16 hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      q6 g D S₁ * q6 g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [q75 hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w] <;> ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, q34 g p) / G else 0 :=
    q88 hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, q34 g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, q34 g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, q34 g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := q37 hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem q25 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |q6 g D S| ≤ 1 := by
  set G := q8 g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, q34 g p
  have hG1 : 1 ≤ G := q16 hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (q37 hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |q6 g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold q6
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + q34 g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold q34; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem q55 (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : q6 g D ∅ = 1 := by
  have hG1 : 1 ≤ q8 g D := q16 hg0 hg1 hDQ hemp
  unfold q6
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / q8 g D * q8 g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = q8 g D`. -/
theorem q45 {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / q8 g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := q6 g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0, Ne.symm hS0]
      have e1 : lam ∅ = 1 := q55 hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := q25 hg0 hg1 hDQ hdown hemp h₁
    have a2 := q25 hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [q66 hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / q8 g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

/-! ## Counting residue conditions -/


theorem q59 (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem q30 (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, q59 P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem q48 (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem q38 (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem q46 (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, q48 (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert q38 (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2 <;> (ext; simp)
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

/-! ## Selberg's sieve for residue conditions -/

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def q2 (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem q60 (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := q30 (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := q46 C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = q8 (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem q70 (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / q8 (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := q45 (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := q60 C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem q14 {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ q2 Q z, S ⊆ Q :=
  fun S hS => mem_powerset.mp (mem_filter.mp hS).1

theorem q67 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ q2 Q z, ∀ T ⊆ S, T ∈ q2 Q z := by
  intro S hS T hT
  simp only [q2, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem q17 {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ q2 Q z := by
  simp only [q2, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem q56 {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (q2 Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := q2 Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [q2, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [q2, coe_filter, mem_powerset, Set.mem_setOf_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`q2 Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem q49 (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / q8 (fun p => (omega C p : ℝ) / p) (q2 Q z) + (z : ℝ) ^ 4 := by
  have key := q70 N Q hQ C hper hω0 hω1 (q2 Q z) q14
    (q67 hQ) (q17 hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ q2 Q z, ∀ S₂ ∈ q2 Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [q2, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ q2 Q z, ∑ S₂ ∈ q2 Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ q2 Q z, ∑ S₂ ∈ q2 Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((q2 Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((q2 Q z).card : ℝ) ≤ z := by exact_mod_cast q56 hQ z
        have h0 : (0 : ℝ) ≤ ((q2 Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `q8` only depends on `g` on the primes of `Q`. -/
theorem q72 {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : q8 g D = q8 g' D := by
  unfold q8 q34
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]

/-! ## Prime pairs `p, p + d` -/

/-- The local condition of the prime-pair sieve: `p ∣ n (n + d)`. -/
def q11 (d : ℕ) (p n : ℕ) : Prop := p ∣ n * (n + d)

/-- The number of residues removed modulo `p` in the prime-pair sieve:
`1` if `p ∣ d`, otherwise `2`. -/
def q7 (d p : ℕ) : ℕ := if p ∣ d then 1 else 2

/-- Selberg's `G(z)` for the prime-pair sieve with difference `d`:
`G_d(z) = Σ_{m < z, m ∣ P(z)} Π_{p ∣ m} ω_d(p)/(p - ω_d(p))`, written over sets of primes
`< z` with product `< z`. -/
noncomputable def q50 (d z : ℕ) : ℝ :=
  q8 (fun p => (q7 d p : ℝ) / p) (q2 (Nat.primesBelow z) z)

theorem q62 (d p n : ℕ) : q11 d p n ↔ q11 d p (n % p) := by
  unfold q11
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

theorem q15 {d p r : ℕ} (hp : p.Prime) (hr : r < p) :
    q11 d p r ↔ r = 0 ∨ r + d % p = p := by
  unfold q11
  rw [hp.dvd_mul]
  have hk : d % p < p := Nat.mod_lt _ hp.pos
  have e1 : p ∣ r ↔ r = 0 := ⟨fun h => Nat.eq_zero_of_dvd_of_lt h hr, fun h => h ▸ dvd_zero p⟩
  have e2 : p ∣ r + d ↔ p ∣ r + d % p := by
    have : r + d = (r + d % p) + p * (d / p) := by
      have := Nat.mod_add_div d p; omega
    rw [this, Nat.dvd_add_left (dvd_mul_right p _)]
  have e3 : p ∣ r + d % p ↔ r + d % p = 0 ∨ r + d % p = p := by
    constructor
    · rintro ⟨m, hm⟩
      have : m < 2 := by
        by_contra h; push_neg at h
        have : p * 2 ≤ p * m := Nat.mul_le_mul_left _ h
        omega
      interval_cases m <;> simp_all
    · rintro (h | h) <;> rw [h]
      · exact dvd_zero p
  rw [e1, e2, e3]
  omega

theorem q32 {d p : ℕ} (hp : p.Prime) : omega (q11 d) p = q7 d p := by
  unfold omega q7
  have hk : d % p < p := Nat.mod_lt _ hp.pos
  split_ifs with hd
  · have : (range p).filter (q11 d p) = {0} := by
      ext r
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hr, h⟩
        rw [q15 hp hr, Nat.mod_eq_zero_of_dvd hd] at h
        omega
      · rintro rfl; exact ⟨hp.pos, (q15 hp hp.pos).mpr (Or.inl rfl)⟩
    rw [this, card_singleton]
  · have hk0 : d % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    have : (range p).filter (q11 d p) = {0, p - d % p} := by
      ext r
      simp only [mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hr, h⟩
        rw [q15 hp hr] at h
        omega
      · intro h
        have hr : r < p := by omega
        refine ⟨hr, (q15 hp hr).mpr ?_⟩
        omega
    rw [this, card_insert_of_notMem (by simp; omega), card_singleton]

theorem q39 (d p : ℕ) : 0 < q7 d p := by
  unfold q7; split_ifs <;> norm_num

theorem q23 {d p : ℕ} (hd : Even d) (hp : p.Prime) : q7 d p < p := by
  unfold q7
  split_ifs with h
  · exact hp.one_lt
  · have h2 : p ≠ 2 := by rintro rfl; exact h (even_iff_two_dvd.mp hd)
    have := hp.two_le; omega

/-- **Selberg upper bound for prime pairs, explicit form.** For even `d` and any level
`z ≥ 2`, the number of primes `p ≤ x` with `p + d` prime is at most
`z + (x + 1) / G_d(z) + z ^ 4`. -/
theorem q33 (d x z : ℕ) (hd : Even d) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
      ≤ z + (x + 1) / q50 d z + (z : ℝ) ^ 4 := by
  set Q := Nat.primesBelow z
  have hQ : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesBelow.mp hp).2
  have hsub : (range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)
      ⊆ range z ∪ (range (x + 1)).filter (fun n => ∀ p ∈ Q, ¬ q11 d p n) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_union, mem_range, mem_filter]
    by_cases hnz : n < z
    · exact Or.inl hnz
    · right
      refine ⟨hn.1, fun q hq hdiv => ?_⟩
      have hq' := Nat.mem_primesBelow.mp hq
      unfold q11 at hdiv
      rcases (hq'.2.dvd_mul).mp hdiv with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hq'.2 hn.2.1).mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq'.2 hn.2.2).mp h; omega
  have hω0 : ∀ p ∈ Q, 0 < omega (q11 d) p := fun p hp => by
    rw [q32 (hQ p hp)]; exact q39 d p
  have hω1 : ∀ p ∈ Q, omega (q11 d) p < p := fun p hp => by
    rw [q32 (hQ p hp)]; exact q23 hd (hQ p hp)
  have hsieve := q49 (x + 1) z hz Q hQ (q11 d) (q62 d) hω0 hω1
  have hG : q8 (fun p => (omega (q11 d) p : ℝ) / p) (q2 Q z) = q50 d z :=
    q72 q14 fun p hp => by rw [q32 (hQ p hp)]
  rw [hG] at hsieve
  push_cast at hsieve
  have hcard := card_le_card hsub
  have hu := card_union_le (range z) ((range (x + 1)).filter (fun n => ∀ p ∈ Q, ¬ q11 d p n))
  rw [card_range] at hu
  have : (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
      ≤ z + (((range (x + 1)).filter (fun n => ∀ p ∈ Q, ¬ q11 d p n)).card : ℝ) := by
    exact_mod_cast hcard.trans hu
  linarith

/-- Choice of the sieve level: for `x ≥ 2^16` there is `z ≥ 2` with
`(z + z^4) (log x)^2 ≤ 32 x` and `log x ≤ 16 log z` (take `z = ⌊x^{1/8}⌋`). -/
theorem q78 (x : ℕ) (hx : 65536 ≤ x) :
    ∃ z : ℕ, 2 ≤ z ∧ ((z : ℝ) + (z : ℝ) ^ 4) * Real.log x ^ 2 ≤ 32 * x ∧
      Real.log x ≤ 16 * Real.log z := by
  set y : ℝ := (x : ℝ) ^ ((1 : ℝ) / 8) with hydef
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy8 : y ^ 8 = x := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hxR : (65536 : ℝ) ≤ x := by exact_mod_cast hx
  have hy4 : 4 ≤ y := by
    by_contra h; push_neg at h
    have : y ^ 8 < 4 ^ 8 := pow_lt_pow_left₀ h hy0 (by norm_num)
    rw [hy8] at this; norm_num at this; linarith
  set z := ⌊y⌋₊
  have hzle : (z : ℝ) ≤ y := Nat.floor_le hy0
  have hzgt : y < z + 1 := Nat.lt_floor_add_one y
  have hz3 : (3 : ℝ) < z := by linarith
  have hz2 : 2 ≤ z := by
    have : (2 : ℝ) < z := by linarith
    exact_mod_cast this.le
  have hzpos : (0 : ℝ) < z := by linarith
  have hlogx : Real.log x = 8 * Real.log y := by
    rw [← hy8, Real.log_pow]; norm_num
  have hlogy : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  refine ⟨z, hz2, ?_, ?_⟩
  · have h1 : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * y ^ 4 := by
      have : (z : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hzpos.le hzle 4
      have : y ≤ y ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) ≤ y) 3]
      linarith
    have h2 : Real.log x ^ 2 ≤ 64 * y ^ 2 := by
      rw [hlogx]; nlinarith
    have h3 : (16 : ℝ) ≤ y ^ 2 := by nlinarith
    have h4 : 0 ≤ Real.log x ^ 2 := sq_nonneg _
    calc ((z : ℝ) + (z : ℝ) ^ 4) * Real.log x ^ 2 ≤ (2 * y ^ 4) * (64 * y ^ 2) := by
          apply mul_le_mul h1 h2 h4 (by positivity)
      _ = 128 * (y ^ 4 * y ^ 2) := by ring
      _ ≤ 8 * (y ^ 4 * y ^ 2 * y ^ 2) := by nlinarith [pow_nonneg hy0 4, pow_nonneg hy0 2]
      _ = 8 * y ^ 8 := by ring
      _ ≤ 32 * x := by rw [hy8]; linarith
  · have hzy : y / 2 ≤ z := by linarith
    have h1 : Real.log (y / 2) ≤ Real.log z := Real.log_le_log (by linarith) hzy
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h2 : Real.log 4 ≤ Real.log y := Real.log_le_log (by norm_num) hy4
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlogx]; linarith

/-- The singular-series factor `Π_{p ∣ d, p > 2} (1 + 1/p)` of the prime-pair bound. -/
noncomputable def q1 (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors with 2 < p, (1 + 1 / (p : ℝ))

theorem q3 (d : ℕ) : 1 ≤ q1 d := by
  unfold q1
  have := prod_le_prod (s := d.primeFactors.filter (fun p => 2 < p)) (f := fun _ : ℕ => (1 : ℝ))
    (g := fun p : ℕ => 1 + 1 / (p : ℝ)) (fun _ _ => zero_le_one)
    (fun p _ => by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith)
  simpa using this

/-- **Mertens-type input for the prime-pair sieve** (an explicit hypothesis, to be discharged
by a Mertens library): `c log² z ≤ G_d(z) · Π_{p ∣ d, p > 2} (1 + 1/p)` for all even `d > 0`
and all `z ≥ 2`. Classically this holds for some absolute `c > 0`. -/
def q28 (c : ℝ) : Prop :=
  ∀ d : ℕ, 0 < d → Even d → ∀ z : ℕ, 2 ≤ z →
    c * Real.log z ^ 2 ≤ q50 d z * q1 d

/-- **Upper bound for prime pairs with a given difference (Romanoff-ready).**
Given the Mertens-type lower bound `q28 c`, there is an absolute `C` such that for
every even `d > 0` and every `x ≥ 2`,
`#{p ≤ x : p and p + d prime} ≤ C · x / log² x · Π_{p ∣ d, p > 2} (1 + 1/p)`. -/
theorem q13 {c : ℝ} (hc : 0 < c) (hG : q28 c) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → Even d → ∀ x : ℕ, 2 ≤ x →
      (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
        ≤ C * ((x : ℝ) / Real.log x ^ 2) * q1 d := by
  refine ⟨320 + 512 / c, by positivity, fun d hd0 hd x hx => ?_⟩
  set PP := q1 d
  have hPP : 1 ≤ PP := q3 d
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log x ^ 2 := by positivity
  set cnt := (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
  have hcnt0 : cnt ≤ x + 1 := by
    have := card_filter_le (range (x + 1)) (fun p => p.Prime ∧ (p + d).Prime)
    rw [card_range] at this
    simp only [cnt]; exact_mod_cast this
  by_cases hbig : 65536 ≤ x
  · obtain ⟨z, hz2, hzrem, hlogz⟩ := q78 x hbig
    have hs := q33 d x z hd hz2
    have hGz := hG d hd0 hd z hz2
    have hGpos : 0 < q50 d z := by
      have := q16 (Q := Nat.primesBelow z)
        (g := fun p => (q7 d p : ℝ) / p) (D := q2 (Nat.primesBelow z) z)
        (fun p hp => div_pos (by exact_mod_cast q39 d p)
          (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.pos))
        (fun p hp => by
          have hp' := (Nat.mem_primesBelow.mp hp).2
          rw [div_lt_one (by exact_mod_cast hp'.pos)]; exact_mod_cast q23 hd hp')
        q14 (q17 hz2)
      unfold q50; linarith
    have hlz : Real.log x ^ 2 ≤ 256 * Real.log z ^ 2 := by nlinarith
    have hlz0 : 0 < Real.log z ^ 2 := by nlinarith
    -- main term
    have hmain : ((x : ℝ) + 1) / q50 d z ≤ (512 / c) * ((x : ℝ) / Real.log x ^ 2) * PP := by
      rw [div_le_iff₀ hGpos]
      have e : (512 / c) * ((x : ℝ) / Real.log x ^ 2) * PP * q50 d z
          = (512 * x) / (c * Real.log x ^ 2) * (q50 d z * PP) := by
        field_simp
      rw [e]
      have h1 : (512 * (x : ℝ)) / (c * Real.log x ^ 2) * (c * Real.log z ^ 2)
          ≤ (512 * x) / (c * Real.log x ^ 2) * (q50 d z * PP) :=
        mul_le_mul_of_nonneg_left hGz (by positivity)
      refine le_trans ?_ h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have k1 : ((x : ℝ) + 1) * Real.log x ^ 2 ≤ (2 * x) * (256 * Real.log z ^ 2) :=
        mul_le_mul (by linarith) hlz hL2.le (by linarith)
      have k2 := mul_le_mul_of_nonneg_left k1 hc.le
      nlinarith
    have hrem : (z : ℝ) + (z : ℝ) ^ 4 ≤ 32 * ((x : ℝ) / Real.log x ^ 2) * PP := by
      have : (z : ℝ) + (z : ℝ) ^ 4 ≤ 32 * ((x : ℝ) / Real.log x ^ 2) := by
        rw [mul_div_assoc', le_div_iff₀ hL2]; exact hzrem
      have h0 : 0 ≤ 32 * ((x : ℝ) / Real.log x ^ 2) := by positivity
      nlinarith
    have h0 : 0 ≤ ((x : ℝ) / Real.log x ^ 2) * PP := by positivity
    calc cnt ≤ z + (x + 1) / q50 d z + (z : ℝ) ^ 4 := hs
      _ ≤ 32 * ((x : ℝ) / Real.log x ^ 2) * PP + (512 / c) * ((x : ℝ) / Real.log x ^ 2) * PP := by
        linarith
      _ ≤ (320 + 512 / c) * ((x : ℝ) / Real.log x ^ 2) * PP := by nlinarith
  · push_neg at hbig
    have hxs : (x : ℝ) < 65536 := by exact_mod_cast hbig
    have hlog : Real.log x < 12 := by
      have h1 : Real.log x < Real.log 65536 := Real.log_lt_log (by linarith) hxs
      have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
        rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hLsq : Real.log x ^ 2 ≤ 144 := by nlinarith
    have h1 : cnt ≤ 288 * ((x : ℝ) / Real.log x ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ hL2]; nlinarith
    have h0 : 0 ≤ ((x : ℝ) / Real.log x ^ 2) := by positivity
    have h2 : 0 ≤ 512 / c * ((x : ℝ) / Real.log x ^ 2) * PP := by positivity
    nlinarith

/-! ## Brun–Titchmarsh -/

/-! ## A lower bound for `G` (Rankin's trick) -/

/-- **Rankin lower bound for Selberg's `G`.** If `Q ⊆ Qbig` consists of primes and `h ≥ 0`
on `Qbig`, then for every `ε ≥ 0`,
`Π_{p∈Q} (1 + h p) - z^{-ε} Π_{p∈Q} (1 + h p · p^ε) ≤ G` (support `q2 Qbig z`). -/
theorem q61 (g : ℕ → ℝ) (Q Qbig : Finset ℕ) (hQQ : Q ⊆ Qbig)
    (hQ : ∀ p ∈ Q, p.Prime) (hh : ∀ p ∈ Qbig, 0 ≤ q34 g p) (z : ℕ) (hz : 1 ≤ z)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∏ p ∈ Q, (1 + q34 g p) - (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + q34 g p * (p : ℝ) ^ ε)
      ≤ q8 g (q2 Qbig z) := by
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hnn : ∀ S ∈ Q.powerset, 0 ≤ ∏ p ∈ S, q34 g p := fun S hS =>
    prod_nonneg fun p hp => hh p (hQQ (mem_powerset.mp hS hp))
  rw [prod_one_add, prod_one_add]
  rw [← sum_filter_add_sum_filter_not Q.powerset (fun S => ∏ p ∈ S, p < z)]
  have h1 : ∑ S ∈ Q.powerset with ∏ p ∈ S, p < z, ∏ p ∈ S, q34 g p
      ≤ q8 g (q2 Qbig z) := by
    unfold q8
    apply sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      simp only [q2, mem_filter, mem_powerset]
      exact ⟨hS.1.trans hQQ, hS.2⟩
    · intro S hS _
      simp only [q2, mem_filter, mem_powerset] at hS
      exact prod_nonneg fun p hp => hh p (hS.1 hp)
  have h2 : ∑ S ∈ Q.powerset with ¬ ∏ p ∈ S, p < z, ∏ p ∈ S, q34 g p
      ≤ (z : ℝ) ^ (-ε) * ∑ S ∈ Q.powerset, ∏ p ∈ S, q34 g p * (p : ℝ) ^ ε := by
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S : Finset ℕ => ¬ ∏ p ∈ S, p < z) Q.powerset) ?_).trans' ?_
    · intro S hS _
      have := hnn S hS
      rw [prod_mul_distrib]
      exact mul_nonneg (Real.rpow_nonneg hz0.le _)
        (mul_nonneg this (prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _))
    · refine sum_le_sum fun S hS => ?_
      simp only [mem_filter, not_lt] at hS
      have hpos := hnn S hS.1
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
      have hge : (z : ℝ) ^ ε ≤ (∏ p ∈ S, (p : ℝ)) ^ ε := by
        apply Real.rpow_le_rpow hz0.le _ hε
        have := hS.2
        rw [← Nat.cast_prod]; exact_mod_cast this
      have hzz : (z : ℝ) ^ (-ε) * (z : ℝ) ^ ε = 1 := by
        rw [Real.rpow_neg hz0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hz0 ε).ne']
      have : 1 ≤ (z : ℝ) ^ (-ε) * (∏ p ∈ S, (p : ℝ)) ^ ε := by
        rw [← hzz]
        exact mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hz0.le _)
      nlinarith
  linarith

/-- Weierstrass product inequality: `Π (1 - a i) ≥ 1 - Σ a i` for `0 ≤ a i ≤ 1`. -/
theorem q57 (s : Finset ℕ) (a : ℕ → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have a0 := h0 j (mem_insert_self j s); have a1 := h1 j (mem_insert_self j s)
    have hP : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg fun i hi => by linarith [h1 i (mem_insert_of_mem hi)]
    have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    nlinarith

theorem q40 (N : ℕ) (hN : 2 ≤ N) :
    ∑ n ∈ Icc 3 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 2 - 1 / N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
        (by positivity)]
      nlinarith
    linarith

/-- `Π_{p ∣ d, p > 2} (1 - 1/p) · Π_{p ∣ d, p > 2} (1 + 1/p) ≥ 1/2`. -/
theorem q41 (d : ℕ) (hd : 0 < d) :
    1 / 2 ≤ (∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ))) * q1 d := by
  unfold q1
  set T := d.primeFactors.filter (fun p => 2 < p)
  rw [← prod_mul_distrib]
  have e : ∀ p ∈ T, (1 - 1 / (p : ℝ)) * (1 + 1 / p) = 1 - 1 / (p : ℝ) ^ 2 := by
    intro p _; ring
  rw [prod_congr rfl e]
  have hT : ∀ p ∈ T, 3 ≤ p := fun p hp => (mem_filter.mp hp).2
  refine le_trans ?_ (q57 T _ (fun p _ => by positivity) (fun p hp => by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hT p hp
    rw [div_le_one (by positivity)]; nlinarith))
  have hsub : T ⊆ Icc 3 d := fun p hp => by
    have h1 := hT p hp
    have h2 : p ≤ d := Nat.le_of_dvd hd (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1)
    exact mem_Icc.mpr ⟨h1, h2⟩
  have hle : ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ∑ n ∈ Icc 3 d, (1 : ℝ) / (n : ℝ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  rcases lt_or_ge d 2 with h | h
  · have : T = ∅ := by
      ext p; simp only [notMem_empty, iff_false]; intro hp
      have := hsub hp; simp at this; omega
    simp [this]; norm_num
  · have := q40 d h
    have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    linarith

theorem q71 (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    q34 (fun p => (q7 d p : ℝ) / p) p
      = (q7 d p : ℝ) / ((p : ℝ) - q7 d p) := by
  have hlt : (q7 d p : ℝ) < p := by exact_mod_cast q23 hd hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold q34
  have : (p : ℝ) - q7 d p ≠ 0 := by linarith
  field_simp

theorem q42 (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    0 ≤ q34 (fun p => (q7 d p : ℝ) / p) p := by
  rw [q71 d hd hp]
  have hlt : (q7 d p : ℝ) < p := by exact_mod_cast q23 hd hp
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

theorem q79 (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    q34 (fun p => (q7 d p : ℝ) / p) p ≤ 6 / p := by
  rw [q71 d hd hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold q7
  split_ifs with h
  · push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · have h2 : p ≠ 2 := by rintro rfl; exact h (even_iff_two_dvd.mp hd)
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

theorem q53 (d : ℕ) {p : ℕ} (hd : Even d) (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ ^ 2 * (if p ∣ d then 1 - 1 / (p : ℝ) else 1)
      ≤ 1 + q34 (fun p => (q7 d p : ℝ) / p) p := by
  rw [q71 d hd hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have e : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  rw [e, inv_div]
  unfold q7
  split_ifs with h
  · push_cast
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_pow, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; nlinarith
  · have h2 : p ≠ 2 := by rintro rfl; exact h (even_iff_two_dvd.mp hd)
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by have := hp.two_le; omega)
    push_cast
    rw [mul_one, div_pow, div_le_iff₀ (by nlinarith)]
    have : (p : ℝ) - 2 ≠ 0 := by linarith
    rw [show (1 : ℝ) + 2 / ((p : ℝ) - 2) = p / ((p : ℝ) - 2) by field_simp; ring]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith

/-- Rankin step for the prime-pair sieve: with `Y ≤ z^{1/37}`, `G_d(z) ≥ ½ Π_{p ≤ Y} (1 + h(p))`. -/
theorem q68 (d z Y : ℕ) (hd : Even d) (hY3 : 3 ≤ Y) (hYz : Y < z)
    (hlYup : Real.log Y ≤ Real.log z / 37)
    (hM1 : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4) :
    (1 / 2) * ∏ p ∈ Nat.primesLE Y, (1 + q34 (fun p => (q7 d p : ℝ) / p) p)
      ≤ q50 d z := by
  set g : ℕ → ℝ := fun p => (q7 d p : ℝ) / p
  have hYR : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)

  set Q := Nat.primesLE Y
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  have hQQ : Q ⊆ Nat.primesBelow z := fun p hp => by
    have := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesBelow.mpr ⟨by omega, this.2⟩
  set ε : ℝ := 1 / Real.log Y
  have hε : 0 ≤ ε := by positivity
  have hrank := q61 g Q (Nat.primesBelow z) hQQ hQp
    (fun p hp => q42 d hd (Nat.mem_primesBelow.mp hp).2) z (by omega) hε
  change _ ≤ q50 d z at hrank
  set H : ℕ → ℝ := fun p => q34 g p
  have hH0 : ∀ p ∈ Q, 0 ≤ H p := fun p hp => q42 d hd (hQp p hp)
  -- the Rankin tail
  have hpe : ∀ p ∈ Q, (p : ℝ) ^ ε - 1 ≤ 2 * (Real.log p / Real.log Y) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
    have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlpY : Real.log p ≤ Real.log Y :=
      Real.log_le_log (by linarith) (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
    have ht : |Real.log p * ε| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      simp only [ε]; rw [mul_one_div, div_le_one hlY]; exact hlpY
    rw [Real.rpow_def_of_pos (by linarith)]
    have := (abs_le.mp (Real.abs_exp_sub_one_le ht)).2
    rw [abs_of_nonneg (by positivity)] at this
    have e : Real.log p * ε = Real.log p / Real.log Y := by simp only [ε]; ring
    rw [← e]; exact this
  have hsumtail : ∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1) ≤ 36 := by
    calc ∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1)
        ≤ ∑ p ∈ Q, (6 / (p : ℝ)) * (2 * (Real.log p / Real.log Y)) := by
          refine sum_le_sum fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
          have : (0 : ℝ) ≤ (p : ℝ) ^ ε - 1 := by
            have := Real.one_le_rpow hp1 hε; linarith
          exact mul_le_mul (q79 d hd (hQp p hp)) (hpe p hp) this (by positivity)
      _ = (12 / Real.log Y) * ∑ p ∈ Q, Real.log p / p := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      _ ≤ (12 / Real.log Y) * (Real.log Y + Real.log 4) :=
          mul_le_mul_of_nonneg_left (hM1 Y) (by positivity)
      _ ≤ 36 := by
          have h4 : Real.log 4 ≤ 2 * Real.log Y := by
            have : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            have : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) (by linarith)
            linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hlY]; nlinarith
  have hprod_tail : ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
      ≤ (∏ p ∈ Q, (1 + H p)) * Real.exp 36 := by
    calc ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
        ≤ ∏ p ∈ Q, ((1 + H p) * Real.exp (H p * ((p : ℝ) ^ ε - 1))) := by
          refine prod_le_prod (fun p hp => by
            have := hH0 p hp; positivity) fun p hp => ?_
          have h0 := hH0 p hp
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
          have hb : 1 ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp1 hε
          have := Real.add_one_le_exp (H p * ((p : ℝ) ^ ε - 1))
          nlinarith [mul_nonneg h0 (by linarith : (0:ℝ) ≤ (p : ℝ) ^ ε - 1)]
      _ = (∏ p ∈ Q, (1 + H p)) * Real.exp (∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1)) := by
          rw [prod_mul_distrib, Real.exp_sum]
      _ ≤ (∏ p ∈ Q, (1 + H p)) * Real.exp 36 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsumtail)
            (prod_nonneg fun p hp => by have := hH0 p hp; linarith)
  have hzeps : (z : ℝ) ^ (-ε) ≤ Real.exp (-37) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    simp only [ε]
    rw [mul_neg, mul_one_div, neg_le_neg_iff, le_div_iff₀ hlY]; linarith
  have hP0 : 0 ≤ ∏ p ∈ Q, (1 + H p) := prod_nonneg fun p hp => by have := hH0 p hp; linarith
  have hhalf : (1 / 2) * ∏ p ∈ Q, (1 + H p) ≤ q50 d z := by
    have he : Real.exp (-37) * Real.exp 36 ≤ 1 / 2 := by
      rw [← Real.exp_add]; norm_num
      have := Real.exp_one_gt_d9
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
    have ht : (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
        ≤ (1 / 2) * ∏ p ∈ Q, (1 + H p) := by
      calc (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
          ≤ Real.exp (-37) * ((∏ p ∈ Q, (1 + H p)) * Real.exp 36) :=
            mul_le_mul hzeps hprod_tail (prod_nonneg fun p hp => by
              have := hH0 p hp; positivity) (Real.exp_pos _).le
        _ = (Real.exp (-37) * Real.exp 36) * ∏ p ∈ Q, (1 + H p) := by ring
        _ ≤ (1 / 2) * ∏ p ∈ Q, (1 + H p) := mul_le_mul_of_nonneg_right he hP0
    linarith
  exact hhalf

/-- Euler-product lower bound: `Π_{p ≤ Y} (1 + h(p)) ≥ (Π_{p ≤ Y} (1 - 1/p))⁻² Π_{p ∣ d} (1 - 1/p)`. -/
theorem q76 (d Y : ℕ) (hd0 : 0 < d) (hd : Even d) :
    ((∏ p ∈ Nat.primesLE Y, (1 - 1 / (p : ℝ)))⁻¹) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ Nat.primesLE Y, (1 + q34 (fun p => (q7 d p : ℝ) / p) p) := by
  set Q := Nat.primesLE Y
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  set H : ℕ → ℝ := fun p => q34 (fun p => (q7 d p : ℝ) / p) p

  -- Mertens lower bound for the Euler product
  have hE : ((∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹) ^ 2 * ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      ≤ ∏ p ∈ Q, (1 + H p) := by
    have hf : ∀ p ∈ Q, 0 ≤ 1 - 1 / (p : ℝ) := fun p hp => by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
    have step1 : ∏ p ∈ Q, ((1 - 1 / (p : ℝ))⁻¹ ^ 2 * (if p ∣ d then 1 - 1 / (p : ℝ) else 1))
        ≤ ∏ p ∈ Q, (1 + H p) :=
      prod_le_prod (fun p hp => by
        have := hf p hp
        split_ifs <;> positivity) fun p hp => q53 d hd (hQp p hp)
    rw [prod_mul_distrib, prod_pow, prod_inv_distrib] at step1
    refine le_trans ?_ step1
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← prod_filter]
    have hsub : Q.filter (fun p => p ∣ d) ⊆ d.primeFactors := fun p hp => by
      simp only [mem_filter] at hp
      exact Nat.mem_primeFactors.mpr ⟨hQp p hp.1, hp.2, hd0.ne'⟩
    rw [← prod_sdiff hsub]
    have h0 : 0 ≤ ∏ p ∈ Q.filter (fun p => p ∣ d), (1 - 1 / (p : ℝ)) :=
      prod_nonneg fun p hp => hf p (mem_filter.mp hp).1
    have h1 : ∏ p ∈ d.primeFactors \ Q.filter (fun p => p ∣ d), (1 - 1 / (p : ℝ)) ≤ 1 := by
      refine prod_le_one (fun p hp => ?_) (fun p hp => ?_)
      · have hp' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
        have : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
        rw [sub_nonneg, div_le_one (by linarith)]; exact this
      · have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
    nlinarith
  exact hE

/-- **Discharging `q28` from Mertens' theorems.** The inputs are Mertens' first
theorem (upper half) and the upper half of Mertens' product theorem, in exactly the form proved
in `OMALib.Mertens` (`sum_log_div_le_nat`, `prod_one_sub_inv_bounds`). -/
theorem q31 {M : ℝ} (hM : 0 < M)
    (hM1 : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4)
    (hM3 : ∀ N : ℕ, 2 ≤ N → ∏ p ∈ Nat.primesLE N, (1 - 1 / (p : ℝ)) ≤ M / Real.log N) :
    q28 (min (1 / 2700) (1 / (43808 * M ^ 2))) := by
  intro d hd0 hd z hz
  set g : ℕ → ℝ := fun p => (q7 d p : ℝ) / p
  have hgQ0 : ∀ p ∈ Nat.primesBelow z, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast q39 d p)
      (by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.pos)
  have hgQ1 : ∀ p ∈ Nat.primesBelow z, g p < 1 := fun p hp => by
    have hp' := (Nat.mem_primesBelow.mp hp).2
    simp only [g]; rw [div_lt_one (by exact_mod_cast hp'.pos)]; exact_mod_cast q23 hd hp'
  have hG1 : 1 ≤ q50 d z :=
    q16 hgQ0 hgQ1 q14 (q17 hz)
  have hPP := q3 d
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hl2 := Real.log_two_lt_d9
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmin1 : min (1 / 2700) (1 / (43808 * M ^ 2)) ≤ 1 / 2700 := min_le_left _ _
  have hmin2 : min (1 / 2700) (1 / (43808 * M ^ 2)) ≤ 1 / (43808 * M ^ 2) := min_le_right _ _
  have hmin0 : 0 < min (1 / 2700) (1 / (43808 * M ^ 2)) := lt_min (by norm_num) (by positivity)
  set c := min (1 / 2700) (1 / (43808 * M ^ 2))
  have hGP : 1 ≤ q50 d z * q1 d := by nlinarith
  by_cases hbig : 74 * Real.log 2 ≤ Real.log z
  swap
  · push_neg at hbig
    have : Real.log z ^ 2 ≤ 2700 := by nlinarith
    calc c * Real.log z ^ 2 ≤ (1 / 2700) * 2700 := by
          apply mul_le_mul hmin1 this (sq_nonneg _) (by norm_num)
      _ = 1 := by norm_num
      _ ≤ _ := hGP
  -- large z
  set y : ℝ := (z : ℝ) ^ ((1 : ℝ) / 37) with hydef
  have hz0 : (0 : ℝ) ≤ z := Nat.cast_nonneg z
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by linarith) _
  have hlogy : Real.log y = Real.log z / 37 := by
    rw [hydef, Real.log_rpow (by linarith)]; ring
  have hy4 : Real.log 4 ≤ Real.log y := by
    rw [hlogy, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hy4' : 4 ≤ y := by
    have := Real.exp_le_exp.mpr hy4
    rwa [Real.exp_log (by norm_num), Real.exp_log hy0] at this
  set Y := ⌊y⌋₊
  have hYle : (Y : ℝ) ≤ y := Nat.floor_le hy0.le
  have hYgt : y < Y + 1 := Nat.lt_floor_add_one y
  have hY3 : 3 ≤ Y := by
    have : (3 : ℝ) < Y := by linarith
    exact_mod_cast this.le
  have hYR : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlYup : Real.log Y ≤ Real.log z / 37 := by
    rw [← hlogy]; exact Real.log_le_log (by linarith) hYle
  have hlYlo : Real.log z / 74 ≤ Real.log Y := by
    have h1 : Real.log (y / 2) ≤ Real.log Y := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_div hy0.ne' (by norm_num), hlogy] at h1
    linarith
  have hYz : Y < z := by
    have h1 : Real.log Y < Real.log z := by linarith
    have := (Real.log_lt_log_iff (by linarith) (by linarith)).mp h1
    exact_mod_cast this
  set Q := Nat.primesLE Y
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp hp).2
  set H : ℕ → ℝ := fun p => q34 g p
  have hhalf := q68 d z Y hd hY3 hYz hlYup hM1
  have hE := q76 d Y hd0 hd
  have hM3Y := hM3 Y (by omega)
  have hQpos : 0 < ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := prod_pos fun p hp => by
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hinv : Real.log Y / M ≤ (∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hQpos, inv_div]; exact hM3Y
  -- the factor at the primes dividing d
  have h2d : 2 ∈ d.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, even_iff_two_dvd.mp hd, hd0.ne'⟩
  have hsplit2 : ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
      = (1 / 2) * ∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ)) := by
    have : d.primeFactors.filter (fun p => 2 < p) = d.primeFactors.erase 2 := by
      ext p; simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, by have := (Nat.prime_of_mem_primeFactors h2).two_le; omega⟩
    rw [this, ← mul_prod_erase _ _ h2d]; norm_num
  have hodd := q41 d hd0
  have hD : 1 / 4 ≤ (∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))) * q1 d := by
    rw [hsplit2]
    have : 1 / 2 * (∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ))) * q1 d
        = 1 / 2 * ((∏ p ∈ d.primeFactors with 2 < p, (1 - 1 / (p : ℝ))) * q1 d) := by
      ring
    linarith
  -- assemble
  have hY2 : (Real.log z / 74) ^ 2 / M ^ 2 ≤ ((∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹) ^ 2 := by
    have : Real.log z / 74 / M ≤ (∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹ :=
      le_trans (div_le_div_of_nonneg_right hlYlo hM.le) hinv
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) this 2
  have hDpos : 0 ≤ ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hfinal : (Real.log z / 74) ^ 2 / M ^ 2 * (1 / 8) ≤ q50 d z * q1 d := by
    set A := (Real.log z / 74) ^ 2 / M ^ 2
    set P := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ))
    set E := ∏ p ∈ Q, (1 + H p)
    set PP := q1 d
    have hA0 : 0 ≤ A := by positivity
    have hPP0 : 0 ≤ PP := by linarith
    have a1 : A * P ≤ E := le_trans (mul_le_mul_of_nonneg_right hY2 hDpos) hE
    have a2 : A * (1 / 4) ≤ A * (P * PP) := mul_le_mul_of_nonneg_left hD hA0
    have a3 : A * P * PP ≤ E * PP := mul_le_mul_of_nonneg_right a1 hPP0
    have a4 : 1 / 2 * E * PP ≤ q50 d z * PP := mul_le_mul_of_nonneg_right hhalf hPP0
    have e1 : A * P * PP = A * (P * PP) := by ring
    have e2 : 1 / 2 * E * PP = 1 / 2 * (E * PP) := by ring
    linarith
  have hc : c * Real.log z ^ 2 ≤ (Real.log z / 74) ^ 2 / M ^ 2 * (1 / 8) := by
    have : (Real.log z / 74) ^ 2 / M ^ 2 * (1 / 8) = (1 / (43808 * M ^ 2)) * Real.log z ^ 2 := by
      field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hmin2 (sq_nonneg _)
  linarith

end OMALib.Sieve


/-!
Unconditional prime-pair bound: `Sieve.lean` combined with `Mertens.lean`.

This file is meant to be appended after the contents of `Mertens.lean` (namespace
`OMALib.Mertens`) and `Sieve.lean` (namespace `OMALib.Sieve`); it uses
`OMALib.Mertens.sum_log_div_le_nat` and `OMALib.Mertens.prod_one_sub_inv_bounds` to discharge
the Mertens-type hypothesis `OMALib.Sieve.q28`.
-/

open scoped Classical
open Finset

namespace OMALib.Sieve

/-- The Mertens-type input `q28 c` holds for an explicit absolute `c > 0`. -/
theorem q47 : ∃ c : ℝ, 0 < c ∧ q28 c := by
  set M := Real.exp OMALib.Mertens.mertens2Const
  have hM : 0 < M := Real.exp_pos _
  refine ⟨min (1 / 2700) (1 / (43808 * M ^ 2)), lt_min (by norm_num) (by positivity),
    q31 hM OMALib.Mertens.sum_log_div_le_nat ?_⟩
  intro N hN
  have h := (OMALib.Mertens.prod_one_sub_inv_bounds (N : ℝ) (by exact_mod_cast hN)).2
  rwa [Nat.floor_natCast] at h

/-- **Upper bound for prime pairs with a given difference, unconditional (Romanoff-ready).**
There is an absolute `C > 0` such that for every even `d > 0` and every `x ≥ 2`,
`#{p ≤ x : p and p + d prime} ≤ C · x / log² x · Π_{p ∣ d, p > 2} (1 + 1/p)`. -/
theorem q13' :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 0 < d → Even d → ∀ x : ℕ, 2 ≤ x →
      (((range (x + 1)).filter (fun p => p.Prime ∧ (p + d).Prime)).card : ℝ)
        ≤ C * ((x : ℝ) / Real.log x ^ 2) * q1 d := by
  obtain ⟨c, hc, hG⟩ := q47
  exact q13 hc hG

end OMALib.Sieve
end

section
namespace SmallPrimes

open Finset OMALib.Sieve
open scoped BigOperators

lemma weight_mul (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    q1 (k*d) ≤ q1 k * q1 d := by
  let pf (n : ℕ) := n.primeFactors.filter (2 < ·)
  let g (p : ℕ) : ℝ := 1+1/(p:ℝ)
  have hg (p : ℕ) : 1 ≤ g p := by dsimp [g]; linarith [show (0:ℝ) ≤ 1/p by positivity]
  change ∏ p ∈ pf (k*d), g p ≤ (∏ p ∈ pf k, g p)*(∏ p ∈ pf d, g p)
  have sub : pf (k*d) ⊆ pf k ∪ pf d := by
    intro p hp
    obtain ⟨hp',h2⟩ := mem_filter.mp hp
    obtain ⟨pr,dvd,_⟩ := Nat.mem_primeFactors.mp hp'
    rcases pr.dvd_mul.mp dvd with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,h,hk.ne'⟩,h2⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pr,h,hd.ne'⟩,h2⟩)
  refine (Finset.prod_le_prod_of_subset_of_one_le sub (fun p _ => zero_le_one.trans (hg p))
    (fun p _ _ => hg p)).trans ?_
  rw [← Finset.prod_union_inter]
  exact le_mul_of_one_le_right (Finset.prod_nonneg fun p _ => zero_le_one.trans (hg p))
    (Finset.one_le_prod fun p _ => hg p)

private lemma q77 (k : ℕ) (hk : k ≠ 0) :
    q1 k ≤ ∑ a ∈ k.divisors, 1/(a:ℝ) := by
  let S := k.primeFactors.filter (2 < ·)
  let f (T : Finset ℕ) := ∏ p ∈ T, p
  have divs : S.powerset.image f ⊆ k.divisors := by
    intro a ha
    obtain ⟨T,hT,rfl⟩ := mem_image.mp ha
    exact Nat.mem_divisors.mpr ⟨(Finset.prod_dvd_prod_of_subset _ _ _
      ((mem_powerset.mp hT).trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd k),hk⟩
  have primes (T : Finset ℕ) (hT : T ∈ S.powerset) : (f T).primeFactors = T :=
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors
      (mem_filter.mp (mem_powerset.mp hT hp)).1)
  change (∏ p ∈ S, (1+1/(p:ℝ))) ≤ _
  rw [Finset.prod_one_add]
  calc _ = ∑ a ∈ S.powerset.image f, 1/(a:ℝ) := by
         rw [sum_image (fun T hT U hU he => (primes T hT).symm.trans ((congrArg Nat.primeFactors he).trans (primes U hU)))]
         apply sum_congr rfl
         intro T _
         simp only [f,one_div,Nat.cast_prod,prod_inv_distrib]
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg divs (fun _ _ _ => by positivity)

lemma mean_weight : ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ,
    ∑ k ∈ Ioc 0 K, q1 k ≤ B*K := by
  let Z := ∑' a : ℕ, 1/(a:ℝ)^2
  have hZ : Summable fun a : ℕ => 1/(a:ℝ)^2 := Real.summable_one_div_nat_pow.mpr (by decide)
  have hZ0 : 0 ≤ Z := tsum_nonneg fun a => by positivity
  refine ⟨Z+1,by linarith,?_⟩
  intro K
  have hrow (k : ℕ) (hk : k ∈ Ioc 0 K) :
      q1 k ≤ ∑ a ∈ Ioc 0 K, (if a ∣ k then 1/(a:ℝ) else 0) := by
    rw [← sum_filter]
    apply (q77 k (ne_of_gt (mem_Ioc.mp hk).1)).trans
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors ha,
        (Nat.divisor_le ha).trans (mem_Ioc.mp hk).2⟩,Nat.dvd_of_mem_divisors ha⟩
    · intro a _ _; positivity
  apply (sum_le_sum hrow).trans
  rw [sum_comm]
  calc _ ≤ ∑ a ∈ Ioc 0 K, (K:ℝ)*(1/(a:ℝ)^2) := by
         apply sum_le_sum
         intro a ha
         rw [← sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
         have ha0 : (0:ℝ) < a := by exact_mod_cast (mem_Ioc.mp ha).1
         calc _ ≤ ((K:ℝ)/a)*(1/(a:ℝ)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_div_le) (by positivity)
              _ = _ := by ring
       _ ≤ (Z+1)*K := by
         rw [← mul_sum]
         have h := hZ.sum_le_tsum (Ioc 0 K) (fun a _ => by positivity)
         nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg K)]

end SmallPrimes
end

section
namespace Freq971
open Finset
def pool (x : ℕ) := (Nat.primesLE x).erase 2
def run (x h : ℕ) := (pool x).filter fun p => p+h∈pool x
def box (x d : ℕ) := ((pool x) ×ˢ (pool x)).filter fun v => v.1<v.2 ∧ v.1%d=v.2%d
def cell (P : Finset ℕ) (d a : ℕ) := P.filter fun p => p%d=a

lemma q84 (x d K : ℕ) (hd : 0<d) (hK : x/d ≤ K) :
    ∑ k∈Ioc 0 K,(run x (k*d)).card = (box x d).card := by
  rw [←card_sigma]
  apply card_bij (fun z _ => (z.2,z.2+z.1*d))
  · rintro ⟨k,p⟩ h
    obtain ⟨hk,hp⟩ := mem_sigma.mp h
    obtain ⟨hp,hq⟩ := mem_filter.mp hp
    have hpos := Nat.mul_pos (mem_Ioc.mp hk).1 hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,by change p<p+k*d; exact Nat.lt_add_of_pos_right (show 0<k*d from hpos),by simp⟩
  · rintro ⟨k,p⟩ _ ⟨l,q⟩ _ eq
    obtain ⟨rfl,H⟩ := Prod.mk.inj eq
    have E : k=l := Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel H)
    subst l; rfl
  · rintro ⟨p,q⟩ h
    obtain ⟨hpq,hlt,heq⟩ := mem_filter.mp h
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨k,hk⟩ := (show p ≡ q [MOD d] from heq).dvd'
    change q-p=d*k at hk
    change p<q at hlt
    have eq : p+k*d=q := by rw [Nat.mul_comm k,←hk]; omega
    have hp0 : 0<k := by by_contra! H; simp [show k=0 by omega] at eq; omega
    have hqx := (Nat.mem_primesLE.mp (mem_of_mem_erase hq)).1
    have hle : k ≤ K := ((Nat.le_div_iff_mul_le hd).mpr (by omega : k*d ≤ x)).trans hK
    exact ⟨⟨k,p⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hp0,hle⟩,mem_filter.mpr ⟨hp,eq ▸ hq⟩⟩,Prod.ext rfl eq⟩

lemma q85 {x d : ℕ} (hd : 0<d) : ∑ a∈range d,(cell (pool x) d a).card^2 ≤
    2*(box x d).card+(pool x).card := by
  classical
  let P := pool x
  let U := ((range d).sigma fun a => cell P d a ×ˢ cell P d a)
  have hU : U.card=∑ a∈range d,(cell P d a).card^2 := by simp [U,card_sigma,pow_two]
  let D := P.image fun p => (p,p)
  let A := box x d
  have h : U.image (fun z => z.2) ⊆ A ∪ A.image Prod.swap ∪ D := by
    rintro _ hm
    obtain ⟨⟨a,p,q⟩,hz,rfl⟩ := mem_image.mp hm
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_sigma.mp hz).2
    obtain ⟨hp,ep⟩ := mem_filter.mp hp
    obtain ⟨hq,eq⟩ := mem_filter.mp hq
    rcases lt_trichotomy p q with lt|rfl|lt
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨hp,hq⟩,lt,ep.trans eq.symm⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨_,hp,rfl⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(q,p),mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,lt,eq.trans ep.symm⟩,rfl⟩))
  have hi : Set.InjOn (fun z : (_ : ℕ) × (ℕ×ℕ) => z.2) (U:Set _) := by
    rintro ⟨a,v⟩ hv ⟨b,w⟩ hw rfl
    have h1 := (mem_filter.mp (mem_product.mp (mem_sigma.mp hv).2).1).2
    have h2 := (mem_filter.mp (mem_product.mp (mem_sigma.mp hw).2).1).2
    change v.1%d=a at h1
    change v.1%d=b at h2
    subst a; subst b; rfl
  have h1 := card_le_card h
  rw [card_image_of_injOn hi,hU] at h1
  have h2 := card_union_le (A ∪ A.image Prod.swap) D
  have h3 := card_union_le A (A.image Prod.swap)
  have h4 : (A.image Prod.swap).card ≤ A.card := card_image_le
  have h5 : D.card ≤ P.card := card_image_le
  change (∑ a∈range d,(cell P d a).card^2) ≤ 2*A.card+P.card
  omega

lemma lower (x d K m : ℕ) (hd : 0<d) (hK : x/d ≤ K) (hm : d ≤ 2*m)
    (hP : 4*m ≤ (pool x).card) : (pool x).card^2 ≤ 8*m*∑ k∈Ioc 0 K,(run x (k*d)).card := by
  rw [q84 x d K hd hK]
  let P := pool x
  have H := sq_sum_le_card_mul_sum_sq (s:=range d) (f:=fun a => (cell P d a).card)
  have hsum : ∑ a∈range d,(cell P d a).card=P.card := by
    unfold cell; rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (fun a _ => mem_range.mpr (Nat.mod_lt a hd))]
  rw [hsum,card_range] at H
  have H' := (Nat.mul_le_mul_left d (q85 (x:=x) hd)).trans (Nat.mul_le_mul_right _ hm)
  change P.card^2 ≤ 8*m*(box x d).card
  change 4*m ≤ P.card at hP
  nlinarith only [H,H',Nat.mul_le_mul_right P.card hP]

lemma upper (x d : ℕ) (hd : 0<d) (y : ℝ) (hxy : (x:ℝ) ≤ y) :
    (box x d).card ≤ ∑ a∈((range d).filter fun a => a.Coprime d),
        (cell (Nat.primesLE ⌊y⌋₊) d a).card*((cell (Nat.primesLE ⌊y⌋₊) d a).card-1) := by
  classical
  let S := (range d).filter fun a => a.Coprime d
  let C := cell (Nat.primesLE ⌊y⌋₊) d
  have E (a : ℕ) : (C a).offDiag.card=(C a).card*((C a).card-1) := by rw [offDiag_card,Nat.mul_sub_one]
  change _ ≤ ∑ a∈S,(C a).card*((C a).card-1)
  simp_rw [← E]
  rw [←card_sigma]
  apply card_le_card_of_injOn (fun v => (⟨v.1%d,v⟩ : (_ : ℕ) × (ℕ×ℕ)))
  · rintro ⟨p,q⟩ hv
    obtain ⟨hm,hlt,hres⟩ := mem_filter.mp hv
    obtain ⟨hp,hq⟩ := mem_product.mp hm
    obtain ⟨hpN,hpr⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
    obtain ⟨hqN,hqr⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hq)
    change p<q at hlt
    have hcop : p.Coprime d := hpr.coprime_iff_not_dvd.mpr (by
      intro hpd
      have he := (show p ≡ q [MOD d] from hres).of_dvd hpd
      have hdiv : p∣q := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using he.symm)
      exact hlt.ne ((Nat.prime_dvd_prime_iff_eq hpr hqr).mp hdiv))
    have hmod : (p%d).Coprime d := by change Nat.gcd (p%d) d=1; rw [←Nat.gcd_rec]; exact hcop.symm
    have hfloor := Nat.le_floor hxy
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd),hmod⟩,mem_offDiag.mpr
      ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpN.trans hfloor,hpr⟩,rfl⟩,
       mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqN.trans hfloor,hqr⟩,hres.symm⟩,hlt.ne⟩⟩
  · exact fun _ _ _ _ h => congrArg Sigma.snd h
end Freq971
end

section
namespace Freq971
open Finset OMALib.Sieve Real
noncomputable def W (c : ℝ) (n : ℕ) := ∏ p∈n.primeFactors, (1+c/(p:ℝ))

theorem q90 (c : ℝ) (hc : 0 ≤ c) : ∃ B>0, ∀ D : ℕ,
    ∑ n∈Ioc 0 D,W c n ≤ B*D := by
  let Z := ∑' a : ℕ, 1/(a:ℝ)^2
  have hz : Summable fun a : ℕ => 1/(a:ℝ)^2 := Real.summable_one_div_nat_pow.mpr (by decide)
  refine ⟨exp (c*Z),exp_pos _,?_⟩
  intro D
  let Q := Nat.primesLE D
  let m (T : Finset ℕ) := ∏ p∈T,p
  let v (T : Finset ℕ) := ∏ p∈T, c/(p:ℝ)
  have hv (T : Finset ℕ) : 0 ≤ v T := prod_nonneg (fun _ _ => by positivity)
  have lo (n : ℕ) (hn : n∈Ioc 0 D) :
      W c n ≤ ∑ T∈Q.powerset, if m T∣n then v T else 0 := by
    rw [←sum_filter,W,prod_one_add]
    apply sum_le_sum_of_subset_of_nonneg
    · intro T hT
      have ht := mem_powerset.mp hT
      exact mem_filter.mpr ⟨mem_powerset.mpr (ht.trans (fun p hp => Nat.mem_primesLE.mpr
        ⟨(Nat.le_of_mem_primeFactors hp).trans (mem_Ioc.mp hn).2,Nat.prime_of_mem_primeFactors hp⟩)),
        (prod_dvd_prod_of_subset _ _ _ ht).trans (Nat.prod_primeFactors_dvd n)⟩
    · exact fun T _ _ => hv T
  apply (sum_le_sum lo).trans
  rw [sum_comm]
  have main (T : Finset ℕ) (hT : T∈Q.powerset) :
      (∑ n∈Ioc 0 D,if m T∣n then v T else 0) ≤ (D:ℝ)*∏ p∈T,c/(p:ℝ)^2 := by
    have hp (p : ℕ) (hp : p∈T) : p.Prime := (Nat.mem_primesLE.mp (mem_powerset.mp hT hp)).2
    rw [←sum_filter,sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]
    apply (mul_le_mul_of_nonneg_right (Nat.cast_div_le (m:=D) (n:=m T)) (hv T)).trans_eq
    change (D:ℝ)/((∏ p∈T,p:ℕ):ℝ)*(∏ p∈T,c/(p:ℝ)) = _
    rw [Nat.cast_prod,div_eq_mul_inv,mul_assoc,←prod_inv_distrib,←prod_mul_distrib]
    congr 1
    apply prod_congr rfl; intro p _
    ring
  apply (sum_le_sum main).trans
  rw [←mul_sum,←prod_one_add,mul_comm (exp _)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg D)
  have E := Real.prod_one_add_le_exp_sum Q (f:=fun p => c/(p:ℝ)^2) (fun p => by positivity)
  apply E.trans (exp_le_exp.mpr ?_)
  have h := hz.sum_le_tsum Q (fun a _ => by positivity)
  calc _ = c*∑ p∈Q,1/(p:ℝ)^2 := by rw [mul_sum]; apply sum_congr rfl; intro _ _; ring
       _ ≤ c*Z := mul_le_mul_of_nonneg_left h hc

lemma q73 (d : ℕ) : q1 d * (d:ℝ) ≤ W 5 d * d.totient := by
  have htot := congrArg (fun z : ℚ => (z:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at htot
  have htot' : (d.totient:ℝ) = d*∏ p∈d.primeFactors,(1-1/(p:ℝ)) := by simpa [one_div] using htot
  rw [htot',mul_left_comm,←mul_assoc,mul_comm (q1 _)]
  unfold W
  rw [mul_assoc,←prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change (∏ p∈d.primeFactors.filter (2<·), (1+1/(p:ℝ))) ≤ _
  apply (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (f:= fun p : ℕ => 1+1/(p:ℝ))
    (fun _ _ => by positivity) (fun p _ _ => by linarith [show 0 ≤ 1/(p:ℝ) by positivity])).trans
  apply prod_le_prod (fun _ _ => by positivity)
  intro p hp
  have hp2 : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  field_simp
  nlinarith
end Freq971
end

section
namespace Freq971
open Finset Real OMALib.Sieve
noncomputable abbrev w := q1
def good (D A : ℕ) := (Ioc 0 D).filter fun d => D/A < d ∧ d ≤ A*d.totient
noncomputable def count (x j d : ℕ) : ℝ := (run x (j*d)).card

lemma constants : ∃ B : ℝ, 1 ≤ B ∧
    (∀ K : ℕ, ∑ k∈Ioc 0 K,w k ≤ B*K) ∧ (∀ K : ℕ, ∑ k∈Ioc 0 K,W 5 k ≤ B*K) ∧
    ∀ (x j d : ℕ), 2 ≤ x → 0<j → 0<d → count x j d ≤ B*(x/(log x)^2)*w j*w d := by
  obtain ⟨B1,h1,H1⟩ := SmallPrimes.mean_weight
  obtain ⟨B2,h2,H2⟩ := q90 5 (by norm_num)
  obtain ⟨C,hC,H⟩ := q13'
  let B := 1+B1+B2+C
  have b1 : B1 ≤ B := by dsimp [B]; linarith
  have b2 : B2 ≤ B := by dsimp [B]; linarith
  have bC : C ≤ B := by dsimp [B]; linarith
  refine ⟨B,by dsimp [B]; linarith,fun K => (H1 K).trans (by gcongr),fun K => (H2 K).trans (by gcongr),?_⟩
  intro x j d hx hj hd
  have hB : 0≤B := hC.le.trans bC
  have hj' := zero_le_one.trans (q3 j)
  have hd' := zero_le_one.trans (q3 d)
  change ((run x (j*d)).card:ℝ) ≤ _
  by_cases hev : Even (j*d)
  · have hsub : run x (j*d) ⊆ (range (x+1)).filter (fun p => p.Prime ∧ (p+j*d).Prime) := by
      intro p hp
      obtain ⟨hp,hq⟩ := mem_filter.mp hp
      obtain ⟨hpx,hp⟩ := Nat.mem_primesLE.mp (mem_of_mem_erase hp)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,(Nat.mem_primesLE.mp (mem_of_mem_erase hq)).2⟩
    apply (Nat.cast_le (α:=ℝ)).mpr (card_le_card hsub) |>.trans
    apply (H _ (Nat.mul_pos hj hd) hev x hx).trans
    rw [mul_assoc (B*_)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right bC (by positivity)) (SmallPrimes.weight_mul d j hd hj)
      (zero_le_one.trans (q3 _)) (by positivity)
  · have hem : run x (j*d)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp; obtain ⟨hp,hq⟩ := mem_filter.mp hp
      have o (k : ℕ) (h : k∈pool x) := (Nat.mem_primesLE.mp (mem_of_mem_erase h)).2.odd_of_ne_two (ne_of_mem_erase h)
      have h1 := Nat.not_even_iff_odd.mpr (o p hp)
      have h2 := Nat.not_even_iff_odd.mpr (o _ hq)
      exact h2 (Nat.even_add.mpr ⟨fun h => (h1 h).elim,fun h => (hev h).elim⟩)
    rw [hem,card_empty,Nat.cast_zero]; positivity

lemma q83 {D A : ℕ} (ha : 0<A) {B : ℝ} (hB : 0≤B)
    (H1 : ∀ K : ℕ, ∑ k∈Ioc 0 K,w k ≤ B*K) (H2 : ∀ K : ℕ, ∑ k∈Ioc 0 K,W 5 k ≤ B*K) :
    ∑ d∈((Ioc 0 D) \ good D A),w d ≤ 2*B*D/A := by
  have ha' : (0:ℝ)<A := by exact_mod_cast ha
  let bad := (Ioc 0 D) \ good D A
  have hW (d : ℕ) : 0 ≤ W 5 d := prod_nonneg fun _ _ => by positivity
  have step (d : ℕ) (hd : d∈bad) :
      w d ≤ (if d ≤ D/A then w d else 0) + W 5 d/A := by
    split_ifs with h
    · linarith [div_nonneg (hW d) ha'.le]
    rw [zero_add,le_div_iff₀ ha']
    obtain ⟨hD,hnot⟩ := mem_sdiff.mp hd
    have hlt : A*d.totient < d := by
      by_contra! H; exact hnot (mem_filter.mpr ⟨hD,by omega,H⟩)
    have hphi : 0 < (d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (mem_Ioc.mp hD).1
    have hlt' : (A:ℝ)*d.totient ≤ d := by exact_mod_cast hlt.le
    apply (mul_le_mul_iff_left₀ hphi).mp
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hlt' (zero_le_one.trans (q3 d))).trans (q73 d)
  apply (sum_le_sum step).trans
  rw [sum_add_distrib,←sum_filter,←sum_div]
  have hsub : bad.filter (fun d => d ≤ D/A) ⊆ Ioc 0 (D/A) := fun d hd =>
    mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_sdiff.mp (mem_filter.mp hd).1).1).1,(mem_filter.mp hd).2⟩
  have h1 := (sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ => zero_le_one.trans (q3 d))).trans (H1 _)
  have h2 := (sum_le_sum_of_subset_of_nonneg (show bad⊆Ioc 0 D from sdiff_subset) (fun d _ _ => hW d)).trans (H2 _)
  have h1' := h1.trans (mul_le_mul_of_nonneg_left (Nat.cast_div_le (m:=D) (n:=A)) hB)
  exact (add_le_add h1' (div_le_div_of_nonneg_right h2 ha'.le)).trans_eq (by ring)

lemma q81 (D m : ℕ) (hm : 0 < m) (hP : 4*m ≤ (pool (m*D)).card) :
    ((pool (m*D)).card:ℝ)^2 ≤ 8*∑ j∈Ioc m (2*m), ∑ d∈Ioc 0 D,count (m*D) j d := by
  let S := Ioc m (2*m)
  have single (j : ℕ) (hj : j∈S) := lower (m*D) j D m (hm.trans (mem_Ioc.mp hj).1)
    (show m*D/j ≤ D by
      have q := Nat.div_mul_le_self (m*D) j
      have jpos := hm.trans (mem_Ioc.mp hj).1
      exact Nat.le_of_mul_le_mul_right (q.trans (Nat.mul_le_mul_right D (mem_Ioc.mp hj).1.le |>.trans_eq (Nat.mul_comm ..))) jpos) (mem_Ioc.mp hj).2 hP
  have H := sum_le_sum single
  rw [sum_const,nsmul_eq_mul,←mul_sum] at H
  have hcard : S.card=m := by simp [S]; omega
  rw [hcard] at H
  change m*(pool (m*D)).card^2 ≤ 8*m*_ at H
  rw [Nat.mul_comm 8 m,Nat.mul_assoc] at H
  have HH := Nat.le_of_mul_le_mul_left H hm
  unfold count
  norm_cast
  simpa only [S,Nat.mul_comm] using HH

lemma q86 {x m D A : ℕ} {B : ℝ} (hx : 2 ≤ x) (hm : 0 < m) (ha : 0<A) (hB : 1 ≤ B)
    (H1 : ∀ K : ℕ, ∑ k∈Ioc 0 K,w k ≤ B*K) (H2 : ∀ K : ℕ, ∑ k∈Ioc 0 K,W 5 k ≤ B*K)
    (HC : ∀ (x j d : ℕ), 2 ≤ x → 0<j → 0<d → count x j d ≤ B*(x/(log x)^2)*w j*w d) :
    ∑ j∈Ioc m (2*m), ∑ d∈((Ioc 0 D) \ good D A),count x j d ≤
      B*(x/(log x)^2)*(B*(2*m))*(2*B*D/A) := by
  let u := B*((x:ℝ)/(log x)^2)
  have hu : 0≤u := by dsimp [u]; positivity
  have Wbad := q83 (D:=D) ha (zero_le_one.trans hB) H1 H2
  have ha' : 0<(A:ℝ) := by exact_mod_cast ha
  have hb : 0 ≤ 2*B*(D:ℝ)/A := by positivity
  have Hrow (j : ℕ) (hj : j∈Ioc m (2*m)) :
      ∑ d∈((Ioc 0 D) \ good D A),count x j d ≤ u*w j*(2*B*D/A) := by
    apply (sum_le_sum (fun d hd => HC x j d hx (hm.trans (mem_Ioc.mp hj).1) (mem_Ioc.mp (mem_sdiff.mp hd).1).1)).trans
    rw [←mul_sum]; exact mul_le_mul_of_nonneg_left Wbad (mul_nonneg hu (zero_le_one.trans (q3 j)))
  apply (sum_le_sum Hrow).trans
  rw [←sum_mul,←mul_sum]
  have hj : ∑ j∈Ioc m (2*m),w j ≤ B*(2*m) := by
    apply (sum_le_sum_of_subset_of_nonneg (show Ioc m (2*m) ⊆ Ioc 0 (2*m) from Ioc_subset_Ioc_left hm.le)
      (fun j _ _ => zero_le_one.trans (q3 j))).trans
    simpa using H1 (2*m)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj hu) hb
end Freq971
end

section
namespace Freq971
open Finset Filter Real
-- Extract one modulus with a positive density of prime pairs after discarding
-- the very small moduli and the moduli with unusually small totient.
theorem select {m D A : ℕ} {B F : ℝ} (hm : 0 < m) (hD : 0 < D) (ha : 0<A) (hB : 1 ≤ B)
    (hF : 0<F) (hA : 4096*B^3 ≤ (A:ℝ))
    (H1 : ∀ K : ℕ, ∑ k∈Ioc 0 K,w k ≤ B*K) (H2 : ∀ K : ℕ, ∑ k∈Ioc 0 K,W 5 k ≤ B*K)
    (HC : ∀ (x j d : ℕ), 2 ≤ x → 0<j → 0<d → count x j d ≤ B*(x/(log x)^2)*w j*w d)
    (hx : 2 ≤ m*D) (hP : 4*m ≤ (pool (m*D)).card) (hπ : (m*D:ℕ)/log (m*D:ℕ) ≤ 4*(pool (m*D)).card)
    (hl : log (m*D:ℕ) ≤ (m:ℝ)*F) :
    ∃ d∈good D A, (D:ℝ)/(512*F^2) ≤ ∑ j∈Ioc m (2*m),count (m*D) j d := by
  let x := m*D
  let v := (x:ℝ)/log x
  have hx' : (1:ℝ)<x := by exact_mod_cast (show 1<x from hx)
  have hlog := log_pos hx'
  have hv : 0<v := div_pos (by linarith only [hx']) hlog
  have ha' : (0:ℝ)<A := by exact_mod_cast ha
  have hb := q86 (m:=m) (D:=D) hx hm ha hB H1 H2 HC
  change (∑ j∈Ioc m (2*m),∑ d∈(Ioc 0 D) \ good D A,count x j d) ≤ B*((x:ℝ)/(log x)^2)*(B*(2*m))*(2*B*D/A) at hb
  have norm : B*((x:ℝ)/(log x)^2)*(B*(2*m))*(2*B*D/A)=v^2*(4*B^3/A) := by
    dsimp [x,v]; push_cast; ring
  have coef : 4*B^3/(A:ℝ) ≤ 1/1024 := (div_le_iff₀ ha').mpr (by linarith)
  have hbad := hb.trans (norm ▸ mul_le_mul_of_nonneg_left coef (sq_nonneg v))
  let S := Ioc m (2*m)
  have split (j : ℕ) : ∑ d∈Ioc 0 D,count x j d =
      (∑ d∈(Ioc 0 D) \ good D A,count x j d) + ∑ d∈good D A,count x j d :=
    (sum_sdiff (filter_subset _ _ : good D A ⊆ Ioc 0 D)).symm
  have H := q81 D m hm hP
  change ((pool x).card:ℝ)^2 ≤ 8*∑ j∈S, ∑ d∈Ioc 0 D,count x j d at H
  simp_rw [split,sum_add_distrib] at H
  change v ≤ 4*((pool x).card:ℝ) at hπ
  have Hsq := pow_le_pow_left₀ hv.le hπ 2
  change (∑ j∈S,∑ d∈(Ioc 0 D) \ good D A,count x j d) ≤ _ at hbad
  have hgood : v^2/256 ≤ ∑ j∈S,∑ d∈good D A,count x j d := by nlinarith only [H,Hsq,hbad]
  rw [sum_comm] at hgood
  change log (x:ℝ) ≤ m*F at hl
  have hdv : (D:ℝ) ≤ v*F := by
    have H' := mul_le_mul_of_nonneg_left hl (show 0≤(D:ℝ) by positivity)
    dsimp [v]
    rw [div_mul_eq_mul_div,le_div_iff₀ hlog]
    dsimp [x] at H' ⊢; push_cast at H' ⊢; nlinarith only [H']
  by_contra! h
  have hsum := sum_le_sum (fun d hd => (h d hd).le)
  change (∑ d∈good D A,∑ j∈S,count x j d) ≤ ∑ _d∈good D A,(D:ℝ)/(512*F^2) at hsum
  rw [sum_const,nsmul_eq_mul] at hsum
  have hc : ((good D A).card:ℝ) ≤ D := by exact_mod_cast (show (good D A).card ≤ D by simpa [good] using card_le_card (filter_subset _ (Ioc 0 D) : good D A ⊆ _))
  have hsum' := hsum.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hdiv := (div_le_iff₀ hF).mpr hdv
  have hs := pow_le_pow_left₀ (show (0:ℝ)≤D/F by positivity) hdiv 2
  have eq : (D:ℝ)*(D/(512*F^2))=(D/F)^2/512 := by ring
  rw [eq] at hsum'
  nlinarith only [hgood,hsum',hs,sq_pos_of_pos hv]
end Freq971
end

section
namespace Freq971
open Finset Filter Real
theorem q89 : ∃ y0 : ℕ, ∀ y : ℕ, y0 ≤ y → (y : ℝ) / 3 ≤ (Nat.primesLE y).card * Real.log y := by
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.mp
    (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 4 by norm_num))
  refine ⟨max ⌈a⌉₊ 3, fun y hy => ?_⟩
  have hy3 : (3 : ℝ) ≤ y := by exact_mod_cast (le_max_right _ _).trans hy
  have hya : a ≤ (y : ℝ) + 1 := by
    have : (⌈a⌉₊ : ℝ) ≤ y := by exact_mod_cast (le_max_left _ _).trans hy
    linarith [Nat.le_ceil a]
  have h1 := ha _ hya
  simp only [Real.norm_eq_abs, id] at h1
  have h1' : Real.log ((y : ℝ) + 1) ≤ 1 / 4 * ((y : ℝ) + 1) := by
    have := le_abs_self (Real.log ((y : ℝ) + 1))
    rw [abs_of_pos (by linarith : (0 : ℝ) < y + 1)] at h1
    linarith
  have h2 := Chebyshev.psi_le_primeCounting_mul_log y
  have h3 := Chebyshev.psi_ge y
  have h4 := Real.log_two_gt_d9
  rw [Nat.primesLE_card_eq_primeCounting]
  nlinarith

lemma q80 (m : ℕ) (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ 2]; nlinarith [Nat.mul_le_mul_left m hm]

set_option maxHeartbeats 1200000 in
theorem main :
    ∃ M > (0:ℝ), ∃ δ > (0:ℝ), ∃ᶠ d : ℕ in atTop, (d:ℝ) ≤ M*d.totient ∧
      δ*d.totient ≤ ((∑ a∈((range d).filter fun a => a.Coprime d),
        (cell (Nat.primesLE ⌊(d.totient:ℝ)*log d⌋₊) d a).card*
        ((cell (Nat.primesLE ⌊(d.totient:ℝ)*log d⌋₊) d a).card-1):ℕ):ℝ) := by
  obtain ⟨B,hB,H1,H2,HC⟩ := constants
  let A := ⌈4096*B^3⌉₊+1
  have hA : 4096*B^3 ≤ (A:ℝ) := by dsimp [A]; push_cast; linarith [Nat.le_ceil (4096*B^3)]
  have hA0 : 0<A := Nat.succ_pos _
  let L := 4*A^2+1
  let F : ℝ := L+1
  have hF : 0<F := by dsimp [F]; positivity
  refine ⟨A,by exact_mod_cast hA0,1/(512*F^2),by positivity,frequently_atTop.mpr ?_⟩
  intro K
  obtain ⟨Y,hπ⟩ := q89
  let m := K+Y+100*(L+1)+A+4
  have hm : 4 ≤ m := by dsimp [m]; omega
  have hm' : 0 < m := by omega
  have hL : 1 ≤ L := Nat.le_add_left _ _
  let D := 2^(L*m)
  let x := m*D
  have hmL : m ≤ L*m := by simpa using Nat.mul_le_mul_right m hL
  have hD2 : m^2 ≤ D := (q80 m hm).trans (Nat.pow_le_pow_right (by decide) hmL)
  have hxD : m ≤ D := by nlinarith only [hm,hD2]
  have hx : 2 ≤ x := by dsimp [x]; nlinarith only [hm,hxD]
  have hmx : m ≤ x := by dsimp [x]; nlinarith only [hm,hxD]
  have hy : Y ≤ x := (show Y ≤ m by dsimp [m]; omega).trans hmx
  have hM : (0:ℝ) < m := by exact_mod_cast hm'
  have hx' : 1 < (x:ℝ) := by exact_mod_cast (show 1 < x from hx)
  have hlog := log_pos hx'
  have hl : log (x:ℝ) ≤ (m:ℝ)*F := by
    change log ((m*D:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul,log_mul hM.ne' (by dsimp [D]; positivity)]
    simp only [D,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul]
    have h1 := log_le_sub_one_of_pos hM
    have h2 := log_two_lt_d9
    dsimp [F]; nlinarith [mul_nonneg (show (0:ℝ) ≤ (L:ℝ)*m by positivity) (show 0 ≤ 1-log 2 by linarith)]
  have hdF : 100*(L+1)*m ≤ D := (Nat.mul_le_mul_right m (show 100*(L+1) ≤ m by dsimp [m]; omega)).trans (by simpa [sq] using hD2)
  have hv : 100*(m:ℝ) ≤ x/log x := by
    apply (le_div_iff₀ hlog).mpr
    apply (mul_le_mul_of_nonneg_left hl (by positivity : 0≤100*(m:ℝ))).trans
    have h : 100*F*(m:ℝ) ≤ D := by dsimp [F]; exact_mod_cast hdF
    have hh := mul_le_mul_of_nonneg_left h hM.le
    change _ ≤ ((m*D:ℕ):ℝ)
    push_cast; nlinarith only [hh]
  have hp := hπ x hy
  have hp' : (x:ℝ)/log x ≤ 3*(Nat.primesLE x).card := (div_le_iff₀ hlog).mpr (by linarith)
  have he : (Nat.primesLE x).card ≤ (pool x).card+1 := by
    unfold pool; by_cases h : 2∈Nat.primesLE x
    · rw [card_erase_of_mem h]; omega
    · simp [erase_eq_of_notMem h]
  have he' : ((Nat.primesLE x).card:ℝ) ≤ (pool x).card+1 := by exact_mod_cast he
  have hp4 : 4*m ≤ (pool x).card := by exact_mod_cast (show 4*(m:ℝ) ≤ (pool x).card by linarith only [hv,hp',he',show (4:ℝ) ≤ m by exact_mod_cast hm])
  have hpR : (x:ℝ)/log x ≤ 4*(pool x).card := by
    have h1 : 4*(m:ℝ) ≤ (pool x).card := by exact_mod_cast hp4
    have h2 : (4:ℝ) ≤ m := by exact_mod_cast hm
    linarith
  obtain ⟨d,hd,hpair⟩ := select hm' (by omega : 0<D) hA0 hB hF hA H1 H2 HC hx hp4 hpR hl
  obtain ⟨hd0,hDsmall,hphi⟩ := mem_filter.mp hd
  obtain ⟨hdpos,hdD⟩ := mem_Ioc.mp hd0
  have hbig : D < A*d := (Nat.div_lt_iff_lt_mul hA0).mp hDsmall |>.trans_eq (Nat.mul_comm ..)
  let E := 2^(4*A^2*m)
  have Epos : 0 < E := by dsimp [E]; positivity
  have hEs : E < d := by
    have eq : D=E*2^m := by dsimp [D,L,E]; rw [Nat.add_mul,Nat.one_mul,pow_add]
    have hAm : A ≤ 2^m := (show A ≤ m by dsimp [m]; omega).trans (Nat.lt_two_pow_self (n:=m)).le
    by_contra! h
    have bad := Nat.mul_le_mul hAm h
    rw [Nat.mul_comm (2^m) E,←eq] at bad; omega
  have hmE : m ≤ E := by
    apply (Nat.lt_two_pow_self (n:=m)).le.trans (Nat.pow_le_pow_right (by decide) ?_)
    have : 0 < 4*A^2 := by positivity
    simpa using Nat.mul_le_mul_right m this
  have hs : (x:ℝ) ≤ d.totient*log d := by
    have hlogd := log_le_log (show (0:ℝ) < E by exact_mod_cast Epos) (show (E:ℝ) ≤ d by exact_mod_cast hEs.le)
    simp only [E,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul] at hlogd
    have hlog' : (A:ℝ)^2*m ≤ log d := by
      have hg := mul_le_mul_of_nonneg_left (show (1:ℝ)/2 ≤ log 2 by linarith only [log_two_gt_d9])
        (show (0:ℝ) ≤ 4*(A:ℝ)^2*m by positivity)
      nlinarith only [hg,hlogd,mul_nonneg (sq_nonneg (A:ℝ)) hM.le]
    have hDA : D ≤ A*(A*d.totient) := hbig.le.trans (Nat.mul_le_mul_left _ hphi)
    have hreal : (m:ℝ)*D ≤ m*((A:ℝ)*(A*d.totient)) := by exact_mod_cast Nat.mul_le_mul_left m hDA
    change ((m*D:ℕ):ℝ) ≤ _
    push_cast
    nlinarith only [hreal,mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg d.totient)]
  refine ⟨d,(show K ≤ m by dsimp [m]; omega).trans (hmE.trans hEs.le),by exact_mod_cast hphi,?_⟩
  have sub : Ioc m (2*m) ⊆ Ioc 0 (max (x/d) (2*m)) :=
    Ioc_subset_Ioc hm'.le (le_max_right ..)
  have hu := sum_le_sum_of_subset_of_nonneg sub (f:=fun j => (run x (j*d)).card) (fun _ _ _ => Nat.zero_le _)
  rw [q84 x d _ hdpos (le_max_left ..)] at hu
  have hpairs : (∑ j∈Ioc m (2*m),count x j d) ≤ ((box x d).card:ℝ) := by
    unfold count; exact_mod_cast hu
  have hfinal := hpair.trans (hpairs.trans (Nat.cast_le.mpr (upper x d hdpos _ hs)))
  have hsmall : (d.totient:ℝ) ≤ D := by exact_mod_cast (Nat.totient_le d).trans hdD
  rw [one_div_mul_eq_div]
  exact (div_le_div_of_nonneg_right hsmall (by positivity)).trans hfinal
end Freq971
end

theorem OMA.solution : OMA.R_Erdos971_erdos_971_variants_infinite_sequence_R1.H1 := Freq971.main
