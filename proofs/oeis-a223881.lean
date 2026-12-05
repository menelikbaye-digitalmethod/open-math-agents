import OMAStatements.S_oeis_a223881
import Mathlib

open OMA.S_oeis_a223881

lemma den_eq (a N : ℕ) (hN : 0 < N) : ((a : ℚ) / N).den = N / Nat.gcd a N := by
  have hg0 : 0 < Nat.gcd a N := Nat.gcd_pos_of_pos_right a hN
  have hcop := Nat.coprime_div_gcd_div_gcd (m := a) (n := N) hg0
  have hN' : 0 < N / Nat.gcd a N := Nat.div_pos (Nat.gcd_le_right _ hN) hg0
  have e : (a : ℚ) / N = (((a / Nat.gcd a N : ℕ) : ℤ) : ℚ) / (((N / Nat.gcd a N : ℕ) : ℤ) : ℚ) := by
    rw [Int.cast_natCast, Int.cast_natCast, Nat.cast_div (Nat.gcd_dvd_left a N) (by positivity),
      Nat.cast_div (Nat.gcd_dvd_right a N) (by positivity)]
    have : (Nat.gcd a N : ℚ) ≠ 0 := by positivity
    field_simp
  have := Rat.den_div_eq_of_coprime (a := ((a / Nat.gcd a N : ℕ) : ℤ))
    (b := ((N / Nat.gcd a N : ℕ) : ℤ)) (by exact_mod_cast hN')
    (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hcop)
  rw [e]; exact_mod_cast this

lemma pow_dvd_fact (r k m : ℕ) (hr : 0 < r) (hkm : r * k ≤ m) : r ^ k ∣ m.factorial := by
  have h : ∀ k, r ^ k ∣ (r * k).factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : (r * k).factorial ∣ (r * (k + 1) - 1).factorial :=
        Nat.factorial_dvd_factorial (by rw [mul_add]; omega)
      rw [← Nat.mul_factorial_pred (by positivity), pow_succ, mul_comm (r ^ k)]
      exact Nat.mul_dvd_mul (Dvd.intro _ rfl) (ih.trans h1)
  exact (h k).trans (Nat.factorial_dvd_factorial hkm)

lemma sq_le_pow_r (r j : ℕ) (hr : 3 ≤ r) (hj : 2 ≤ j) : (r * j) ^ 2 ≤ 4 * r ^ j := by
  induction j, hj using Nat.le_induction with
  | base => ring_nf; omega
  | succ j hj ih =>
    have h1 : (j + 1) ^ 2 ≤ r * j ^ 2 := by nlinarith
    calc (r * (j + 1)) ^ 2 = r ^ 2 * (j + 1) ^ 2 := by ring
      _ ≤ r ^ 2 * (r * j ^ 2) := Nat.mul_le_mul_left _ h1
      _ = r * (r * j) ^ 2 := by ring
      _ ≤ r * (4 * r ^ j) := Nat.mul_le_mul_left _ ih
      _ = 4 * r ^ (j + 1) := by ring

lemma sq_le_two_pow (j : ℕ) (hj : 4 ≤ j) : j ^ 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih =>
    have : (j + 1) ^ 2 ≤ 2 * j ^ 2 := by nlinarith
    calc (j + 1) ^ 2 ≤ 2 * j ^ 2 := this
      _ ≤ 2 * 2 ^ j := by omega
      _ = 2 ^ (j + 1) := by ring

/-- every prime power factor bound -/
lemma small_bound (m r : ℕ) (hm : 6 ≤ m) (hr : 2 ≤ r) (hrm : r ≤ m) :
    (m + 1) ^ 2 ≤ 4 * r ^ (m / r + 1) := by
  have hlt : m + 1 ≤ r * (m / r + 1) := by
    have := Nat.div_add_mod m r
    have := Nat.mod_lt m (by omega : 0 < r)
    rw [mul_add, mul_one]; omega
  have hj : 2 ≤ m / r + 1 := by
    have : 1 ≤ m / r := (Nat.one_le_div_iff (by omega)).2 hrm
    omega
  have key : (r * (m / r + 1)) ^ 2 ≤ 4 * r ^ (m / r + 1) := by
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · have hr2 : r = 2 := by omega
      subst hr2
      have : 4 ≤ m / 2 + 1 ∨ m / 2 + 1 = 2 := by omega
      rcases this with h4 | h4
      · have := sq_le_two_pow _ h4
        calc (2 * (m / 2 + 1)) ^ 2 = 4 * (m / 2 + 1) ^ 2 := by ring
          _ ≤ 4 * 2 ^ (m / 2 + 1) := Nat.mul_le_mul_left _ this
      · omega
    · exact sq_le_pow_r r _ h3 hj
  calc (m + 1) ^ 2 ≤ (r * (m / r + 1)) ^ 2 := Nat.pow_le_pow_left hlt 2
    _ ≤ _ := key

lemma core (m N : ℕ) (hm : 6 ≤ m) (hN : 0 < N) (hb : 4 * N < (m + 1) ^ 2)
    (hD : N / Nat.gcd m.factorial N ≠ 1) : (N / Nat.gcd m.factorial N).Prime := by
  set g := Nat.gcd m.factorial N
  set D := N / g
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hN
  have hND : N = g * D := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hDN : D ∣ N := ⟨g, by rw [hND]; ring⟩
  have hD0 : D ≠ 0 := by intro h; rw [h, mul_zero] at hND; omega
  -- every prime divisor of D exceeds m
  have big : ∀ r, r.Prime → r ∣ D → m < r := by
    intro r hr hrD
    by_contra hle; push Not at hle
    set e := N.factorization r
    have h1 : r ^ e ∣ N := Nat.ordProj_dvd N r
    have h2 : r ^ e < r ^ (m / r + 1) := by
      have := small_bound m r hm hr.two_le hle
      have := Nat.le_of_dvd hN h1
      omega
    have h3 : e ≤ m / r := by
      have := (pow_lt_pow_iff_right₀ (by exact_mod_cast hr.one_lt : 1 < r)).1 h2
      omega
    have h4 : r ^ e ∣ m.factorial :=
      (pow_dvd_pow r h3).trans (pow_dvd_fact r _ m hr.pos (Nat.mul_div_le m r))
    have h5 : r ^ e ∣ g := Nat.dvd_gcd h4 h1
    have h6 : r ^ (e + 1) ∣ N := by
      rw [pow_succ, hND, mul_comm g D]
      exact (Nat.mul_dvd_mul h5 hrD).trans (dvd_of_eq (mul_comm g D))
    exact Nat.pow_succ_factorization_not_dvd (by omega) hr h6
  have hr := Nat.minFac_prime hD
  have hrD := Nat.minFac_dvd D
  obtain ⟨s, hs⟩ := hrD
  by_cases hs1 : s = 1
  · rw [hs, hs1, mul_one]; exact hr
  · exfalso
    have hs0 : s ≠ 0 := by intro h; rw [h, mul_zero] at hs; exact hD0 hs
    have hq := Nat.minFac_prime hs1
    have hqD : s.minFac ∣ D := (Nat.minFac_dvd s).trans (Dvd.intro_left _ hs.symm)
    have b1 := big _ hr ⟨s, hs⟩
    have b2 := big _ hq hqD
    have hdiv : D.minFac * s.minFac ∣ N :=
      ((Nat.mul_dvd_mul_left D.minFac (Nat.minFac_dvd s)).trans (dvd_of_eq hs.symm)).trans hDN
    have := Nat.le_of_dvd hN hdiv
    have : (m + 1) * (m + 1) ≤ D.minFac * s.minFac := Nat.mul_le_mul b1 b2
    have : (m + 1) ^ 2 ≤ N := by rw [sq]; omega
    omega

lemma pow8 (m : ℕ) (hm : 44 ≤ m) : (m + 1) ^ 8 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (n + 1 + 1) ^ 8 ≤ 2 * (n + 1) ^ 8 := by
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 44 := ⟨n - 44, by omega⟩
      ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t ^ 2), Nat.zero_le (t ^ 3), Nat.zero_le (t ^ 4),
        Nat.zero_le (t ^ 5), Nat.zero_le (t ^ 6), Nat.zero_le (t ^ 7), Nat.zero_le (t ^ 8)]
    calc (n + 1 + 1) ^ 8 ≤ 2 * (n + 1) ^ 8 := h
      _ < 2 * 2 ^ n := by omega
      _ = 2 ^ (n + 1) := by ring

lemma countK_big (m : ℕ) (hm : 44 ≤ m) : m - 2 < Nat.count Nat.Prime (((m + 1) ^ 2 - 1) / 4) := by
  set K := ((m + 1) ^ 2 - 1) / 4 with hK
  have hK4 : (m + 1) ^ 2 ≤ 4 * K + 4 := by
    have := Nat.div_add_mod ((m + 1) ^ 2 - 1) 4
    have := Nat.mod_lt ((m + 1) ^ 2 - 1) (by norm_num : 0 < 4)
    have : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hK1 : 4 * K + 1 ≤ (m + 1) ^ 2 := by
    have := Nat.div_mul_le_self ((m + 1) ^ 2 - 1) 4
    have : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hKpos : 2 ≤ K := by
    have : 2025 ≤ (m + 1) ^ 2 := by nlinarith
    omega
  set x := K - 1 with hx
  have hxK : x + 1 = K := by omega
  have hpi : Nat.primeCounting x = Nat.count Nat.Prime K := by
    rw [← hxK]; rfl
  rw [← hpi]
  by_contra hcon
  push Not at hcon
  have hpiR : (Nat.primeCounting x : ℝ) ≤ (m : ℝ) - 2 := by
    have : (Nat.primeCounting x : ℝ) ≤ ((m - 2 : ℕ) : ℝ) := by exact_mod_cast hcon
    rw [Nat.cast_sub (by omega)] at this; simpa using this
  have h1 := Chebyshev.psi_le_primeCounting_mul_log x
  have h2 := Chebyshev.psi_ge x
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl1 : Real.log x ≤ Real.log ((x : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log ((x : ℝ) + 1) ≤ 2 * Real.log ((m : ℝ) + 1) := by
    have e := Real.log_pow ((m : ℝ) + 1) 2
    push_cast at e
    rw [← e]
    apply Real.log_le_log (by positivity)
    have : (x + 1 : ℕ) ≤ (m + 1) ^ 2 := by omega
    exact_mod_cast this
  have h8 : 8 * Real.log ((m : ℝ) + 1) < (m : ℝ) * Real.log 2 := by
    have e := Real.log_pow ((m : ℝ) + 1) 8
    push_cast at e
    rw [← e, ← Real.log_pow]
    apply Real.log_lt_log (by positivity)
    exact_mod_cast pow8 m hm
  have hm1 : (44 : ℝ) ≤ m := by exact_mod_cast hm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h3 : (Nat.primeCounting x : ℝ) * Real.log x ≤ ((m : ℝ) - 2) * Real.log x :=
    mul_le_mul_of_nonneg_right hpiR hlogx
  have h4 : (x : ℝ) * Real.log 2 ≤ ((m : ℝ) - 1) * (2 * Real.log ((m : ℝ) + 1)) := by
    nlinarith
  have h5 : (x : ℝ) * Real.log 2 < ((m : ℝ) - 1) * (m : ℝ) * Real.log 2 / 4 := by
    nlinarith
  have h6 : (x : ℝ) < ((m : ℝ) - 1) * m / 4 := by
    by_contra hh; push Not at hh
    nlinarith
  have h7 : ((m : ℝ) + 1) ^ 2 ≤ 4 * x + 8 := by
    have : ((m + 1) ^ 2 : ℕ) ≤ 4 * x + 8 := by omega
    exact_mod_cast this
  nlinarith

lemma blk (a b Ka m : ℕ) (hKa : Ka ≤ ((a + 1) ^ 2 - 1) / 4) (ham : a ≤ m) (hmb : m < b)
    (hc : b - 3 < Nat.count Nat.Prime Ka) : m - 2 < Nat.count Nat.Prime (((m + 1) ^ 2 - 1) / 4) := by
  have h1 : Ka ≤ ((m + 1) ^ 2 - 1) / 4 :=
    hKa.trans (Nat.div_le_div_right (Nat.sub_le_sub_right (Nat.pow_le_pow_left (by omega) 2) 1))
  have := Nat.count_monotone Nat.Prime h1
  omega

lemma countK (m : ℕ) (hm : 6 ≤ m) : m - 2 < Nat.count Nat.Prime (((m + 1) ^ 2 - 1) / 4) := by
  rcases Nat.lt_or_ge m 44 with h | h
  · rcases Nat.lt_or_ge m 7 with h1 | h1
    · exact blk 6 7 12 m (by norm_num) hm h1 (by decide +kernel)
    rcases Nat.lt_or_ge m 8 with h2 | h2
    · exact blk 7 8 15 m (by norm_num) h1 h2 (by decide +kernel)
    rcases Nat.lt_or_ge m 10 with h3 | h3
    · exact blk 8 10 20 m (by norm_num) h2 h3 (by decide +kernel)
    rcases Nat.lt_or_ge m 12 with h4 | h4
    · exact blk 10 12 30 m (by norm_num) h3 h4 (by decide +kernel)
    rcases Nat.lt_or_ge m 15 with h5 | h5
    · exact blk 12 15 42 m (by norm_num) h4 h5 (by decide +kernel)
    rcases Nat.lt_or_ge m 20 with h6 | h6
    · exact blk 15 20 63 m (by norm_num) h5 h6 (by decide +kernel)
    rcases Nat.lt_or_ge m 31 with h7 | h7
    · exact blk 20 31 110 m (by norm_num) h6 h7 (by decide +kernel)
    · exact blk 31 44 255 m (by norm_num) h7 h (by decide +kernel)
  · exact countK_big m h

lemma pbound (m : ℕ) (hm : 6 ≤ m) : 4 * (Nat.nth Nat.Prime (m - 2) + 1) < (m + 1) ^ 2 := by
  have h1 := Nat.nth_lt_of_lt_count (countK m hm)
  have h2 := Nat.div_mul_le_self ((m + 1) ^ 2 - 1) 4
  have : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  omega

lemma qeq (m : ℕ) : q m = ((m.factorial : ℕ) : ℚ) / ((Nat.nth Nat.Prime (m - 2) + 1 : ℕ) : ℚ) := by
  rw [q]; push_cast; rfl

theorem OMA.solution : type_of% @OMA.S_oeis_a223881.main := by
  intro m hm hden
  rw [qeq, den_eq _ _ (by omega)] at hden ⊢
  rcases Nat.lt_or_ge m 6 with h | h
  · interval_cases m
    · rw [Nat.nth_prime_zero_eq_two]; norm_num [Nat.factorial]
    · rw [Nat.nth_prime_one_eq_three]; norm_num [Nat.factorial]
    · rw [Nat.nth_prime_two_eq_five] at hden; norm_num [Nat.factorial] at hden
    · rw [Nat.nth_prime_three_eq_seven] at hden; norm_num [Nat.factorial] at hden
  · exact core m _ h (by omega) (pbound m h) hden
