import OMAStatements.S_oeis_a352834

open scoped BigOperators
open Filter OMA.S_oeis_a352834

private theorem succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ]
    omega

private theorem prime_power_bound {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e + 1) ^ 4 ≤ (if p < 16 then 256 else 1) * p ^ e := by
  split_ifs with h
  · have he : e + 1 ≤ 4 * 2 ^ (e / 4) := by
      have := succ_le_two_pow (e / 4)
      omega
    have hpow : 2 ^ (e / 4 * 4) ≤ p ^ e :=
      (Nat.pow_le_pow_left hp _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc
      (e + 1) ^ 4 ≤ (4 * 2 ^ (e / 4)) ^ 4 := Nat.pow_le_pow_left he _
      _ = 256 * 2 ^ (e / 4 * 4) := by norm_num [mul_pow, pow_mul]
      _ ≤ 256 * p ^ e := Nat.mul_le_mul_left _ hpow
  · simp only [one_mul]
    calc
      (e + 1) ^ 4 ≤ (2 ^ e) ^ 4 := Nat.pow_le_pow_left (succ_le_two_pow e) _
      _ = 16 ^ e := by rw [← pow_mul, mul_comm e 4, pow_mul]; norm_num
      _ ≤ p ^ e := Nat.pow_le_pow_left (by omega) _

private theorem divisors_pow_bound {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ^ 4 ≤ 256 ^ 16 * m := by
  have hsmall : (∏ p ∈ m.primeFactors, if p < 16 then (256 : ℕ) else 1) ≤ 256 ^ 16 := by
    rw [← Finset.prod_filter]
    calc
      (∏ _p ∈ m.primeFactors.filter (· < 16), (256 : ℕ)) ≤
          ∏ _p ∈ Finset.range 16, (256 : ℕ) :=
        Finset.prod_le_prod_of_subset_of_one_le' (fun p hp => Finset.mem_range.mpr
          (Finset.mem_filter.mp hp).2) (by simp)
      _ = 256 ^ 16 := by simp
  calc
    m.divisors.card ^ 4 = ∏ p ∈ m.primeFactors, (m.factorization p + 1) ^ 4 := by
      rw [Nat.card_divisors hm, Finset.prod_pow]
    _ ≤ ∏ p ∈ m.primeFactors, (if p < 16 then 256 else 1) * p ^ m.factorization p :=
      Finset.prod_le_prod' fun p hp =>
        prime_power_bound (Nat.prime_of_mem_primeFactors hp).two_le _
    _ ≤ 256 ^ 16 * m := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hm]
      exact Nat.mul_le_mul_right m hsmall

private theorem dvd_divisor_count {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hden : (((k * n).divisors.card : ℚ) / ((k * n : ℕ) : ℚ)).den = n) :
    k ∣ (k * n).divisors.card := by
  let q : ℚ := ((k * n).divisors.card : ℚ) / ((k * n : ℕ) : ℚ)
  have hq : q.den = n := hden
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
  have heq : ((k * n).divisors.card : ℚ) / k = (q.num : ℚ) := calc
    _ = q * n := by dsimp [q]; push_cast; field_simp
    _ = _ := by
      rw [← hq, ← Rat.num_div_den q]
      simp
  apply (Rat.den_div_natCast_eq_one_iff _ _ hk.ne').mp
  rw [heq, Rat.den_intCast]

theorem OMA.solution : type_of% @OMA.S_oeis_a352834.main := by
  apply Asymptotics.IsBigO.of_bound ((256 : ℝ) ^ 16)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hnpos : 0 < n := hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (a n) : 0 ≤ (a n : ℝ)),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  by_cases hk : a n = 0
  · rw [hk, Nat.cast_zero]
    positivity
  have hkpos : 0 < a n := Nat.pos_of_ne_zero hk
  have hmem := Nat.sInf_mem (Nat.nonempty_of_pos_sInf hkpos)
  have hd := dvd_divisor_count hnpos hmem.1 hmem.2
  have hm : a n * n ≠ 0 := mul_ne_zero hk hnpos.ne'
  have hle : a n ≤ (a n * n).divisors.card :=
    Nat.le_of_dvd (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hm⟩) hd
  have hfour := (Nat.pow_le_pow_left hle 4).trans
    (divisors_pow_bound hm)
  have hcube : a n ^ 3 ≤ 256 ^ 16 * n := by
    apply Nat.le_of_mul_le_mul_left _ hkpos
    calc
      a n * a n ^ 3 = a n ^ 4 := by ring
      _ ≤ 256 ^ 16 * (a n * n) := hfour
      _ = a n * (256 ^ 16 * n) := by ring
  have hreal : (a n : ℝ) ^ 3 ≤ (256 : ℝ) ^ 16 * (n : ℝ) := by exact_mod_cast hcube
  have hrpow : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = n := by
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
    norm_num
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [mul_pow, hrpow]
  refine hreal.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n))
  exact le_self_pow₀ (by norm_num) (by decide)
