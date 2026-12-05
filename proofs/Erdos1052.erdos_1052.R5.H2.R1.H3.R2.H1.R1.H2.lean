import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1

open Polynomial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H1_R1.H2 := by
  intro n hn hsmall
  set c := ((cyclotomic n ℤ).eval 2).natAbs with hc
  have hpos : 0 < (cyclotomic n ℤ).eval 2 := cyclotomic_pos' n (by norm_num)
  have hc0 : c ≠ 0 := by omega
  have hdvd : ∀ g, g ∣ n → g < n → (2 ^ g - 1) * c ∣ 2 ^ n - 1 := by
    intro g hg hgn
    have h := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.2 ⟨hg, hgn⟩)
    have h2 := Polynomial.eval_dvd (x := (2:ℤ)) h
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h2
    have h3 := Int.natAbs_dvd_natAbs.2 h2
    rw [Int.natAbs_mul] at h3
    have e1 : ((2:ℤ) ^ g - 1).natAbs = 2 ^ g - 1 := by
      have : (((2 ^ g - 1 : ℕ)) : ℤ) = (2:ℤ) ^ g - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      rw [← this]; simp only [Int.natAbs_natCast]
    have e2 : ((2:ℤ) ^ n - 1).natAbs = 2 ^ n - 1 := by
      have : (((2 ^ n - 1 : ℕ)) : ℤ) = (2:ℤ) ^ n - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      rw [← this]; simp only [Int.natAbs_natCast]
    rwa [e1, e2] at h3
  have hn1 : 2 ^ n - 1 ≠ 0 := by
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  rw [← Nat.factorization_le_iff_dvd hc0 (by omega)]
  intro q
  by_cases hq : q.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
  by_cases hqc : q ∣ c
  swap
  · simp [Nat.factorization_eq_zero_of_not_dvd hqc]
  have := Fact.mk hq
  have hcd : c ∣ 2 ^ n - 1 := by simpa using hdvd 1 (one_dvd _) (by omega)
  have hqn : q ∣ 2 ^ n - 1 := dvd_trans hqc hcd
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : ¬ 2 ∣ 2 ^ n - 1 := by
      rw [← even_iff_two_dvd, Nat.even_sub (Nat.one_le_two_pow)]
      simp [Nat.even_pow]; omega
    exact this hqn
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  -- 2^n = 1 and 2^(q-1) = 1 in ZMod q
  have z1 : (2 : ZMod q) ^ n = 1 := by
    have := (ZMod.natCast_eq_zero_iff _ q).2 hqn
    rw [Nat.cast_sub Nat.one_le_two_pow] at this
    push_cast at this
    exact sub_eq_zero.1 this
  have h2ne : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2:ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  have z2 : (2 : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  set g := n.gcd (q - 1) with hg
  have zg : (2 : ZMod q) ^ g = 1 := pow_gcd_eq_one.2 ⟨z1, z2⟩
  have hgn : g ∣ n := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hglt : g < n := by
    rcases (Nat.le_of_dvd (by omega) hgn).lt_or_eq with h | h
    · exact h
    · exfalso
      have : n ∣ q - 1 := h ▸ Nat.gcd_dvd_right n (q - 1)
      have := Nat.le_of_dvd (by have := hq.two_le; omega) this
      have := hsmall q hq hqc
      omega
  have hqg : q ∣ 2 ^ g - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
    push_cast; rw [zg, sub_self]
  have hgt : 1 < 2 ^ g := Nat.one_lt_two_pow (by omega)
  have hq2g : ¬ q ∣ 2 ^ g := by
    intro h
    have := (Nat.Prime.dvd_of_dvd_pow hq h)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  have lte := padicValNat.pow_sub_pow (p := q) hqodd (x := 2 ^ g) (y := 1) hgt hqg hq2g
    (n := n / g) (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg0; omega)
  rw [one_pow, ← pow_mul, Nat.mul_div_cancel' hgn] at lte
  have hf := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (by omega) hc0) hn1).2 (hdvd g hgn hglt) q
  rw [Nat.factorization_mul (by omega) hc0, Finsupp.add_apply] at hf
  simp only [Nat.factorization_def _ hq] at hf ⊢
  rw [lte] at hf
  have hnd : (n / g).factorization q ≤ n.factorization q :=
    (Nat.factorization_le_iff_dvd (by have := Nat.div_pos (Nat.le_of_dvd (by omega) hgn) hg0; omega)
      (by omega)).2 (Nat.div_dvd_of_dvd hgn) q
  simp only [Nat.factorization_def _ hq] at hnd
  omega
