import OMAStatements.S_oeis_a369615

-- Reduction oeis-a369615.R1 of A369615: Powers of primes (A000961) whose neighbors have a prime number as their greatest odd divisor.
-- Credit: @TunaTuskW
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A369615 via modular constraints on prime powers

Let `q = p^k > 1594323 = 3^13` be a term of A369615, so `oddPart (q - 1)` and `oddPart (q + 1)`
are both prime.
* `p = 2` is impossible: `2^k - 1` and `2^k + 1` are both odd primes `> 3`, yet `3` divides one
  of them.
* `p = 3` forces `k ≥ 14`. If `k = 2m` is even, `3^(2m) - 1 = (3^m - 1)(3^m + 1)` implies one of
  `3^m ± 1` is a power of `2` (since its odd part must be `1`). Because `3^r + 1 ≡ 2, 4 (mod 8)`
  and `m ≥ 7`, neither is possible. Thus `k ≥ 15` is odd, where `oddPart (3^k - 1) = (3^k - 1) / 2`
  and `oddPart (3^k + 1) = (3^k + 1) / 4` (`H1`).
* `p > 3` forces `3 ∣ q - 1` or `3 ∣ q + 1`, so `oddPart (q - 1) = 3` or `oddPart (q + 1) = 3`,
  giving `q = 3 * 2^a + 1` or `q = 3 * 2^a - 1` with `a ≥ 19`. Mod-5 and mod-4/8 checks eliminate
  two of the four residue classes of `a (mod 4)` in each branch (`H2`, `H3`).
-/

namespace OMA.R_oeis_a369615_R1

open OMA.S_oeis_a369615

/-- Odd powers of `3` above `3^13`: `(3^k - 1) / 2` and `(3^k + 1) / 4` are not both prime. -/
def H1 : Prop := ∀ k : ℕ, 15 ≤ k → Odd k →
    ¬ (((3 ^ k - 1) / 2).Prime ∧ ((3 ^ k + 1) / 4).Prime)

/-- Plus branch `q = 3 * 2^a + 1` with `a ≥ 19` and `a ≡ 1, 2 (mod 4)`. -/
def H2 : Prop := ∀ a : ℕ, 19 ≤ a → (a % 4 = 1 ∨ a % 4 = 2) →
    ¬ (IsPrimePow (3 * 2 ^ a + 1) ∧ (3 * 2 ^ (a - 1) + 1).Prime)

/-- Minus branch `q = 3 * 2^a - 1` with `a ≥ 19` and `a ≡ 0, 3 (mod 4)`. -/
def H3 : Prop := ∀ a : ℕ, 19 ≤ a → (a % 4 = 0 ∨ a % 4 = 3) →
    ¬ (IsPrimePow (3 * 2 ^ a - 1) ∧ (3 * 2 ^ (a - 1) - 1).Prime)

lemma oddPart_mul_pow_two {m : ℕ} (hm : m ≠ 0) :
    oddPart m * 2 ^ m.factorization 2 = m := by
  unfold oddPart
  exact Nat.div_mul_cancel (Nat.ordProj_dvd m 2)

lemma oddPart_odd {m : ℕ} (hm : m ≠ 0) : Odd (oddPart m) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ oddPart m := by omega
  have hord : 2 ^ m.factorization 2 ∣ m := Nat.ordProj_dvd m 2
  have hmul : 2 ^ (m.factorization 2 + 1) ∣ m := by
    rw [pow_succ, mul_comm]
    obtain ⟨t, ht⟩ := h2
    refine ⟨t, ?_⟩
    have := oddPart_mul_pow_two hm
    rw [ht] at this
    linarith
  have hle : m.factorization 2 + 1 ≤ m.factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hm).mp hmul
  omega

lemma oddPart_of_odd {m : ℕ} (hodd : Odd m) : oddPart m = m := by
  have hndvd : ¬ 2 ∣ m := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have h0 : m.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd hndvd
  unfold oddPart
  simp [h0]

lemma oddPart_eq_of_eq_mul_pow_two {m t a : ℕ} (ht : Odd t) (hm : m = t * 2 ^ a) :
    oddPart m = t := by
  have ht0 : t ≠ 0 := by
    obtain ⟨k, rfl⟩ := ht
    omega
  have hm0 : m ≠ 0 := by rw [hm]; positivity
  have h1 := oddPart_mul_pow_two hm0
  have ho := oddPart_odd hm0
  have ha : m.factorization 2 = a := by
    rw [hm, Nat.factorization_mul ht0 (by positivity), Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by obtain ⟨k, rfl⟩ := ht; omega),
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same, zero_add]
  rw [ha] at h1
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (by norm_num : 0 < 2) a) (h1.trans hm)

lemma oddPart_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    oddPart (a * b) = oddPart a * oddPart b := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 := oddPart_mul_pow_two ha
  have h2 := oddPart_mul_pow_two hb
  have h3 : a * b = (oddPart a * oddPart b) * 2 ^ (a.factorization 2 + b.factorization 2) := by
    rw [pow_add]
    calc
      a * b = (oddPart a * 2 ^ a.factorization 2) * (oddPart b * 2 ^ b.factorization 2) := by
        rw [h1, h2]
      _ = (oddPart a * oddPart b) * (2 ^ a.factorization 2 * 2 ^ b.factorization 2) := by ring
  exact oddPart_eq_of_eq_mul_pow_two ((oddPart_odd ha).mul (oddPart_odd hb)) h3

lemma nine_pow_mod_eight (n : ℕ) : 9 ^ n % 8 = 1 := by
  induction n with
  | zero => norm_num
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

lemma twentyfive_pow_mod_eight (n : ℕ) : 25 ^ n % 8 = 1 := by
  induction n with
  | zero => norm_num
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

lemma five_pow_mod_four (n : ℕ) : 5 ^ n % 4 = 1 := by
  induction n with
  | zero => norm_num
  | succ t ih => rw [pow_succ, Nat.mul_mod, ih]

lemma three_pow_mod_eight (n : ℕ) : 3 ^ n % 8 = 1 ∨ 3 ^ n % 8 = 3 := by
  induction n with
  | zero => left; norm_num
  | succ k ih =>
    rw [pow_succ]
    rcases ih with h | h <;> [right; left] <;> omega

lemma three_pow_add_one_not_pow_two {r : ℕ} (hr : 2 ≤ r) :
    oddPart (3 ^ r + 1) ≠ 1 := by
  intro h1
  have hne : 3 ^ r + 1 ≠ 0 := by positivity
  have hmul := oddPart_mul_pow_two hne
  rw [h1, one_mul] at hmul
  have hge : 9 ≤ 3 ^ r := by
    calc
      9 = 3 ^ 2 := by norm_num
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hv : 3 ≤ (3 ^ r + 1).factorization 2 := by
    by_contra hlt
    have hle : (3 ^ r + 1).factorization 2 ≤ 2 := by omega
    have : 2 ^ (3 ^ r + 1).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hd8 : 8 ∣ 3 ^ r + 1 := by
    rw [← hmul]
    have : 2 ^ 3 ∣ 2 ^ (3 ^ r + 1).factorization 2 := Nat.pow_dvd_pow 2 hv
    simpa using this
  have hmod := three_pow_mod_eight r
  omega

lemma three_pow_sub_one_not_pow_two {r : ℕ} (hr : 3 ≤ r) :
    oddPart (3 ^ r - 1) ≠ 1 := by
  intro h1
  have hge27 : 27 ≤ 3 ^ r := by
    calc
      27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ r := Nat.pow_le_pow_right (by norm_num) hr
  have hne : 3 ^ r - 1 ≠ 0 := by omega
  have hmul := oddPart_mul_pow_two hne
  rw [h1, one_mul] at hmul
  have hv : 3 ≤ (3 ^ r - 1).factorization 2 := by
    by_contra hlt
    have hle : (3 ^ r - 1).factorization 2 ≤ 2 := by omega
    have : 2 ^ (3 ^ r - 1).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hle
    omega
  have hd8 : 8 ∣ 3 ^ r - 1 := by
    rw [← hmul]
    have : 2 ^ 3 ∣ 2 ^ (3 ^ r - 1).factorization 2 := Nat.pow_dvd_pow 2 hv
    simpa using this
  have hmod1 : 3 ^ r % 8 = 1 := by
    have := three_pow_mod_eight r
    omega
  have heven : Even r := by
    by_contra hno
    have hodd : Odd r := Nat.not_even_iff_odd.mp hno
    obtain ⟨j, rfl⟩ := hodd
    have h3 : 3 ^ (2 * j + 1) % 8 = 3 := by
      have hsq : 3 ^ (2 * j) % 8 = 1 := by
        rw [pow_mul]
        simpa using nine_pow_mod_eight j
      rw [pow_succ, Nat.mul_mod, hsq]
    rw [h3] at hmod1
    norm_num at hmod1
  obtain ⟨m, rfl⟩ := heven
  have hm2 : 2 ≤ m := by omega
  have hfact : 3 ^ (m + m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
    have h1m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
    zify [h1m, Nat.one_le_pow (m + m) 3 (by norm_num)]
    rw [pow_add]
    ring
  have hprod : oddPart (3 ^ (m + m) - 1) = oddPart (3 ^ m - 1) * oddPart (3 ^ m + 1) := by
    rw [hfact]
    exact oddPart_mul (by
      have : 9 ≤ 3 ^ m := le_trans (by norm_num : 9 = 3 ^ 2).le (Nat.pow_le_pow_right (by norm_num) hm2)
      omega) (by positivity)
  rw [h1] at hprod
  have hplus1 : oddPart (3 ^ m + 1) = 1 := by
    have := eq_comm.mp hprod
    exact (mul_eq_one.mp this).2
  exact three_pow_add_one_not_pow_two hm2 hplus1

lemma two_pow_mod_five (a : ℕ) :
    (a % 4 = 0 → 2 ^ a % 5 = 1) ∧
    (a % 4 = 1 → 2 ^ a % 5 = 2) ∧
    (a % 4 = 2 → 2 ^ a % 5 = 4) ∧
    (a % 4 = 3 → 2 ^ a % 5 = 3) := by
  induction a with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have := ih.2.2.2 (by omega); omega
    · have := ih.1 (by omega); omega
    · have := ih.2.1 (by omega); omega
    · have := ih.2.2.1 (by omega); omega

lemma three_dvd_oddPart {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m) : 3 ∣ oddPart m := by
  have hmul := oddPart_mul_pow_two hm
  have hcop : Nat.Coprime 3 (2 ^ m.factorization 2) :=
    (by decide : Nat.Coprime 3 2).pow_right _
  exact hcop.dvd_of_dvd_mul_right (hmul.symm ▸ h3)

lemma five_pow_ne_three_mul_two_pow_add_one {k a : ℕ} (ha : 19 ≤ a) :
    5 ^ k ≠ 3 * 2 ^ a + 1 := by
  intro heq
  have hd8 : 8 ∣ 2 ^ a := by
    have : 2 ^ 3 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  have hmod8 : 5 ^ k % 8 = 1 := by
    have : (3 * 2 ^ a + 1) % 8 = 1 := by
      obtain ⟨t, ht⟩ := hd8
      omega
    omega
  have heven : Even k := by
    by_contra hno
    have hodd : Odd k := Nat.not_even_iff_odd.mp hno
    obtain ⟨j, rfl⟩ := hodd
    have hsq : 5 ^ (2 * j) % 8 = 1 := by
      rw [pow_mul]
      simpa using twentyfive_pow_mod_eight j
    rw [pow_succ] at hmod8
    omega
  obtain ⟨m, rfl⟩ := heven
  have hm1 : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    subst hm0
    have : 2 ^ 19 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    simp only [add_zero, pow_zero] at heq
    omega
  have hfact : (5 ^ m - 1) * (5 ^ m + 1) = 3 * 2 ^ a := by
    have h1m : 1 ≤ 5 ^ m := Nat.one_le_pow m 5 (by norm_num)
    zify [h1m]
    have heqz : (5 : ℤ) ^ (m + m) = 3 * 2 ^ a + 1 := by exact_mod_cast heq
    rw [pow_add] at heqz
    linarith
  have hodd5 : Odd (5 ^ m) := Odd.pow (by decide)
  have hmod4 : (5 ^ m + 1) % 4 = 2 := by
    have h51 : 5 ^ m % 4 = 1 := five_pow_mod_four m
    omega
  have hdiv : oddPart (5 ^ m - 1) * oddPart (5 ^ m + 1) = 3 := by
    have hne1 : 5 ^ m - 1 ≠ 0 := by
      have : 5 ≤ 5 ^ m := le_trans (by norm_num : 5 = 5 ^ 1).le (Nat.pow_le_pow_right (by norm_num) hm1)
      omega
    have hne2 : 5 ^ m + 1 ≠ 0 := by positivity
    rw [← oddPart_mul hne1 hne2, hfact]
    exact oddPart_eq_of_eq_mul_pow_two (by decide) rfl
  have hplus_eq : oddPart (5 ^ m + 1) * 2 = 5 ^ m + 1 := by
    have hmul := oddPart_mul_pow_two (show 5 ^ m + 1 ≠ 0 by positivity)
    have hv1 : (5 ^ m + 1).factorization 2 = 1 := by
      have hd2 : 2 ∣ 5 ^ m + 1 := by omega
      have hnd4 : ¬ 4 ∣ 5 ^ m + 1 := by omega
      have hge1 : 1 ≤ (5 ^ m + 1).factorization 2 :=
        (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp hd2
      have hlt2 : ¬ 2 ≤ (5 ^ m + 1).factorization 2 := by
        intro h2
        have : 2 ^ 2 ∣ 5 ^ m + 1 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr h2
        exact hnd4 (by simpa using this)
      omega
    simpa [hv1] using hmul
  have hle3 : oddPart (5 ^ m + 1) ≤ 3 := by
    have hpos : 0 < oddPart (5 ^ m - 1) := by
      have := oddPart_odd (show 5 ^ m - 1 ≠ 0 by
        have : 5 ≤ 5 ^ m := le_trans (by norm_num : 5 = 5 ^ 1).le (Nat.pow_le_pow_right (by norm_num) hm1)
        omega)
      obtain ⟨t, ht⟩ := this
      omega
    nlinarith
  have h5m_le : 5 ^ m ≤ 5 := by omega
  have hm_eq1 : m = 1 := by
    by_contra hne
    have hm2 : 2 ≤ m := by omega
    have : 25 ≤ 5 ^ m := le_trans (by norm_num : 25 = 5 ^ 2).le (Nat.pow_le_pow_right (by norm_num) hm2)
    omega
  subst hm_eq1
  have : 2 ^ 19 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  norm_num at heq this
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a369615.main := by
  intro h1 h2 h3 q hq
  by_contra hgt
  push Not at hgt
  rcases hq with ⟨hpp, hp_sub, hp_add⟩
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, hk, rfl⟩ := hpp
  by_cases hp2 : p = 2
  · subst hp2
    have hodd1 : Odd (2 ^ k - 1) := by
      have hev : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
      obtain ⟨t, ht⟩ := hev
      refine ⟨t - 1, ?_⟩
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
      omega
    have hodd2 : Odd (2 ^ k + 1) := by
      have hev : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
      obtain ⟨t, ht⟩ := hev
      exact ⟨t, by omega⟩
    rw [oddPart_of_odd hodd1] at hp_sub
    rw [oddPart_of_odd hodd2] at hp_add
    have hnd3 : ¬ 3 ∣ 2 ^ k := by
      intro hd
      have := Nat.prime_three.dvd_of_dvd_pow hd
      norm_num at this
    have hdiv3 : 3 ∣ 2 ^ k - 1 ∨ 3 ∣ 2 ^ k + 1 := by omega
    rcases hdiv3 with hd | hd
    · rcases hp_sub.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
    · rcases hp_add.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
  · by_cases hp3 : p = 3
    · subst hp3
      have hk14 : 14 ≤ k := by
        by_contra hlt
        have hle : k ≤ 13 := by omega
        have : 3 ^ k ≤ 3 ^ 13 := Nat.pow_le_pow_right (by norm_num) hle
        norm_num at this
        omega
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | hodd
      · have hm7 : 7 ≤ m := by omega
        have hfact : 3 ^ (m + m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
          have h1m : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
          zify [h1m, Nat.one_le_pow (m + m) 3 (by norm_num)]
          rw [pow_add]
          ring
        have hne1 : 3 ^ m - 1 ≠ 0 := by
          have : 3 ≤ 3 ^ m := le_trans (by norm_num : 3 = 3 ^ 1).le (Nat.pow_le_pow_right (by norm_num) (by omega))
          omega
        have hprod : oddPart (3 ^ (m + m) - 1) = oddPart (3 ^ m - 1) * oddPart (3 ^ m + 1) := by
          rw [hfact]
          exact oddPart_mul hne1 (by positivity)
        rw [hprod] at hp_sub
        rcases hp_sub.eq_one_or_self_of_dvd (oddPart (3 ^ m - 1)) (dvd_mul_right _ _) with h | h
        · exact three_pow_sub_one_not_pow_two (by omega) h
        · have hpos : 0 < oddPart (3 ^ m - 1) := by
            obtain ⟨t, ht⟩ := oddPart_odd hne1
            omega
          have hright : oddPart (3 ^ m + 1) = 1 := by nlinarith
          exact three_pow_add_one_not_pow_two (by omega) hright
      · have hk15 : 15 ≤ k := by
          obtain ⟨j, rfl⟩ := hodd
          omega
        have hmod8 : 3 ^ k % 8 = 3 := by
          obtain ⟨j, rfl⟩ := hodd
          have hsq : 3 ^ (2 * j) % 8 = 1 := by
            rw [pow_mul]
            simpa using nine_pow_mod_eight j
          rw [pow_succ]
          omega
        have hsub : oddPart (3 ^ k - 1) = (3 ^ k - 1) / 2 := by
          apply oddPart_eq_of_eq_mul_pow_two (a := 1)
          · rw [Nat.odd_iff]; omega
          · omega
        have hadd : oddPart (3 ^ k + 1) = (3 ^ k + 1) / 4 := by
          apply oddPart_eq_of_eq_mul_pow_two (a := 2)
          · rw [Nat.odd_iff]; omega
          · omega
        rw [hsub] at hp_sub
        rw [hadd] at hp_add
        exact h1 k hk15 hodd ⟨hp_sub, hp_add⟩
    · have hnd3 : ¬ 3 ∣ p ^ k := by
        intro hd
        have h3p : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow hd
        rcases hp.eq_one_or_self_of_dvd 3 h3p with h | h
        · omega
        · exact hp3 h.symm
      have hdiv3 : 3 ∣ p ^ k - 1 ∨ 3 ∣ p ^ k + 1 := by omega
      rcases hdiv3 with hd3 | hd3
      · have h3op : 3 ∣ oddPart (p ^ k - 1) := three_dvd_oddPart (by omega) hd3
        have hop3 : oddPart (p ^ k - 1) = 3 := by
          rcases hp_sub.eq_one_or_self_of_dvd 3 h3op with h | h <;> omega
        set a := (p ^ k - 1).factorization 2
        have hmul : 3 * 2 ^ a = p ^ k - 1 := by
          have := oddPart_mul_pow_two (show p ^ k - 1 ≠ 0 by omega)
          rwa [hop3] at this
        have hqeq : p ^ k = 3 * 2 ^ a + 1 := by omega
        have ha19 : 19 ≤ a := by
          by_contra hlt
          have hle : a ≤ 18 := by omega
          have : 2 ^ a ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hle
          norm_num at this
          omega
        have hadd_eq : p ^ k + 1 = (3 * 2 ^ (a - 1) + 1) * 2 ^ 1 := by
          have : 2 ^ a = 2 ^ (a - 1) * 2 := by
            rw [← pow_succ, show a - 1 + 1 = a by omega]
          omega
        have hodd_a1 : Odd (3 * 2 ^ (a - 1) + 1) := by
          have hev : Even (2 ^ (a - 1)) := even_two.pow_of_ne_zero (by omega)
          obtain ⟨t, ht⟩ := hev
          exact ⟨3 * t, by omega⟩
        have hop_add : oddPart (p ^ k + 1) = 3 * 2 ^ (a - 1) + 1 :=
          oddPart_eq_of_eq_mul_pow_two hodd_a1 hadd_eq
        rw [hop_add] at hp_add
        have hppq : IsPrimePow (3 * 2 ^ a + 1) := by
          rw [← hqeq]
          exact hp.isPrimePow.pow (by omega)
        have hmod := two_pow_mod_five a
        have hmod1 := two_pow_mod_five (a - 1)
        by_cases ha0 : a % 4 = 0
        · have hd5 : 5 ∣ 3 * 2 ^ (a - 1) + 1 := by
            have := hmod1.2.2.2 (by omega)
            omega
          have hgt5 : 5 < 3 * 2 ^ (a - 1) + 1 := by
            have : 2 ^ 18 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
            norm_num at this; omega
          rcases hp_add.eq_one_or_self_of_dvd 5 hd5 with h | h <;> omega
        · by_cases ha3 : a % 4 = 3
          · have hd5 : 5 ∣ p ^ k := by
              have := hmod.2.2.2 ha3
              omega
            have h5p : 5 ∣ p := Nat.prime_five.dvd_of_dvd_pow hd5
            have hp5 : p = 5 := by
              rcases hp.eq_one_or_self_of_dvd 5 h5p with h | h <;> omega
            subst hp5
            exact five_pow_ne_three_mul_two_pow_add_one ha19 hqeq
          · exact h2 a ha19 (by omega) ⟨hppq, hp_add⟩
      · have h3op : 3 ∣ oddPart (p ^ k + 1) := three_dvd_oddPart (by positivity) hd3
        have hop3 : oddPart (p ^ k + 1) = 3 := by
          rcases hp_add.eq_one_or_self_of_dvd 3 h3op with h | h <;> omega
        set a := (p ^ k + 1).factorization 2
        have hmul : 3 * 2 ^ a = p ^ k + 1 := by
          have := oddPart_mul_pow_two (show p ^ k + 1 ≠ 0 by positivity)
          rwa [hop3] at this
        have hqeq : p ^ k = 3 * 2 ^ a - 1 := by omega
        have ha19 : 19 ≤ a := by
          by_contra hlt
          have hle : a ≤ 18 := by omega
          have : 2 ^ a ≤ 2 ^ 18 := Nat.pow_le_pow_right (by norm_num) hle
          norm_num at this
          omega
        have hsub_eq : p ^ k - 1 = (3 * 2 ^ (a - 1) - 1) * 2 ^ 1 := by
          have : 2 ^ a = 2 ^ (a - 1) * 2 := by
            rw [← pow_succ, show a - 1 + 1 = a by omega]
          have : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow (a - 1) 2 (by norm_num)
          omega
        have hodd_a1 : Odd (3 * 2 ^ (a - 1) - 1) := by
          have hev : Even (2 ^ (a - 1)) := even_two.pow_of_ne_zero (by omega)
          obtain ⟨t, ht⟩ := hev
          have : 1 ≤ 2 ^ (a - 1) := Nat.one_le_pow (a - 1) 2 (by norm_num)
          exact ⟨3 * t - 1, by omega⟩
        have hop_sub : oddPart (p ^ k - 1) = 3 * 2 ^ (a - 1) - 1 :=
          oddPart_eq_of_eq_mul_pow_two hodd_a1 hsub_eq
        rw [hop_sub] at hp_sub
        have hppq : IsPrimePow (3 * 2 ^ a - 1) := by
          rw [← hqeq]
          exact hp.isPrimePow.pow (by omega)
        have hmod := two_pow_mod_five a
        have hmod1 := two_pow_mod_five (a - 1)
        by_cases ha1 : a % 4 = 1
        · have hd5 : 5 ∣ p ^ k := by
            have := hmod.2.1 ha1
            omega
          have h5p : 5 ∣ p := Nat.prime_five.dvd_of_dvd_pow hd5
          have hp5 : p = 5 := by
            rcases hp.eq_one_or_self_of_dvd 5 h5p with h | h <;> omega
          subst hp5
          have h5mod4 : 5 ^ k % 4 = 1 := five_pow_mod_four k
          have hd4 : 4 ∣ 2 ^ a := by
            have : 2 ^ 2 ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
            simpa using this
          obtain ⟨t, ht⟩ := hd4
          omega
        · by_cases ha2 : a % 4 = 2
          · have hd5 : 5 ∣ 3 * 2 ^ (a - 1) - 1 := by
              have := hmod1.2.1 (by omega)
              omega
            have hgt5 : 5 < 3 * 2 ^ (a - 1) - 1 := by
              have : 2 ^ 18 ≤ 2 ^ (a - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
              norm_num at this; omega
            rcases hp_sub.eq_one_or_self_of_dvd 5 hd5 with h | h <;> omega
          · exact h3 a ha19 (by omega) ⟨hppq, hp_sub⟩

end OMA.R_oeis_a369615_R1
