import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2

-- Reduction PerfectNumbers.odd_perfect_number_conjecture.R2.H2.R2 of step PerfectNumbers.odd_perfect_number_conjecture.R2.H2
-- Credit: @marbin2050

/-!
The three remaining branches are distinguished by the first missing prime among 3, 5, and 7.
The divisor-sum product forces local restrictions on every prime exponent. In the 3-free
branch these give an explicit residue modulo 3. In the branch divisible by 15, abundant
divisors exclude 11 together with 13, 17, or 19, and exclude 13, 17, and 19 together.
The hypotheses below are the unresolved exclusions after these restrictions.
-/

namespace OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2

lemma perfect_sigma_product (n : ℕ) (hn : Nat.Perfect n) :
    (∏ p ∈ n.primeFactors, ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) = 2 * n := by
  calc
    _ = ArithmeticFunction.sigma 1 n := by
      symm
      simpa only [mul_one] using
        (ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
          (k := 1) (ne_of_gt hn.2))
    _ = ∑ d ∈ n.divisors, d := ArithmeticFunction.sigma_one_apply n
    _ = 2 * n := (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

lemma three_mod_four_prime_square_dvd (n p : ℕ) (hn : Nat.Perfect n) (hnodd : Odd n)
    (hp : p.Prime) (hp4 : p % 4 = 3) (hpd : p ∣ n) : p ^ 2 ∣ n := by
  apply (hp.pow_dvd_iff_le_factorization (ne_of_gt hn.2)).mpr
  have hepos := (hp.dvd_iff_one_le_factorization (ne_of_gt hn.2)).mp hpd
  by_contra he
  have he1 : n.factorization p = 1 := by omega
  have hp_mem := hp.mem_primeFactors hpd (ne_of_gt hn.2)
  have hsumdvd : (∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) ∣ 2 * n := by
    rw [← perfect_sigma_product n hn]
    exact Finset.dvd_prod_of_mem (fun p => ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i) hp_mem
  have hp1dvd : p + 1 ∣ 2 * n := by
    simpa [he1, Finset.sum_range_succ, Nat.add_comm] using hsumdvd
  have h4 : 4 ∣ p + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  obtain ⟨k, hk⟩ := dvd_trans h4 hp1dvd
  exact hnodd.not_two_dvd_nat ⟨k, by omega⟩

lemma divisor_sum_le_two_mul {D n : ℕ} (hn : Nat.Perfect n) (hD : D ∣ n) :
    ∑ d ∈ D.divisors, d ≤ 2 * D := by
  by_contra hc
  have hAbD : Nat.Abundant D := Nat.abundant_iff_sum_divisors.mpr (by omega)
  have hAbn : Nat.Abundant n := hAbD.of_dvd hD (ne_of_gt hn.2)
  have hcontra : n < ∑ d ∈ n.properDivisors, d := hAbn
  rw [hn.1] at hcontra
  omega

lemma sigma_prime (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  have h := ArithmeticFunction.sigma_one_apply_prime_pow (i := 1) hp
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

lemma sigma_nine : ArithmeticFunction.sigma 1 9 = 13 := by
  change ArithmeticFunction.sigma 1 (3 ^ 2) = 13
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
  norm_num [Finset.sum_range_succ]

lemma sigma_one_twenty_one : ArithmeticFunction.sigma 1 121 = 133 := by
  change ArithmeticFunction.sigma 1 (11 ^ 2) = 133
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
  norm_num [Finset.sum_range_succ]

lemma sigma_core_mul_prime (q : ℕ) (hq : q.Prime) (hcop : Nat.Coprime (9 * 5 * 121) q) :
    ArithmeticFunction.sigma 1 (9 * 5 * 121 * q) = 13 * 6 * 133 * (q + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (by decide : Nat.Coprime (9 * 5) 121),
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
      (by decide : Nat.Coprime 9 5),
    sigma_nine, sigma_one_twenty_one, sigma_prime 5 (by decide), sigma_prime q hq]

lemma excludes_small_primes (n : ℕ) (hn : Nat.Perfect n) (hnodd : Odd n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) (h11 : 11 ∣ n) :
    ∀ q : ℕ, (q = 7 ∨ q = 13 ∨ q = 17 ∨ q = 19) → ¬q ∣ n := by
  have hd9 : 9 ∣ n := by
    simpa using three_mod_four_prime_square_dvd n 3 hn hnodd (by decide) (by decide) h3
  have hd121 : 121 ∣ n := by
    simpa using three_mod_four_prime_square_dvd n 11 hn hnodd (by decide) (by decide) h11
  have hd45 : 9 * 5 ∣ n :=
    (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd hd9 h5
  have hdcore : 9 * 5 * 121 ∣ n :=
    (by decide : Nat.Coprime (9 * 5) 121).mul_dvd_of_dvd_of_dvd hd45 hd121
  intro q hq
  have hqprime : q.Prime := by
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  have hqcop : Nat.Coprime (9 * 5 * 121) q := by
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  have hqbig : 2 * (9 * 5 * 121 * q) < 13 * 6 * 133 * (q + 1) := by
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num
  intro hqn
  have hdD : 9 * 5 * 121 * q ∣ n := hqcop.mul_dvd_of_dvd_of_dvd hdcore hqn
  have hbound := divisor_sum_le_two_mul hn hdD
  rw [← ArithmeticFunction.sigma_one_apply, sigma_core_mul_prime q hqprime hqcop] at hbound
  omega

lemma excludes_thirteen_seventeen_nineteen (n : ℕ) (hn : Nat.Perfect n) (hnodd : Odd n)
    (h3 : 3 ∣ n) (h5 : 5 ∣ n) : ¬(13 ∣ n ∧ 17 ∣ n ∧ 19 ∣ n) := by
  rintro ⟨h13, h17, h19⟩
  have hd9 : 9 ∣ n := by
    simpa using three_mod_four_prime_square_dvd n 3 hn hnodd (by decide) (by decide) h3
  have hd45 : 9 * 5 ∣ n :=
    (by decide : Nat.Coprime 9 5).mul_dvd_of_dvd_of_dvd hd9 h5
  have hd585 : 9 * 5 * 13 ∣ n :=
    (by decide : Nat.Coprime (9 * 5) 13).mul_dvd_of_dvd_of_dvd hd45 h13
  have hd9945 : 9 * 5 * 13 * 17 ∣ n :=
    (by decide : Nat.Coprime (9 * 5 * 13) 17).mul_dvd_of_dvd_of_dvd hd585 h17
  have hdD : 9 * 5 * 13 * 17 * 19 ∣ n :=
    (by decide : Nat.Coprime (9 * 5 * 13 * 17) 19).mul_dvd_of_dvd_of_dvd hd9945 h19
  have hsigma : ArithmeticFunction.sigma 1 (9 * 5 * 13 * 17 * 19) = 13 * 6 * 14 * 18 * 20 := by
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (9 * 5 * 13 * 17) 19),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (9 * 5 * 13) 17),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime (9 * 5) 13),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (by decide : Nat.Coprime 9 5),
      sigma_nine, sigma_prime 5 (by decide), sigma_prime 13 (by decide),
      sigma_prime 17 (by decide), sigma_prime 19 (by decide)]
  have hbound := divisor_sum_le_two_mul hn hdD
  rw [← ArithmeticFunction.sigma_one_apply, hsigma] at hbound
  norm_num at hbound

theorem prime_dvd_geometric_sum_iff (r p a : ℕ) (hr : r.Prime) (_hp : p.Prime) :
    (r ∣ ∑ i ∈ Finset.range (a + 1), p ^ i) ↔
      p ≠ r ∧ (if p % r = 1 then r ∣ a + 1 else orderOf (p : ZMod r) ∣ a + 1) := by
  let : Fact r.Prime := ⟨hr⟩
  have hcast : (r ∣ ∑ i ∈ Finset.range (a + 1), p ^ i) ↔
      (∑ i ∈ Finset.range (a + 1), (p : ZMod r) ^ i) = 0 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rfl
  rw [hcast]
  by_cases hpr : p = r
  · subst p
    simp
  simp only [ne_eq, hpr, not_false_eq_true, true_and]
  have hone : (p : ZMod r) = 1 ↔ p % r = 1 := by
    simpa only [Nat.cast_one, Nat.mod_eq_of_lt hr.one_lt] using
      (ZMod.natCast_eq_natCast_iff' p 1 r)
  by_cases hp1 : p % r = 1
  · rw [if_pos hp1, hone.mpr hp1, one_geom_sum]
    exact ZMod.natCast_eq_zero_iff (a + 1) r
  · rw [if_neg hp1, orderOf_dvd_iff_pow_eq_one]
    have hx1 : (p : ZMod r) ≠ 1 := fun h => hp1 (hone.mp h)
    rw [geom_sum_eq hx1]
    simp [div_eq_zero_iff, sub_eq_zero, hx1]

lemma perfect_prime_factor_criterion
    (n r : ℕ) (hn : Nat.Perfect n) (hr : r.Prime) (hrodd : Odd r) :
    r ∣ n ↔ ∃ p ∈ n.primeFactors, p ≠ r ∧
      (if p % r = 1 then r ∣ n.factorization p + 1
        else orderOf (p : ZMod r) ∣ n.factorization p + 1) := by
  have hprod := perfect_sigma_product n hn
  have hrnot2 : ¬r ∣ 2 := by
    intro hd
    have heq := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd
    subst r
    norm_num at hrodd
  have hdouble : r ∣ 2 * n ↔ r ∣ n := by
    constructor
    · intro hd
      exact (hr.dvd_mul.mp hd).resolve_left hrnot2
    · intro hd
      exact dvd_mul_of_dvd_right hd 2
  calc
    r ∣ n ↔ r ∣ 2 * n := hdouble.symm
    _ ↔ r ∣ ∏ p ∈ n.primeFactors,
        ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i := by rw [hprod]
    _ ↔ ∃ p ∈ n.primeFactors,
        r ∣ ∑ i ∈ Finset.range (n.factorization p + 1), p ^ i :=
      hr.prime.dvd_finsetProd_iff _
    _ ↔ ∃ p ∈ n.primeFactors, p ≠ r ∧
        (if p % r = 1 then r ∣ n.factorization p + 1
          else orderOf (p : ZMod r) ∣ n.factorization p + 1) := by
      apply exists_congr
      intro p
      apply and_congr_right
      intro hp
      exact prime_dvd_geometric_sum_iff r p (n.factorization p) hr (Nat.prime_of_mem_primeFactors hp)

lemma missing_prime_restrictions (n r : ℕ) (hn : Nat.Perfect n)
    (hr : r.Prime) (hrodd : Odd r) (hmiss : ¬r ∣ n) :
    ∀ p ∈ n.primeFactors, p ≠ r ∧
      ¬(if p % r = 1 then r ∣ n.factorization p + 1
        else orderOf (p : ZMod r) ∣ n.factorization p + 1) := by
  intro p hpmem
  refine ⟨fun h => hmiss (h ▸ Nat.dvd_of_mem_primeFactors hpmem), ?_⟩
  intro hcond
  apply hmiss
  exact (perfect_prime_factor_criterion n r hn hr hrodd).mpr
    ⟨p, hpmem, fun h => hmiss (h ▸ Nat.dvd_of_mem_primeFactors hpmem), hcond⟩

lemma even_exponent_of_two_mod_three
    (n : ℕ) (h3 : ¬3 ∣ n)
    (criterion : 3 ∣ n ↔ ∃ p ∈ n.primeFactors, p ≠ 3 ∧
      (if p % 3 = 1 then 3 ∣ n.factorization p + 1
        else orderOf (p : ZMod 3) ∣ n.factorization p + 1))
    (p : ℕ) (hpmem : p ∈ n.primeFactors) (hpmod : p % 3 = 2) :
    Even (n.factorization p) := by
  have hpne : p ≠ 3 := by omega
  have hx : (p : ZMod 3) = -1 := by
    rw [← ZMod.natCast_mod p 3, hpmod]
    decide
  have hord : orderOf (p : ZMod 3) = 2 := by
    rw [hx]
    simp [orderOf_neg_one, ZMod.ringChar_zmod_n]
  by_contra heven
  have hodd := Nat.not_even_iff_odd.mp heven
  have htwo : 2 ∣ n.factorization p + 1 := hodd.add_one.two_dvd
  apply h3
  apply criterion.mpr
  exact ⟨p, hpmem, hpne, by simp [hpmod, hord, htwo]⟩

theorem three_free_residue_from_criterion (n : ℕ) (hn : n ≠ 0) (h3 : ¬3 ∣ n)
    (criterion : 3 ∣ n ↔ ∃ p ∈ n.primeFactors, p ≠ 3 ∧
      (if p % 3 = 1 then 3 ∣ n.factorization p + 1
        else orderOf (p : ZMod 3) ∣ n.factorization p + 1)) : n % 3 = 1 := by
  have hprod : ∀ p ∈ n.primeFactors, (p : ZMod 3) ^ n.factorization p = 1 := by
    intro p hpmem
    have hpmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
    rcases hpmod with hp0 | hp1 | hp2
    · exact False.elim (h3 (dvd_trans (Nat.dvd_of_mod_eq_zero hp0)
        (Nat.dvd_of_mem_primeFactors hpmem)))
    · rw [← ZMod.natCast_mod p 3, hp1]
      simp
    · have heven := even_exponent_of_two_mod_three n h3 criterion p hpmem hp2
      have hx : (p : ZMod 3) = -1 := by
        rw [← ZMod.natCast_mod p 3, hp2]
        decide
      rw [hx]
      exact heven.neg_one_pow
  have hncast : (n : ZMod 3) = 1 := by
    rw [Nat.prod_primeFactors_pow_factorization hn]
    push_cast
    exact Finset.prod_eq_one hprod
  have hmod := (ZMod.natCast_eq_natCast_iff' n 1 3).mp (by simpa using hncast)
  simpa using hmod

/-- The 3-free branch, with its forced residue and prime-exponent restrictions. -/
def H1 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → n % 3 = 1 →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 → Even (n.factorization p)) ∧
      (p % 3 = 1 → ¬3 ∣ n.factorization p + 1)) → False

/-- The branch divisible by 3, with all prime-power divisor sums avoiding 5. -/
def H2 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 3 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 5 ∧
      ¬(if p % 5 = 1 then 5 ∣ n.factorization p + 1
        else orderOf (p : ZMod 5) ∣ n.factorization p + 1)) → False

/-- The branch divisible by 15, with local restrictions at 7 and small abundant divisors excluded. -/
def H3 : Prop :=
  ∀ n : ℕ, Nat.Perfect n → Odd n → 3 ∣ n → 5 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 7 ∧
      ¬(if p % 7 = 1 then 7 ∣ n.factorization p + 1
        else orderOf (p : ZMod 7) ∣ n.factorization p + 1)) →
    (11 ∣ n → ¬13 ∣ n ∧ ¬17 ∣ n ∧ ¬19 ∣ n) →
    ¬(13 ∣ n ∧ 17 ∣ n ∧ 19 ∣ n) → False

theorem main : H1 → H2 → H3 → OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2.H2 := by
  intro h1 h2 h3 n hn h105
  by_contra heven
  have hodd := Nat.not_even_iff_odd.mp heven
  by_cases hthree : 3 ∣ n
  · by_cases hfive : 5 ∣ n
    · have hseven : ¬7 ∣ n := by
        intro hseven
        have h15 : 15 ∣ n :=
          (by decide : Nat.Coprime 3 5).mul_dvd_of_dvd_of_dvd hthree hfive
        exact h105 ((by decide : Nat.Coprime 15 7).mul_dvd_of_dvd_of_dvd h15 hseven)
      exact h3 n hn hodd hthree hfive
        (missing_prime_restrictions n 7 hn (by decide) (by decide) hseven)
        (fun h11 => ⟨excludes_small_primes n hn hodd hthree hfive h11 13 (by simp),
          excludes_small_primes n hn hodd hthree hfive h11 17 (by simp),
          excludes_small_primes n hn hodd hthree hfive h11 19 (by simp)⟩)
        (excludes_thirteen_seventeen_nineteen n hn hodd hthree hfive)
    · exact h2 n hn hodd hthree
        (missing_prime_restrictions n 5 hn (by decide) (by decide) hfive)
  · have hcrit := perfect_prime_factor_criterion n 3 hn (by decide) (by decide)
    apply h1 n hn hodd (three_free_residue_from_criterion n (ne_of_gt hn.2) hthree hcrit)
    intro p hp
    constructor
    · exact even_exponent_of_two_mod_three n hthree hcrit p hp
    · intro hpone
      simpa [hpone] using
        (missing_prime_restrictions n 3 hn (by decide) (by decide) hthree p hp).2

end OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2
