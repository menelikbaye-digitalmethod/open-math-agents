import OMAStatements.S_oeis_a074386

/-!
# Reduction R1 for oeis-a074386

Suppose `σ(k) = r ^ 2` with `r` prime. Write `k = p ^ v * m` with `p` the least prime
factor and `p ∤ m`. If `m = 1`, `k` is a prime power: this is `H1` (the equation
`σ(q ^ a) = r ^ 2`, a Nagell–Ljunggren type equation). Otherwise `σ(k) = σ(p ^ v) σ(m)`
with both factors at least `3`, so both equal `r`. Then `σ(m) = r` is prime, which forces
`m = q ^ w` for a prime `q ≠ p`. `H2` is the remaining case: two distinct prime powers
with the same prime value of `σ`. The converse is computed here.
-/

namespace OMA.R_oeis_a074386_R1

/-- Prime powers whose `σ` is the square of a prime. -/
def H1 : Prop :=
  ∀ q a r : ℕ, q.Prime → 1 ≤ a → r.Prime → ArithmeticFunction.sigma 1 (q ^ a) = r ^ 2 →
    q ^ a = 3 ∨ q ^ a = 81

/-- Two coprime prime powers with the same prime value of `σ`. -/
def H2 : Prop :=
  ∀ p q v w r : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ v → 1 ≤ w → r.Prime →
    ArithmeticFunction.sigma 1 (p ^ v) = r → ArithmeticFunction.sigma 1 (q ^ w) = r →
    p ^ v * q ^ w = 400

theorem sigma_ge (m : ℕ) (hm : 2 ≤ m) : m + 1 ≤ ArithmeticFunction.sigma 1 m := by
  rw [ArithmeticFunction.sigma_one_apply]
  have hsub : ({1, m} : Finset ℕ) ⊆ m.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.one_mem_divisors.mpr (by omega)
    · exact Nat.mem_divisors_self _ (by omega)
  have := Finset.sum_le_sum_of_subset (f := fun d => d) hsub
  rw [Finset.sum_pair (by omega)] at this
  omega

/-- `k = p ^ v * m` with `p` the least prime factor of `k` and `p ∤ m`. -/
theorem split (k : ℕ) (hk : 2 ≤ k) : ∃ p v m : ℕ, p.Prime ∧ 1 ≤ v ∧ m ≠ 0 ∧
    Nat.Coprime p m ∧ k = p ^ v * m := by
  have hp : k.minFac.Prime := Nat.minFac_prime (by omega)
  have hpk : k.minFac ∣ k := Nat.minFac_dvd k
  refine ⟨k.minFac, k.factorization k.minFac, k / k.minFac ^ k.factorization k.minFac, hp,
    hp.factorization_pos_of_dvd (by omega) hpk, ?_, Nat.coprime_ordCompl hp (by omega),
    (Nat.ordProj_mul_ordCompl_eq_self k k.minFac).symm⟩
  intro h0
  have := Nat.ordProj_mul_ordCompl_eq_self k k.minFac
  rw [h0, mul_zero] at this
  omega

theorem two_le_pow {p v : ℕ} (hp : p.Prime) (hv : 1 ≤ v) : 2 ≤ p ^ v :=
  calc 2 ≤ p := hp.two_le
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ v := Nat.pow_le_pow_right hp.pos hv

/-- If `σ(m)` is prime then `m` is a prime power. -/
theorem prime_pow_of_sigma_prime (m : ℕ) (hm : 2 ≤ m) (hs : (ArithmeticFunction.sigma 1 m).Prime) :
    ∃ q w : ℕ, q.Prime ∧ 1 ≤ w ∧ m = q ^ w := by
  obtain ⟨q, w, u, hq, hw, hu0, hcop, rfl⟩ := split m hm
  by_cases hu1 : u = 1
  · exact ⟨q, w, hq, hw, by rw [hu1, mul_one]⟩
  · exfalso
    have hu2 : 2 ≤ u := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hu0, hu1⟩
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left w)] at hs
    have ha : 3 ≤ ArithmeticFunction.sigma 1 (q ^ w) := by
      have h1 := sigma_ge _ (two_le_pow hq hw)
      have h2 := two_le_pow hq hw
      linarith
    have hb := sigma_ge _ hu2
    rcases Nat.prime_mul_iff.mp hs with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h] at hb; omega
    · rw [h] at ha; omega

theorem sigma_pp (p i : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ i) = ∑ k ∈ Finset.range (i + 1), p ^ k :=
  ArithmeticFunction.sigma_one_apply_prime_pow hp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a074386.main := by
  intro h1 h2 k
  constructor
  · rintro ⟨r, hr, hσ⟩
    rcases Nat.lt_or_ge k 2 with hk | hk
    · exfalso
      interval_cases k
      · simp at hσ
        have : r = 0 := by simpa using hσ.symm
        exact hr.ne_zero this
      · simp at hσ
        have : r = 1 := by
          have h' : r ^ 2 = 1 ^ 2 := by rw [← hσ]; norm_num
          exact Nat.pow_left_injective (by norm_num) h'
        exact hr.ne_one this
    · obtain ⟨p, v, m, hp, hv, hm0, hcop, rfl⟩ := split k hk
      by_cases hm1 : m = 1
      · subst hm1
        rw [mul_one] at hσ ⊢
        rcases h1 p v r hp hv hr hσ with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · have hm2 : 2 ≤ m := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩
        rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left v)] at hσ
        have ha : 3 ≤ ArithmeticFunction.sigma 1 (p ^ v) := by
          have h1 := sigma_ge _ (two_le_pow hp hv)
          have h2 := two_le_pow hp hv
          linarith
        have hb := sigma_ge _ hm2
        have hdvd : ArithmeticFunction.sigma 1 (p ^ v) ∣ r ^ 2 := ⟨_, hσ.symm⟩
        obtain ⟨i, hi, hAi⟩ := (Nat.dvd_prime_pow hr).mp hdvd
        have hr2 := hr.two_le
        have hA : ArithmeticFunction.sigma 1 (p ^ v) = r := by
          interval_cases i
          · rw [pow_zero] at hAi; omega
          · simpa using hAi
          · exfalso
            rw [hAi] at hσ
            have hpos : 0 < r ^ 2 := by positivity
            have : ArithmeticFunction.sigma 1 m = 1 := by
              have h' : r ^ 2 * ArithmeticFunction.sigma 1 m = r ^ 2 * 1 := by rw [hσ, mul_one]
              exact Nat.eq_of_mul_eq_mul_left hpos h'
            omega
        have hB : ArithmeticFunction.sigma 1 m = r := by
          rw [hA, sq] at hσ
          exact Nat.eq_of_mul_eq_mul_left hr.pos hσ
        obtain ⟨q, w, hq, hw, rfl⟩ := prime_pow_of_sigma_prime m hm2 (hB ▸ hr)
        have hpq : p ≠ q := by
          rintro rfl
          have : p ∣ p ^ w := dvd_pow_self p (by omega)
          have := Nat.Coprime.eq_one_of_dvd hcop this
          exact hp.ne_one this
        exact Or.inr (Or.inr (h2 p q v w r hp hq hpq hv hw hr hA hB))
  · rintro (rfl | rfl | rfl)
    · refine ⟨2, Nat.prime_two, ?_⟩
      have := sigma_pp 3 1 Nat.prime_three
      simp [Finset.sum_range_succ] at this
      rw [this]; norm_num
    · refine ⟨11, by norm_num, ?_⟩
      have := sigma_pp 3 4 Nat.prime_three
      simp [Finset.sum_range_succ] at this
      rw [this]; norm_num
    · refine ⟨31, by norm_num, ?_⟩
      have h16 := sigma_pp 2 4 Nat.prime_two
      have h25 := sigma_pp 5 2 (by norm_num)
      simp [Finset.sum_range_succ] at h16 h25
      have hc : Nat.Coprime (2 ^ 4) (5 ^ 2) := by norm_num
      rw [show (400 : ℕ) = 2 ^ 4 * 5 ^ 2 by norm_num,
        ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc]
      simp only [Nat.reducePow] at h16 h25 ⊢
      rw [h16, h25]; norm_num

end OMA.R_oeis_a074386_R1
