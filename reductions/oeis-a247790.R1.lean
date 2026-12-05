import OMAStatements.S_oeis_a247790

-- Reduction oeis-a247790.R1 of A247790: Primes p such that sigma(sigma(2p-1)) is a prime.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Let `p` be prime, `m = 2 p - 1` (odd, at least `3`) and `s = σ(m)`. Suppose `σ(s)` is prime.

* `σ` is multiplicative and `σ(x) = 1` only for `x = 1`, so `σ(s)` prime forces `s = r ^ e`
  with `r` prime and `e ≥ 1` (proved below).
* `r = 2`: `σ(2 ^ e) = 2 ^ (e + 1) - 1`, a Mersenne number. Done (this is every known case).
* `r` odd: `σ(r ^ e) = 1 + r + ... + r ^ e ≡ e + 1 (mod 2)` and it is at least `3`, so `e` is
  even (proved below). Also `σ(m) = r ^ e` is odd.
* For an odd prime `t`, `σ(t ^ a) ≡ a + 1 (mod 2)`, so `σ(t ^ a)` odd forces `a` even. By
  multiplicativity and induction, an odd `m` with `σ(m)` odd is a perfect square (proved below).
  In particular `2 p - 1` prime (and every odd prime power with odd exponent) is ruled out.
* What is left, with `r` odd and `e` even:
  * `2 p - 1 = t ^ a` with `t` an odd prime and `a ≥ 2` even: this is H1. By Ljunggren's
    theorem on `(x ^ n - 1)/(x - 1) = y ^ 2` the only odd case of `σ(t ^ a)` a square is
    `σ(3 ^ 4) = 121 = 11 ^ 2` (here `81 = 2 * 41 - 1`), and `σ(121) = 133 = 7 * 19` is not prime.
  * `2 p - 1 = n ^ 2` with `n > 1` odd and not a prime power: this is H2 (the open core).
-/

namespace OMA.R_oeis_a247790_R1

/-- `2 p - 1` an odd prime power with even exponent, `σ` of it an even power of an odd prime. -/
def H1 : Prop := ∀ p t a r e : ℕ, p.Prime → t.Prime → Odd t → 0 < a → Even a → r.Prime → Odd r →
    Even e → 2 * p - 1 = t ^ a → ArithmeticFunction.sigma 1 (t ^ a) = r ^ e →
    ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

/-- `2 p - 1 = n ^ 2` with `n > 1` odd and not a prime power, `σ(n ^ 2)` an even power of an
odd prime `r`. -/
def H2 : Prop := ∀ p n r e : ℕ, p.Prime → Odd n → 1 < n → ¬ IsPrimePow n → r.Prime → Odd r →
    Even e → 2 * p - 1 = n ^ 2 → ArithmeticFunction.sigma 1 (n ^ 2) = r ^ e →
    ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

/-- If `σ(s)` is prime then `s` is a prime power `p ^ v` with `v ≥ 1`. -/
lemma sigma_prime_pow (s : ℕ) (h : (ArithmeticFunction.sigma 1 s).Prime) :
    ∃ p v : ℕ, p.Prime ∧ 0 < v ∧ s = p ^ v := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at h
    exact Nat.not_prime_zero h
  have hs1 : s ≠ 1 := by
    rintro rfl
    rw [ArithmeticFunction.sigma_one] at h
    exact Nat.not_prime_one h
  have hp : s.minFac.Prime := Nat.minFac_prime hs1
  obtain ⟨v, t, hpt, hst⟩ := Nat.exists_eq_pow_mul_and_not_dvd hs0 s.minFac hp.one_lt.ne'
  have hcop : Nat.Coprime (s.minFac ^ v) t :=
    Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
  have h' := h
  rw [hst, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    Nat.prime_mul_iff] at h'
  rcases h' with ⟨_, ht⟩ | ⟨_, hv⟩
  · rw [ArithmeticFunction.sigma_eq_one_iff] at ht
    rw [ht, mul_one] at hst
    refine ⟨s.minFac, v, hp, ?_, hst⟩
    rcases Nat.eq_zero_or_pos v with hv | hv
    · exfalso
      rw [hv, pow_zero] at hst
      exact hs1 hst
    · exact hv
  · rw [ArithmeticFunction.sigma_eq_one_iff] at hv
    exfalso
    apply hpt
    rw [hv, one_mul] at hst
    rw [← hst]
    exact Nat.minFac_dvd s

/-- `1 + 2 + ... + 2 ^ (n - 1) + 1 = 2 ^ n`. -/
lemma geom2 (n : ℕ) : ∑ k ∈ Finset.range n, 2 ^ k + 1 = 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- For odd `r`, `1 + r + ... + r ^ (n - 1) ≡ n (mod 2)`. -/
lemma sum_pow_mod_two (r : ℕ) (hr : Odd r) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := Nat.odd_iff.mp (Odd.pow hr : Odd (r ^ n))
    omega

/-- For an odd prime `t`, if `σ(t ^ v)` is odd then `v` is even. -/
lemma even_of_odd_sigma (t v : ℕ) (ht : t.Prime) (hto : Odd t)
    (h : Odd (ArithmeticFunction.sigma 1 (t ^ v))) : Even v := by
  have hpar := sum_pow_mod_two t hto (v + 1)
  rw [← ArithmeticFunction.sigma_one_apply_prime_pow ht] at hpar
  have h1 := Nat.odd_iff.mp h
  exact Nat.even_iff.mpr (by omega)

/-- An odd number whose `σ` is odd is a perfect square. -/
lemma odd_sigma_sq : ∀ m : ℕ, Odd m → Odd (ArithmeticFunction.sigma 1 m) → ∃ n, m = n ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hs
    by_cases hm1 : m = 1
    · exact ⟨1, by rw [hm1]; norm_num⟩
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact absurd hm (by decide)
    have hp : m.minFac.Prime := Nat.minFac_prime hm1
    have hpo : Odd m.minFac := hm.of_dvd_nat (Nat.minFac_dvd m)
    obtain ⟨v, t, hpt, hst⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm0 m.minFac hp.one_lt.ne'
    have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
    generalize m.minFac = q at hp hpo hpt hst hdvd
    subst hst
    have hcop : Nat.Coprime (q ^ v) t :=
      Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).2 hpt)
    rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, Nat.odd_mul] at hs
    obtain ⟨hs1, hs2⟩ := hs
    have hv : Even v := even_of_odd_sigma q v hp hpo hs1
    have hv0 : 0 < v := by
      rcases Nat.eq_zero_or_pos v with h | h
      · exfalso
        apply hpt
        rw [h, pow_zero, one_mul] at hdvd
        exact hdvd
      · exact h
    have hto : Odd t := (Nat.odd_mul.mp hm).2
    have ht0 : 0 < t := hto.pos
    have hqv : 1 < q ^ v := Nat.one_lt_pow hv0.ne' hp.one_lt
    have htlt : t < q ^ v * t := by nlinarith
    obtain ⟨n, rfl⟩ := ih t htlt hto hs2
    obtain ⟨j, rfl⟩ := hv
    exact ⟨q ^ j * n, by ring⟩

/-- For an odd prime `r`, if `σ(r ^ e)` is prime then `e` is even. -/
lemma even_exp (r e : ℕ) (hr : r.Prime) (hro : Odd r)
    (h : (ArithmeticFunction.sigma 1 (r ^ e)).Prime) : Even e := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  obtain ⟨j, rfl⟩ := hodd
  have hpar := sum_pow_mod_two r hro (2 * j + 1 + 1)
  rw [← ArithmeticFunction.sigma_one_apply_prime_pow hr] at hpar
  have h2 : 2 ∣ ArithmeticFunction.sigma 1 (r ^ (2 * j + 1)) := by omega
  have hbig : 3 ≤ ArithmeticFunction.sigma 1 (r ^ (2 * j + 1)) := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hr]
    have h3 : 3 ≤ r := by
      rcases hr.eq_two_or_odd' with h | h
      · subst h
        exact absurd hro (by decide)
      · have := hr.two_le
        rcases h with ⟨i, hi⟩
        omega
    have hle : r ^ (2 * j + 1) ≤ ∑ k ∈ Finset.range (2 * j + 1 + 1), r ^ k :=
      Finset.single_le_sum (f := fun k => r ^ k) (fun _ _ => Nat.zero_le _)
        (Finset.self_mem_range_succ _)
    have hpow : r ≤ r ^ (2 * j + 1) := Nat.le_self_pow (by omega) r
    omega
  rcases (Nat.Prime.eq_one_or_self_of_dvd h 2 h2) with h' | h'
  · omega
  · omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247790.main := by
  intro hH1 hH2 p hp hprime
  unfold OMA.S_oeis_a247790.q at hprime ⊢
  have hp2 := hp.two_le
  generalize hmdef : 2 * p - 1 = m at hprime ⊢
  have hm : Odd m := ⟨p - 1, by omega⟩
  have hm3 : 3 ≤ m := by omega
  obtain ⟨r, e, hr, he, hs⟩ := sigma_prime_pow _ hprime
  rw [hs] at hprime ⊢
  rcases hr.eq_two_or_odd with rfl | hro
  · refine ⟨e + 1, ?_⟩
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    have := geom2 (e + 1)
    omega
  · exfalso
    have hro' : Odd r := Nat.odd_iff.mpr hro
    have hee : Even e := even_exp r e hr hro' hprime
    have hsodd : Odd (ArithmeticFunction.sigma 1 m) := by
      rw [hs]
      exact hro'.pow
    by_cases hpm : IsPrimePow m
    · obtain ⟨t, a, ht, ha, hta⟩ := (isPrimePow_nat_iff m).mp hpm
      have hto : Odd t := hm.of_dvd_nat (by rw [← hta]; exact dvd_pow_self t ha.ne')
      have hae : Even a := even_of_odd_sigma t a ht hto (by rw [hta]; exact hsodd)
      exact hH1 p t a r e hp ht hto ha hae hr hro' hee (hmdef.trans hta.symm)
        (by rw [hta]; exact hs) hprime
    · obtain ⟨n, hn⟩ := odd_sigma_sq m hm hsodd
      have hno : Odd n := by
        rw [hn] at hm
        rcases Nat.even_or_odd n with h | h
        · exfalso
          rw [pow_two] at hm
          exact (Nat.not_even_iff_odd.mpr hm) (h.mul_right n)
        · exact h
      have hn1 : 1 < n := by
        rcases Nat.lt_or_ge 1 n with h | h
        · exact h
        · exfalso
          have : n ^ 2 ≤ 1 ^ 2 := Nat.pow_le_pow_left h 2
          omega
      have hnpp : ¬ IsPrimePow n := fun h => hpm (by rw [hn]; exact h.pow two_ne_zero)
      exact hH2 p n r e hp hno hn1 hnpp hr hro' hee (hmdef.trans hn)
        (by rw [← hn]; exact hs) hprime

end OMA.R_oeis_a247790_R1
