import OMAStatements.S_oeis_a247821

-- Reduction oeis-a247821.R1 of A247821: Numbers k such that sigma(sigma(2k-1)) is a prime p.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Write `m = 2 k - 1` (odd) and `s = σ(m)`. Suppose `σ(s)` is prime.

* `σ` is multiplicative and `σ(x) = 1` only for `x = 1`, so `σ(s)` prime forces `s = r ^ e`
  with `r` prime and `e ≥ 1` (proved below).
* `r = 2`: `σ(2 ^ e) = 2 ^ (e + 1) - 1`, a Mersenne number. Done (this is every known case).
* `r` odd: `σ(r ^ e) = 1 + r + ... + r ^ e ≡ e + 1 (mod 2)`, and it is at least `3`, so `e` odd
  would make it an even number above `2`. Hence `e` is even (proved below).
* What is left is an odd `r ^ e` with `e` even (an odd square) equal to `σ(m)`:
  * `m` an odd prime power: this is H1. By Ljunggren's theorem on `(x ^ n - 1)/(x - 1) = y ^ 2`
    the only odd case is `σ(3 ^ 4) = 121 = 11 ^ 2`, and `σ(121) = 133 = 7 * 19`.
  * `m > 1` odd and not a prime power: this is H2 (the open core).
-/

namespace OMA.R_oeis_a247821_R1

/-- Odd prime power `m = p ^ a` with `σ(m)` an even power of an odd prime `r`. -/
def H1 : Prop := ∀ p a r e : ℕ, p.Prime → Odd p → r.Prime → Odd r → Even e →
    ArithmeticFunction.sigma 1 (p ^ a) = r ^ e → ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

/-- Odd `m > 1` that is not a prime power, with `σ(m)` an even power of an odd prime `r`. -/
def H2 : Prop := ∀ m r e : ℕ, Odd m → 1 < m → ¬ IsPrimePow m → r.Prime → Odd r → Even e →
    ArithmeticFunction.sigma 1 m = r ^ e → ¬ (ArithmeticFunction.sigma 1 (r ^ e)).Prime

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

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247821.main := by
  intro hH1 hH2 k hk hprime
  simp only [← ArithmeticFunction.sigma_one_apply] at hprime ⊢
  generalize hmdef : 2 * k - 1 = m at hprime ⊢
  have hm : Odd m := ⟨k - 1, by omega⟩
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
    have hre : 1 < r ^ e := Nat.one_lt_pow he.ne' hr.one_lt
    by_cases hm1 : m = 1
    · rw [hm1, ArithmeticFunction.sigma_one] at hs
      omega
    by_cases hpm : IsPrimePow m
    · obtain ⟨p, a, hp, ha, hpa⟩ := (isPrimePow_nat_iff m).mp hpm
      have hpo : Odd p := by
        rcases hp.eq_two_or_odd with h2 | h2
        · exfalso
          subst h2
          have h2m : 2 ∣ m := hpa ▸ dvd_pow_self 2 ha.ne'
          rcases hm with ⟨i, hi⟩
          omega
        · exact Nat.odd_iff.mpr h2
      exact hH1 p a r e hp hpo hr hro' hee (by rw [hpa]; exact hs) hprime
    · have hm0 : m ≠ 0 := by
        rintro rfl
        exact absurd hm (by decide)
      exact hH2 m r e hm (by omega) hpm hr hro' hee hs hprime

end OMA.R_oeis_a247821_R1
