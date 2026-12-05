import OMAStatements.S_oeis_a069056

/-!
# A069056: from divisibility to a closed set of primes

Credit: @floleuerer

`S c n = ∏_{p ∣ n} (1 - p^c)` (proved below for every `n ≠ 0`). So `S c n ∣ n^c` forces every
prime factor of every `p^c - 1`, `p ∣ n`, to divide `n`: the prime factors of `n` form a finite
nonempty set `P` closed under `p ↦ prime factors of p^c - 1`. Such a `P` always contains `2`
(`p^c - 1` is even for odd `p`, and `2^c - 1 > 1`).

The two steps split on `3 ∈ P`. Without `3`, the closure forces strong restrictions, all
proved here: `c` is odd (else `3 ∣ 2^c - 1`), `3 ∤ c` (else `7 ∣ 2^c - 1` and `3 ∣ 7^c - 1`),
and every odd `p ∈ P` is `2 mod 3` (else `3 ∣ p - 1 ∣ p^c - 1`).
Conversely, a finite closed `P` for some `c ≥ 3` would give a counterexample
(`n = ∏_{p ∈ P} p^E` with `E` large), so the two steps together are equivalent to the problem.
-/

namespace OMA.R_oeis_a069056_R2

open ArithmeticFunction

/-- No finite set of primes containing `2` and `3` is closed under taking the prime factors
of `p^c - 1`, for any `c ≥ 3`. -/
def H1 : Prop :=
  ∀ c : ℕ, 3 ≤ c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ∈ P →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

/-- The same without `3`: then `c` is odd, `3 ∤ c`, and every odd prime of the set is
`2 mod 3`. -/
def H2 : Prop :=
  ∀ c : ℕ, 3 ≤ c → Odd c → ¬ 3 ∣ c → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → 3 ∉ P →
    (∀ p ∈ P, p ≠ 2 → p % 3 = 2) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P

theorem S_eq (c n : ℕ) (hn : n ≠ 0) :
    OMA.S_oeis_a069056.S c n = ∏ p ∈ n.primeFactors, (1 - (p : ℤ) ^ c) := by
  set g : ArithmeticFunction ℤ := pmul (moebius : ArithmeticFunction ℤ) (pow c : ArithmeticFunction ℤ)
  have hg : g.IsMultiplicative := isMultiplicative_moebius.intCast.pmul isMultiplicative_pow.natCast
  have hS : OMA.S_oeis_a069056.S c n = ((zeta : ArithmeticFunction ℤ) * g) n := by
    rw [coe_zeta_mul_apply]
    unfold OMA.S_oeis_a069056.S
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd)
    simp [g, pmul_apply, natCoe_apply, pow_apply, hd0, mul_comm]
  have hm : ((zeta : ArithmeticFunction ℤ) * g).IsMultiplicative := isMultiplicative_zeta.natCast.mul hg
  rw [hS, hm.multiplicative_factorization _ hn, Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun p hp => ?_
  have pp := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ n.factorization p := (pp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨k, hk'⟩ : ∃ k, n.factorization p = k + 1 := ⟨_, (Nat.sub_add_cancel hk).symm⟩
  rw [hk', coe_zeta_mul_apply, Nat.sum_divisors_prime_pow pp, Finset.sum_range_succ',
    Finset.sum_range_succ']
  have hz : ∀ i ∈ Finset.range k, g (p ^ (i + 1 + 1)) = 0 := by
    intro i _
    simp [g, pmul_apply, moebius_apply_prime_pow pp (by omega : i + 1 + 1 ≠ 0)]
  rw [Finset.sum_eq_zero hz]
  simp [g, pmul_apply, natCoe_apply, pow_apply, moebius_apply_prime pp, pp.ne_zero]
  ring

theorem bridge {c n p r : ℕ} (hn : n ≠ 0) (hdiv : OMA.S_oeis_a069056.S c n ∣ (n : ℤ) ^ c)
    (hp : p ∈ n.primeFactors) (hr : r.Prime) (hrp : r ∣ p ^ c - 1) : r ∣ n := by
  have h1 : (1 - (p : ℤ) ^ c) ∣ (n : ℤ) ^ c :=
    (Finset.dvd_prod_of_mem _ hp).trans ((S_eq c n hn) ▸ hdiv)
  have hp1 : 1 ≤ p ^ c := Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
  have h3 : ((p ^ c - 1 : ℕ) : ℤ) = (p : ℤ) ^ c - 1 := by push_cast [Nat.cast_sub hp1]; ring
  have h4 : (r : ℤ) ∣ 1 - (p : ℤ) ^ c := by
    rw [show 1 - (p : ℤ) ^ c = -((p : ℤ) ^ c - 1) by ring, dvd_neg, ← h3]
    exact_mod_cast hrp
  have h2 : (r : ℤ) ∣ (n : ℤ) ^ c := h4.trans h1
  exact Int.natCast_dvd_natCast.mp (Int.Prime.dvd_pow' hr h2)


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069056.main := by
  intro h1 h2 c n hc hn hdiv
  have hn0 : n ≠ 0 := by omega
  set P := n.primeFactors
  have prime : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have closed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ c - 1 → r ∈ P := fun p hp r hr hrp =>
    Nat.mem_primeFactors.mpr ⟨hr, bridge hn0 hdiv hp hr hrp, hn0⟩
  -- `a - 1 ∣ a^e - 1`
  have sub_dvd : ∀ a e : ℕ, a - 1 ∣ a ^ e - 1 := fun a e => Nat.sub_one_dvd_pow_sub_one a e
  have two : 2 ∈ P := by
    obtain ⟨q, hq⟩ := Nat.nonempty_primeFactors.mpr hn
    by_cases hq2 : q = 2
    · exact hq2 ▸ hq
    have qodd : Odd q := (prime q hq).odd_of_ne_two hq2
    apply closed q hq 2 Nat.prime_two
    have : Odd (q ^ c) := qodd.pow
    have h1 : 1 ≤ q ^ c := Nat.one_le_pow _ _ (prime q hq).pos
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by omega⟩
  by_cases h3 : 3 ∈ P
  · exact h1 c hc P prime two h3 closed
  have codd : Odd c := by
    rcases Nat.even_or_odd c with ⟨m, rfl⟩ | h
    · exfalso; apply h3; apply closed 2 two 3 Nat.prime_three
      have := sub_dvd 4 m
      rwa [show 2 ^ (m + m) = 4 ^ m by rw [← two_mul, pow_mul]; norm_num] 
    · exact h
  have c3 : ¬ 3 ∣ c := by
    rintro ⟨m, rfl⟩
    apply h3
    have h7 : 7 ∈ P := by
      apply closed 2 two 7 (by norm_num)
      have := sub_dvd 8 m
      rwa [show 2 ^ (3 * m) = 8 ^ m by rw [pow_mul]; norm_num]
    apply closed 7 h7 3 Nat.prime_three
    exact (show 3 ∣ 7 - 1 by norm_num).trans (sub_dvd 7 _)
  have mod3 : ∀ p ∈ P, p ≠ 2 → p % 3 = 2 := by
    intro p hp hp2
    have pp := prime p hp
    have hp3 : p ≠ 3 := fun e => h3 (e ▸ hp)
    have h0 : p % 3 ≠ 0 := by
      intro h
      have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp this).symm
    have h1' : p % 3 ≠ 1 := by
      intro h
      apply h3
      apply closed p hp 3 Nat.prime_three
      refine dvd_trans ?_ (sub_dvd p c)
      have := pp.two_le
      omega
    omega
  exact h2 c hc codd c3 P prime two h3 mod3 closed

end OMA.R_oeis_a069056_R2
