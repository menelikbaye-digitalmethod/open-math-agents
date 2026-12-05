import OMAStatements.S_oeis_a247838
import Mathlib

-- Reduction oeis-a247838.R1 of A247838: if sigma(sigma(k)) is prime then k is a product of
-- distinct Mersenne primes and sigma(sigma(k)) is a Mersenne prime.
-- Credit: @loopstudioapp
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A247838 to sigma(k) a power of 2, and the odd prime power case
Credit: @loopstudioapp

If sigma(N) is prime then N is a prime power q^e with e >= 1: sigma is multiplicative,
sigma(m) = 1 only for m = 1, and sigma(1) = 1 is not prime. Apply this to N = sigma(k).
* q = 2: sigma(2^e) = 2^(e+1) - 1, so sigma(sigma(k)) is a Mersenne prime, and the
  claim about k is the classical fact that sigma(k) is a power of 2 only for products of
  distinct Mersenne primes (H1).
* q odd and e = 1: sigma(q) = q + 1 is even and larger than 2, so it is not prime.
* q odd and e >= 2: this is H2, the open part.
-/

namespace OMA.R_oeis_a247838_R1

open ArithmeticFunction OMA.S_oeis_a247838

/-- If sigma(k) is a power of 2, then k is a product of distinct Mersenne primes. -/
def H1 : Prop :=
  ∀ k e : ℕ, 0 < k → sigma 1 k = 2 ^ e →
    ∃ S : Finset ℕ, (∀ p ∈ S, OMA.S_oeis_a247838.IsMersennePrime p) ∧ k = ∏ p ∈ S, p

/-- sigma(k) is never an odd prime power q^e, e >= 2, with sigma(q^e) prime. -/
def H2 : Prop :=
  ∀ k q e : ℕ, 0 < k → q.Prime → q ≠ 2 → 2 ≤ e → sigma 1 k = q ^ e →
    ¬ (sigma 1 (q ^ e)).Prime

lemma sigma_eq_one {m : ℕ} (h : sigma 1 m = 1) : m = 1 := by
  rcases Nat.lt_or_ge m 2 with hm | hm
  · interval_cases m
    · rw [sigma_one_apply] at h
      simp at h
    · rfl
  · exfalso
    have h1 : 1 ∈ m.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.2 hm
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
    have := Finset.single_le_sum (f := fun i : ℕ => i) (fun i _ => Nat.zero_le i) h1
    omega

lemma prime_pow_of_sigma_prime {n : ℕ} (hs : (sigma 1 n).Prime) :
    ∃ p e : ℕ, p.Prime ∧ 1 ≤ e ∧ n = p ^ e := by
  have hn : n ≠ 0 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_zero hs
  have hn1 : n ≠ 1 := by
    rintro rfl
    rw [sigma_one_apply] at hs
    simp at hs
    exact Nat.not_prime_one hs
  have hp : n.minFac.Prime := Nat.minFac_prime hn1
  obtain ⟨e, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn n.minFac hp.one_lt.ne'
  have he : 1 ≤ e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · exfalso
      rw [h, pow_zero, one_mul] at hnm
      exact hm (hnm ▸ Nat.minFac_dvd n)
    · exact h
  have hcop : Nat.Coprime (n.minFac ^ e) m :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hm)
  rw [hnm, isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  rcases Nat.prime_mul_iff.1 hs with ⟨_, h⟩ | ⟨_, h⟩
  · exact ⟨n.minFac, e, hp, he, by rw [sigma_eq_one h, mul_one] at hnm; exact hnm⟩
  · exfalso
    have h1 := sigma_eq_one h
    have : n.minFac ^ e ≥ n.minFac ^ 1 := Nat.pow_le_pow_right hp.pos he
    have := hp.two_le
    rw [pow_one] at *
    omega

lemma sigma_two_pow (e : ℕ) : sigma 1 (2 ^ e) + 1 = 2 ^ (e + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, add_right_comm, ih]
    ring

lemma sigma_prime {q : ℕ} (hq : q.Prime) : sigma 1 q = q + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hq
  rw [pow_one] at this
  rw [this, Finset.sum_range_succ, Finset.sum_range_one]
  simp [add_comm]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247838.main := by
  intro h1 h2 k hk hr
  obtain ⟨q, e, hq, he, hN⟩ := prime_pow_of_sigma_prime hr
  by_cases hq2 : q = 2
  · subst hq2
    refine ⟨h1 k e hk hN, hr, e + 1, ?_⟩
    rw [hN]
    have := sigma_two_pow e
    omega
  · exfalso
    rcases Nat.lt_or_ge e 2 with he1 | he2
    · have he1' : e = 1 := by omega
      subst he1'
      rw [hN, pow_one, sigma_prime hq] at hr
      rcases hq.eq_two_or_odd' with h | ⟨t, ht⟩
      · exact hq2 h
      · have h2dvd : 2 ∣ q + 1 := ⟨t + 1, by omega⟩
        rcases hr.eq_one_or_self_of_dvd 2 h2dvd with h | h
        · omega
        · have := hq.two_le
          omega
    · rw [hN] at hr
      exact h2 k q e hk hq hq2 he2 hN hr

end OMA.R_oeis_a247838_R1
