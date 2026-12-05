import OMAReductions.R_oeis_a281622_R1
import Mathlib

/-!
# Step `oeis-a281622.R1.H2`: odd `n` with `σ(n)` a Mersenne prime
Since `σ` is multiplicative and `σ(m) > 1` for `m > 1`, an odd `n` with `σ(n)` prime is a prime power
`p^e` with `p` odd and `e ≥ 1`. For odd `e` the sum `σ(p^e) = 1 + p + ⋯ + p^e` has an even number of odd
terms, so it is even and at least `p + 1 ≥ 4`, hence not prime. The even exponents remain.
* `H1`: exponent two. `σ(p^2) = 2^m - 1` is `(2p+1)^2 + 7 = 2^(m+2)`, the Ramanujan-Nagell equation,
  which leaves `p = 5`. This is the statement of the step `oeis-a202274.R1.H1`, proved on main by
  @jleguina (https://github.com/lefttosolve2/open-math-agents/pull/72617).
* `H2`: even exponents `e ≥ 4` (the open core). `σ(p^e) = 2^q - 1` is the Goormaghtigh equation
  `(p^(e+1) - 1)/(p - 1) = (2^q - 1)/(2 - 1)`; Bennett, Garbuz and Marten (Publ. Math. Debrecen 96, 2020)
  exclude `p ≤ 10^5`, but finiteness is not known even for the fixed base `2`.
-/
-- Credit: @givanse

namespace OMA.R_oeis_a281622_R1_H2_R1

open ArithmeticFunction Finset

/-- Exponent two: the Ramanujan-Nagell case. -/
def H1 : Prop := ∀ p m : ℕ, p.Prime → Odd p →
    ArithmeticFunction.sigma 1 (p ^ 2) = 2 ^ m - 1 → p = 5

/-- Even exponents at least four: `σ(p^e)` is never a Mersenne prime (the open core). -/
def H2 : Prop := ∀ p e q : ℕ, p.Prime → Odd p → Even e → 4 ≤ e →
    sigma 1 (p ^ e) = 2 ^ q - 1 → ¬ (sigma 1 (p ^ e)).Prime

lemma geom_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ k ∈ range n, p ^ k) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih]
    have : p ^ n % 2 = 1 := Nat.odd_iff.mp hp.pow
    rw [this]; omega

/-- An odd `n` with `σ(n)` prime is a prime power `p ^ k` with `k ≥ 1`. -/
lemma prime_power_of_sigma_prime (n : ℕ) (hn : Odd n) (hs : (sigma 1 n).Prime) :
    ∃ p k : ℕ, p.Prime ∧ Odd p ∧ 1 ≤ k ∧ n = p ^ k := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hn (by decide)
  have hn1 : n ≠ 1 := by rintro rfl; simp at hs; exact Nat.not_prime_one hs
  obtain ⟨p, hp, hpn⟩ : ∃ p, p.Prime ∧ p ∣ n := ⟨n.minFac, Nat.minFac_prime hn1, Nat.minFac_dvd n⟩
  have hpo : Odd p := hn.of_dvd_nat hpn
  obtain ⟨k, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.ne_one
  have hcop : Nat.Coprime (p ^ k) u :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hu)
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop] at hs
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hpn; exact absurd hpn hu
    · exact h
  rcases Nat.prime_mul_iff.mp hs with ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [sigma_eq_one_iff] at h1
    exact ⟨p, k, hp, hpo, hk, by rw [h1, mul_one]⟩
  · rw [sigma_eq_one_iff] at h1
    exact absurd h1 (Nat.one_lt_pow (by omega) hp.one_lt).ne'

theorem main : H1 → H2 → OMA.R_oeis_a281622_R1.H2 := by
  intro h1 h2 n q hn hs hpr
  obtain ⟨p, k, hp, hpo, hk, rfl⟩ := prime_power_of_sigma_prime n hn hpr
  rcases Nat.even_or_odd k with he | ho
  · by_cases h4 : 4 ≤ k
    · exact absurd hpr (h2 p k q hp hpo he h4 hs)
    · have : k = 2 := by obtain ⟨t, ht⟩ := he; omega
      subst this
      rw [h1 p q hp hpo hs]; norm_num
  · exfalso
    have hmod := geom_mod_two p hpo (k + 1)
    rw [← sigma_one_apply_prime_pow hp] at hmod
    have hev : 2 ∣ sigma 1 (p ^ k) := by obtain ⟨t, ht⟩ := ho; omega
    have h2' : sigma 1 (p ^ k) = 2 :=
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpr).mp hev).symm
    have hne : (1 : ℕ) ≠ p ^ k := (Nat.one_lt_pow (by omega) hp.one_lt).ne
    have hge := OMA.R_oeis_a281622_R1.sigma_ge (p ^ k) 1 (pow_ne_zero _ hp.ne_zero) (one_dvd _) hne
    have : p ≤ p ^ k := Nat.le_self_pow (by omega) p
    have := hp.two_le
    omega

end OMA.R_oeis_a281622_R1_H2_R1
