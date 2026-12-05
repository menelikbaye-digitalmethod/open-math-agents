import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R2.H1.R41 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H3.R1.H1.R2.H1
-- Credit: @Hankyone

/-!
# Erdős 1052: the step restricted by three structural facts on unitary perfect numbers

A number `n` is unitary perfect when `∏ (1 + q) = 2 n` over the prime powers `q` exactly dividing
`n`. Write `a` for the exponent of `2` in `n`. The step is a bound that has to hold for every
unitary perfect number `n` (under the conditions of the step). Three classical facts cut down the
numbers for which it has to be shown.

* `H1` (a lemma in the direction of Frei's theorem, 1978): if `3 ∤ n` then `a` is even, `a ≥ 50`,
  and every odd prime power exactly dividing `n` is `≡ 1 (mod 3)`. Reasons: `3` divides
  `2 ^ a + 1 ∣ n` for odd `a`; `3` divides `1 + q` when `q ≡ 2 (mod 3)`; and the product of
  `1 + 1 / q` over at most `a + 1` distinct `q ≡ 1 (mod 6)` is too small unless `a ≥ 50`.
* `H2` (a lemma, the terminal primes of Graham's 1989 analysis): if the smallest odd prime
  factor `p` of `n` divides `n` exactly once, then `p + 1` is a power of `2`. Indeed `p + 1`
  divides `2 n`, and an odd prime `r` dividing `p + 1` would be a prime factor of `n` below `p`.
* `H3` (a lemma, also from Graham's analysis): the largest prime factor `P` of `n` divides
  `2 ^ a + 1`, or `1 + r ^ e` for an odd prime power `r ^ e` exactly dividing `n` with `e ≥ 2`.
  It cannot divide `1 + p` for a prime `p < P` dividing `n` once, since `1 + p ≤ P` is even.
* `H4` (the remaining core): the step itself, to be shown only for the `n` that
  (i) are divisible by `3`, or lie in Frei's family (`a ≥ 50` even, all odd prime powers
  `≡ 1 (mod 3)`) with smallest odd prime factor repeated or equal to `2 ^ c - 1`, `c` odd, and
  (ii) have their largest prime factor supplied by `2 ^ a + 1` or by a repeated prime power.

The gain over the step: the numbers prime to `3` are put in a rigid form (no prime
`≡ 2 (mod 3)` to an odd power, `2 ^ 50 ∣ n`, bottom prime `7`, `31`, `127`, ... or repeated), and
in every case the top prime is tied to `a` or to one repeated prime power. `main` combines the
lemmas: in Frei's family `p ≡ 1 (mod 3)` and `p + 1 = 2 ^ c` force `c` odd. The core follows from
the step, so nothing false is asked.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41

open Finset
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul prod_primeFactors_pow_self)

/-- A unitary perfect number prime to `3` has even exponent `a ≥ 50` of `2`, and all its odd
prime powers are `≡ 1 (mod 3)`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1

/-- The smallest odd prime factor of a unitary perfect number, when it divides it exactly once,
is a Mersenne prime. -/
def H2 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) → n.factorization p = 1 → ∃ c : ℕ, p + 1 = 2 ^ c

/-- Graham's lemma on the largest prime factor: it divides `2 ^ a + 1` or `1 + r ^ e` for a
repeated odd prime power `r ^ e` of `n`. -/
def H3 : Prop :=
  ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) →
    P ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r

/-- Core: the step, for the unitary perfect numbers that satisfy the conclusions of the three
lemmas. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (3 ∣ n ∨ (Even (padicValNat 2 n) ∧ 50 ≤ padicValNat 2 n ∧
      (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) ∧
      ∀ p ∈ n.primeFactors, p ≠ 2 → (∀ q ∈ n.primeFactors, q ≠ 2 → p ≤ q) →
        n.factorization p = 1 → ∃ c : ℕ, Odd c ∧ p + 1 = 2 ^ c)) →
    (∀ P ∈ n.primeFactors, (∀ q ∈ n.primeFactors, q ≤ P) →
      P ∣ 2 ^ padicValNat 2 n + 1 ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r ∧ P ∣ 1 + r ^ n.factorization r) →
    ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 5 ∣ n) →
    ∀ t u p k : ℕ,
    (2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1)) →
    (t = 2 ∨ t = 3) →
    (t = 2 → z = 17 ∧ p = 17 ∧ 16 ∣ n.factorization z) →
    (t = 3 → (z = 11 ∨ z = 43 ∨ z = 257) ∧ p = 257) →
    z=17 → t=2 → 11∣n →
    (∀ q∈n.primeFactors, 3<q → q≠17 → q≠11 → q%3=1) →
    (∃ r∈n.primeFactors, r=43 ∧ r%66=43 ∧ 11∣r+1 ∧
      ∀ q∈n.primeFactors, 11∣1+q^n.factorization q → q=r) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2.H1 := by
  rintro h1 h2 h3 ⟨B, hB⟩
  refine ⟨B, fun n hn => hB n hn ?_ ?_⟩
  · by_cases hd : 3 ∣ n
    · exact Or.inl hd
    · obtain ⟨he, h50, hmod⟩ := h1 n hn hd
      refine Or.inr ⟨he, h50, hmod, ?_⟩
      intro p hp hp2 hmin hfac
      obtain ⟨c, hc⟩ := h2 n p hn hp hp2 hmin hfac
      refine ⟨c, ?_, hc⟩
      have hp3 : p % 3 = 1 := by
        have h := hmod p hp hp2
        rwa [hfac, pow_one] at h
      by_contra hodd
      rw [Nat.not_odd_iff_even] at hodd
      obtain ⟨d, rfl⟩ := hodd
      have h4 : 2 ^ (d + d) % 3 = 1 := by
        rw [← two_mul, pow_mul, Nat.pow_mod]
        norm_num
      omega
  · intro P hP hmax
    exact h3 n P hn hP hmax

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1_H1_R2_H1_R41
