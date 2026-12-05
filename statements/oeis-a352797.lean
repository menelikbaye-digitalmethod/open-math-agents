import Mathlib

/-!
# OEIS A352797: Prime signatures of divisor-record positions

Source: https://oeis.org/A352797

For each positive k, inspect k, 2k, 3k, and so on for strict records
in the number of divisors. The first record multiplier that is not
a power of two is f(k). The sequence records the indices k where f(k)
sets a strict record. The conjecture is that these indices lie in
A147516, whose terms are odd and have nonincreasing exponents at
the successive odd primes.
-/

namespace OMA.S_oeis_a352797

def DivisorRecord (k t : ℕ) : Prop :=
  0 < t ∧ ∀ j : ℕ, 0 < j → j < t → (k * j).divisors.card < (k * t).divisors.card

def FirstNonPower (k t : ℕ) : Prop :=
  IsLeast {r : ℕ | DivisorRecord k r ∧ ¬ ∃ e : ℕ, r = 2 ^ e} t

def IsRecordIndex (k : ℕ) : Prop :=
  0 < k ∧ ∃ t : ℕ, FirstNonPower k t ∧
    ∀ j : ℕ, 0 < j → j < k → ∃ r < t, FirstNonPower j r

theorem main : ∀ k : ℕ, IsRecordIndex k →
    Odd k ∧ ∀ p q : ℕ, p.Prime → q.Prime → 2 < p → p < q →
      k.factorization q ≤ k.factorization p := by
  sorry

end OMA.S_oeis_a352797
