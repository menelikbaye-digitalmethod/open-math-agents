import Mathlib

/-!
# OEIS A185956: Fajtlowicz q-primes

Source: https://oeis.org/A185956
Credit: Sudharsan Rajendiran

S. Fajtlowicz defined two sequences of primes p(n), q(n): q(1) = 2 and p(1) = 7; q(n+1) is the
smallest prime dividing p(n) + 2; p(n+1) is the smallest prime p > p(n) such that p + 2 is not
prime and is not divisible by any of q(1), ..., q(n+1). A185956 is the sequence of q's. Paul Erdős
and C. Larson conjectured that every prime occurs in the sequence of q's.

Conventions: `st k = (p(k+1), [q(1), ..., q(k+1)])`. The smallest prime factor of p(n) + 2 is
`Nat.minFac`. The next p is an `sInf` (the set is in fact nonempty; an empty set would give 0).
`q n` has offset 1. The definitions reproduce the 41 listed terms (checked numerically).
-/

namespace OMA.S_oeis_a185956

/-- `st k = (p(k+1), [q(1), ..., q(k+1)])`. -/
noncomputable def st : ℕ → ℕ × List ℕ
  | 0 => (7, [2])
  | k + 1 =>
    let p := (st k).1
    let Q := (st k).2 ++ [Nat.minFac (p + 2)]
    (sInf {x : ℕ | p < x ∧ x.Prime ∧ ¬ (x + 2).Prime ∧ ∀ r ∈ Q, ¬ r ∣ x + 2}, Q)

/-- The Fajtlowicz q-primes q(n), offset 1 (A185956). -/
noncomputable def q (n : ℕ) : ℕ := (st (n - 1)).2.getD (n - 1) 0

theorem main : ∀ r : ℕ, r.Prime → ∃ n : ℕ, 1 ≤ n ∧ q n = r := by
  sorry

end OMA.S_oeis_a185956
