import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A397705: exceptions to ordered Lemoine representations

Source: https://oeis.org/A397705
Conjecture: John W. Nicholson.

For an odd m > 5, test whether m = p + 2*q for primes p and q with p ≤ q.
The source conjectures that the six listed exceptions exhaust the sequence
assuming ordinary Lemoine, which has no order constraint on the two primes.
The index q is bounded by m. If 2*q exceeds m, subtraction gives zero,
which fails the primality test for p.
-/

namespace OMA.S_oeis_a397705

def primePair (m q : ℕ) : Prop := q.Prime ∧ (m - 2 * q).Prime

def Lemoine : Prop :=
  ∀ m : ℕ, 5 < m → m % 2 = 1 → ∃ q ∈ Finset.Icc 2 m, primePair m q

def IsException (m : ℕ) : Prop :=
  5 < m ∧ m % 2 = 1 ∧
    ¬ ∃ q ∈ Finset.Icc 2 m, primePair m q ∧ m - 2 * q ≤ q

theorem main :
    Lemoine → {m : ℕ | IsException m} = ({7, 11, 23, 35, 83, 167} : Set ℕ) := by
  sorry

end OMA.S_oeis_a397705
