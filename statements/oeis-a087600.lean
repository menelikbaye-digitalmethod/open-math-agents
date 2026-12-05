import Mathlib

/-!
# A087600: Largest n-digit term of A087597

Source: https://oeis.org/A087600
-- Credit: @julianibarz

Statement:
Conjecture: No term is zero.

Conventions:
- The OEIS offset is 1: the claim concerns every natural n with 1 ≤ n.
- A040115 concatenates absolute differences of adjacent decimal digits in
  their original order, discarding leading zeros. A single digit maps to 0.
  Nat.digits and Nat.ofDigits both use least-significant-digit-first order.
- A087597 consists of triangular numbers m for which A040115(m) is triangular.
  The square test for 8*m+1 is the triangular-number test in the source program;
  in particular, 0 is triangular.
- A087600(n) is the maximum of these numbers in [10^(n-1), 10^n),
  with the maximum of an empty set defined as 0 via Finset.sup on naturals.
  We enumerate triangular numbers k*(k+1)/2 with k ≤ sqrt(2*10^n),
  a bound that includes every triangular number below 10^n, and then filter.
  The unused value at n = 0 is 0 and is outside the conjecture.
-/

namespace OMA.S_oeis_a087600

def adjacentDifferences (m : ℕ) : ℕ :=
  let ds := Nat.digits 10 m
  Nat.ofDigits 10 (List.zipWith Nat.dist ds ds.tail)

def isTriangular (m : ℕ) : Prop :=
  Nat.sqrt (8 * m + 1) ^ 2 = 8 * m + 1

instance (m : ℕ) : Decidable (isTriangular m) :=
  inferInstanceAs (Decidable (Nat.sqrt (8 * m + 1) ^ 2 = 8 * m + 1))

def inA087597 (m : ℕ) : Prop :=
  isTriangular m ∧ isTriangular (adjacentDifferences m)

instance (m : ℕ) : Decidable (inA087597 m) :=
  inferInstanceAs (Decidable (isTriangular m ∧ isTriangular (adjacentDifferences m)))

def triangular (k : ℕ) : ℕ :=
  k * (k + 1) / 2

def a (n : ℕ) : ℕ :=
  ((Finset.range (Nat.sqrt (2 * 10 ^ n) + 1)).filter fun k =>
    10 ^ (n - 1) ≤ triangular k ∧ triangular k < 10 ^ n ∧
      inA087597 (triangular k)).sup triangular

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≠ 0 := by
  sorry

end OMA.S_oeis_a087600
