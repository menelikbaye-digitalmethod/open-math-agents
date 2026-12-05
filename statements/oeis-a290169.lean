import Mathlib

/-!
# A290169: a(n) = least k such that both the sum of the smallest n divisors of k and the sum of its greatest n divisors are prime numbers.

Source: https://oeis.org/A290169
Credit: @Aryan-Poonacha

Formalized claim (comment on the OEIS page): the sequence contains a subsequence of numbers
having the property that the sum of the first n divisors is equal to the sum of the last n
divisors; for instance, for a(n) = 2, 4, 16 and 64 with n = 2, 3, 5 and 7. Is it possible to
conjecture that this subsequence contains all the superperfect numbers (A019279)? The
answer is no: for instance, A019279(5) = 4096 ...

Reading: the question is stated as the conjecture it asks about: every superperfect number
m (sigma(sigma(m)) = 2m, A019279) equals a(n) for some n >= 2 (the offset is 2) with the sum
of the first n divisors of a(n) equal to the sum of its last n divisors. The page answers no,
so the expected outcome is a disproof. a(n) is taken over k with at least n divisors, as in
the program on the page; the divisors of k are listed in increasing order.

Do not prove it here: the theorem body stays `sorry`. A person reviews the
translation before merging.
-/

namespace OMA.S_oeis_a290169

/-- The divisors of k in increasing order. -/
def divList (k : ℕ) : List ℕ := (Nat.divisors k).sort (· ≤ ·)

/-- Sum of the smallest n divisors of k. -/
def sumFirst (n k : ℕ) : ℕ := ((divList k).take n).sum

/-- Sum of the greatest n divisors of k. -/
def sumLast (n k : ℕ) : ℕ := ((divList k).reverse.take n).sum

/-- k has at least n divisors, and both sums are prime. -/
def Good (n k : ℕ) : Prop :=
  n ≤ (Nat.divisors k).card ∧ (sumFirst n k).Prime ∧ (sumLast n k).Prime

/-- m = a(n): the least k with Good n k. -/
def IsTerm (n m : ℕ) : Prop := IsLeast {k | Good n k} m

theorem main :
    ∀ m : ℕ, 0 < m → ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 m) = 2 * m →
      ∃ n, 2 ≤ n ∧ IsTerm n m ∧ sumFirst n m = sumLast n m := by
  sorry

end OMA.S_oeis_a290169
