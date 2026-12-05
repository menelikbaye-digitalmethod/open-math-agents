import Mathlib

/-!
# A346379: The least k such that the number of real roots of Sum_{i=0..j} (i+1)^k*x^i is j for j = 0,1,...,n or -1 if no solution for this n exists.

Source: https://oeis.org/A346379
Credit: @sobrien032

Definition (W. Edwin Clark, 2021; OEIS revision 37, offset 0,3): for each natural
number n starting at 0, take the least nonnegative integer k for which, for every
j from 0 through n, the polynomial `∑ i = 0..j, (i + 1)^k * X^i` has exactly j
real roots counted with multiplicity. The second offset field records the position
of the first term greater than 1 in absolute value, counted from 1. The Maple
program and Clark and Shattuck's paper specify the multiplicity convention. The Maple and PARI
programs start searching at k = 0. At j = 0 the polynomial is the constant 1.

The sequence uses the integer sentinel -1 when no such k exists. The conjecture
means that the least exponent exists at every index, so the sentinel never occurs.
The first terms are 0, 0, 5, 12, 21, 33.

"Conjecture: The sequence is defined for all n."
-/

namespace OMA.S_oeis_a346379

/-- The degree-j section of the coefficient sequence `(i + 1)^k`, over the reals. -/
noncomputable def sectionPolynomial (j k : ℕ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (j + 1), Polynomial.C ((i + 1 : ℝ) ^ k) * Polynomial.X ^ i

/-- A single exponent must give maximal real root count for every section through n. -/
def qualifies (n k : ℕ) : Prop :=
  ∀ j ≤ n, (sectionPolynomial j k).roots.card = j

open Classical in
/-- The least qualifying nonnegative exponent, with the integer sentinel -1. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k, qualifies n k then (Nat.find h : ℤ) else -1

/-- The sequence has a qualifying exponent at every index. -/
theorem main : ∀ n : ℕ, a n ≠ -1 := by
  sorry

end OMA.S_oeis_a346379
