import Mathlib

/-!
# OEIS A376687: Numbers that set records in A376281

Source: https://oeis.org/A376687
Credit: Sudharsan Rajendiran

A376281 counts, for k in A379336, the divisor pairs (d, k/d) with d | k, d < k/d and
gcd(d, k/d) not in {1, d, k/d}. A376687 lists the numbers k that set records in this count:
24, 96, 120, 240, 360, ...

Michael De Vlieger (Jan 2025) defines a type C divisor pair (d, k/d) as one with
rad(d) = rad(k/d) in which neither member divides the other, and conjectures: numbers k that set
records in A376281 do not have type C divisor pairs.

Conventions: the count c(k) is defined for every k >= 1; it is 0 exactly when k is not in
A379336, so the records of A376281 (indexed along A379336) are exactly the k >= 1 with
c(j) < c(k) for all 1 <= j < k. For positive d and e, rad(d) = rad(e) is expressed as
d.primeFactors = e.primeFactors. A type C pair automatically has gcd(d, k/d) not in
{1, d, k/d}.
-/

namespace OMA.S_oeis_a376687

/-- The count of A376281: divisor pairs (d, k/d) with d < k/d and gcd(d, k/d) not 1, d or k/d. -/
def c (k : ℕ) : ℕ :=
  (k.divisors.filter fun d =>
    d < k / d ∧ Nat.gcd d (k / d) ≠ 1 ∧ Nat.gcd d (k / d) ≠ d ∧ Nat.gcd d (k / d) ≠ k / d).card

/-- k sets a record of A376281 (k is a term of A376687). -/
def IsRecord (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ j, 1 ≤ j → j < k → c j < c k

/-- k has a type C divisor pair: rad(d) = rad(k/d) and neither of d, k/d divides the other. -/
def HasTypeC (k : ℕ) : Prop :=
  ∃ d ∈ k.divisors, d.primeFactors = (k / d).primeFactors ∧ ¬ d ∣ k / d ∧ ¬ k / d ∣ d

theorem main : ∀ k : ℕ, IsRecord k → ¬ HasTypeC k := by
  sorry

end OMA.S_oeis_a376687
