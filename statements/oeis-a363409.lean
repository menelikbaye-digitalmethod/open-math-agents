import Mathlib

/-!
# A363409: a(n) = the real part of Product_{k = 1..n} (1 + k*sqrt(-2)).

Source: https://oeis.org/A363409 (Peter Bala)

Data (offset 0): 1, 1, -3, -21, 27, 927, 387, -78111, -211167, 10887129, 61228629, ...

The entry's comments divide the primes into three types, following Moll's study of A105750:
Type 1: primes that do not divide any element of the sequence {a(n)}.
The conjecture stated here is the entry's first one:
We conjecture that the set of type 1 primes begins {2, 5, 13, 23, 29, 31, 47, 53, 61, 71, 101, ...}.

Reading.
* `sqrt(-2)` is `i * sqrt 2`, and `a n` is the real part of the complex product. The terms are
  integers; `a n` is defined here as a real number, exactly as in the title, and p divides a(n) is
  written `a n = p * q` for an integer `q`.
* The sequence has offset 0, so its elements are `a n` for all `n : ℕ`; a(0) = 1 (empty product)
  is divisible by no prime, so it makes no difference to the type 1 primes.
* The set of type 1 primes begins with the listed primes means: listed in increasing order, its
  first eleven elements are 2, 5, 13, 23, 29, 31, 47, 53, 61, 71, 101, i.e. the type 1 primes up to
  101 are exactly these. The trailing dots are not read as a further claim.
* The entry's other conjectures (the description of the type 2 primes as the primes congruent to 1
  or 3 mod 8, and the asymptotic p-adic valuation of a(n) for those primes) are not part of this
  statement; type 2 is only defined informally in the entry.
-/

namespace OMA.S_oeis_a363409

/-- A363409: `a n = Re (∏_{k=1..n} (1 + k * sqrt(-2)))`, with `sqrt(-2) = i * sqrt 2`. -/
noncomputable def a (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 1 n, (1 + (k : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * Complex.I)).re

/-- A prime of type 1: a prime `p` that divides no term `a n`. -/
def TypeOne (p : ℕ) : Prop :=
  p.Prime ∧ ∀ n : ℕ, ¬ ∃ q : ℤ, a n = (p : ℝ) * (q : ℝ)

/-- The type 1 primes up to 101 are exactly 2, 5, 13, 23, 29, 31, 47, 53, 61, 71, 101. -/
theorem main :
    {p : ℕ | TypeOne p ∧ p ≤ 101} = {2, 5, 13, 23, 29, 31, 47, 53, 61, 71, 101} := by
  sorry

end OMA.S_oeis_a363409
