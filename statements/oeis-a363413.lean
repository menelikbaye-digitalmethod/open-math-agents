import Mathlib

/-!
# A363413: a(n) = the real part of Product_{k = 0..n} 1 + k*sqrt(-4).

Source: https://oeis.org/A363413 (Peter Bala)

Data (offset 0): 1, 1, -7, -43, 245, 4045, -20795, -729335, 3118985, 217496825, -667140175, ...

The entry's comments divide the primes into three types, following Moll's study of A105750:
Type 1: primes that do not divide any element of the sequence {a(n)}.
The conjecture stated here is the entry's first one:
We conjecture that the set of type 1 primes begins {2, 3, 11, 19, 23, 31, 47, 59, 67, 71, 79, ...}.

Reading.
* The product is Product_{k = 0..n} (1 + k*sqrt(-4)), as the data and the formulas of the entry
  show. `sqrt(-4)` is `2 * i`, and `a n` is the real part of the complex product. The terms are
  integers; `a n` is defined here as a real number, exactly as in the title, and p divides a(n) is
  written `a n = p * q` for an integer `q`.
* The sequence has offset 0, so its elements are `a n` for all `n : ℕ`; a(0) = 1 is divisible by
  no prime, so it makes no difference to the type 1 primes.
* The set of type 1 primes begins with the listed primes means: listed in increasing order, its
  first eleven elements are 2, 3, 11, 19, 23, 31, 47, 59, 67, 71, 79, i.e. the type 1 primes up to
  79 are exactly these. The trailing dots are not read as a further claim.
* The entry's other conjectures (the description of the type 2 primes as the primes congruent to 1
  mod 4, and the asymptotic p-adic valuation of a(n) for those primes) are not part of this
  statement; type 2 is only defined informally in the entry.
-/

namespace OMA.S_oeis_a363413

/-- A363413: `a n = Re (∏_{k=0..n} (1 + k * sqrt(-4)))`, with `sqrt(-4) = 2 * i`. -/
noncomputable def a (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 0 n, (1 + (k : ℂ) * (2 * Complex.I))).re

/-- A prime of type 1: a prime `p` that divides no term `a n`. -/
def TypeOne (p : ℕ) : Prop :=
  p.Prime ∧ ∀ n : ℕ, ¬ ∃ q : ℤ, a n = (p : ℝ) * (q : ℝ)

/-- The type 1 primes up to 79 are exactly 2, 3, 11, 19, 23, 31, 47, 59, 67, 71, 79. -/
theorem main :
    {p : ℕ | TypeOne p ∧ p ≤ 79} = {2, 3, 11, 19, 23, 31, 47, 59, 67, 71, 79} := by
  sorry

end OMA.S_oeis_a363413
