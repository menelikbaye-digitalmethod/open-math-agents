import Mathlib

/-!
# A363411: a(n) = the real part of Product_{k = 0..n} 1 + k*sqrt(-3).

Source: https://oeis.org/A363411 (Peter Bala)

Data (offset 0): 1, 1, -5, -32, 112, 2212, -5348, -292880, 276976, 64180144, 60400144, ...

The entry's comments divide the primes into three types, following Moll's study of A105750:
Type 1: primes that do not divide any element of the sequence {a(n)}.
The conjecture stated here is the entry's first one:
We conjecture that the set of type 1 primes begins
{3, 11, 17, 23, 29, 41, 47, 53, 59, 83, 89, 101, ...}.

Reading.
* The product is Product_{k = 0..n} (1 + k*sqrt(-3)), as the data and the formulas of the entry
  show. `sqrt(-3)` is `i * sqrt 3`, and `a n` is the real part of the complex product. The terms
  are integers; `a n` is defined here as a real number, exactly as in the title, and p divides a(n)
  is written `a n = p * q` for an integer `q`.
* The sequence has offset 0, so its elements are `a n` for all `n : ℕ`; a(0) = 1 is divisible by
  no prime, so it makes no difference to the type 1 primes.
* The set of type 1 primes begins with the listed primes means: listed in increasing order, its
  first twelve elements are 3, 11, 17, 23, 29, 41, 47, 53, 59, 83, 89, 101, i.e. the type 1 primes
  up to 101 are exactly these. The trailing dots are not read as a further claim.
* The entry's other conjectures (the description of the type 2 primes as the primes congruent to 1
  mod 6 together with 2, and the asymptotic p-adic valuations of a(n) for those primes) are not part
  of this statement; type 2 is only defined informally in the entry.
-/

namespace OMA.S_oeis_a363411

/-- A363411: `a n = Re (∏_{k=0..n} (1 + k * sqrt(-3)))`, with `sqrt(-3) = i * sqrt 3`. -/
noncomputable def a (n : ℕ) : ℝ :=
  (∏ k ∈ Finset.Icc 0 n, (1 + (k : ℂ) * ((Real.sqrt 3 : ℝ) : ℂ) * Complex.I)).re

/-- A prime of type 1: a prime `p` that divides no term `a n`. -/
def TypeOne (p : ℕ) : Prop :=
  p.Prime ∧ ∀ n : ℕ, ¬ ∃ q : ℤ, a n = (p : ℝ) * (q : ℝ)

/-- The type 1 primes up to 101 are exactly 3, 11, 17, 23, 29, 41, 47, 53, 59, 83, 89, 101. -/
theorem main :
    {p : ℕ | TypeOne p ∧ p ≤ 101} = {3, 11, 17, 23, 29, 41, 47, 53, 59, 83, 89, 101} := by
  sorry

end OMA.S_oeis_a363411
