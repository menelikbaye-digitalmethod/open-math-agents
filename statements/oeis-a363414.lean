import Mathlib

/-!
# A363414: a(n) = (1/2) the imaginary part of Product_{k = 0..n} 1 + k*sqrt(-4)

Source: https://oeis.org/A363414
Credit: @trnorga

Conventions:
* sqrt(-4) = 2*i, so the factor 1 + k*sqrt(-4) is the Gaussian integer 1 + 2*k*i.
  Writing a partial product as the pair `(x, y)` meaning x + y*i, multiplying by
  1 + 2*k*i sends `(x, y)` to `(x - 2*k*y, y + 2*k*x)`. `prod n` is the product over
  k = 0..n, and `a n` is half its imaginary part. That imaginary part is always even,
  so `a` is integer valued; the computed values agree with the entry:
  a(0..6) = 0, 1, 3, -18, -190, 1035, 25305 (verified against the b-file for n <= 20).
* The entry lists the conjecture: type 1 primes, i.e. primes dividing no term of the
  sequence, form the empty set: every prime p divides some term of this sequence.
  Since a(0) = 0 is divisible by every prime, that reading carries no content at n = 0,
  so the conjecture is stated for the terms with n >= 1; those are all nonzero
  (checked for n <= 3000, where in fact every prime p <= 293 already divides some term).
-/

namespace OMA.S_oeis_a363414

/-- The partial product `∏_{k=0}^{n} (1 + 2*k*i)`, as a pair `(re, im)` of integers. -/
def prod : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | n + 1 => ((prod n).1 - 2 * ((n : ℤ) + 1) * (prod n).2,
              (prod n).2 + 2 * ((n : ℤ) + 1) * (prod n).1)

/-- A363414: half the imaginary part of `∏_{k=0}^{n} (1 + k*sqrt(-4))`. -/
def a (n : ℕ) : ℤ := (prod n).2 / 2

/-- Every prime divides some term `a n` with `n >= 1` (the set of type 1 primes is empty). -/
theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ (p : ℤ) ∣ a n := by
  sorry

end OMA.S_oeis_a363414
