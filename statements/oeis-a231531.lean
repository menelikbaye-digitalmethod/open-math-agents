import Mathlib

/-!
# A231531: Imaginary part of Product_{k = 1..n} (k + i), i = sqrt(-1).

Source: https://oeis.org/A231531
Credit: @Squee451

Data (offset 0): 0, 1, 3, 10, 40, 190, 1050, 6620, 46800, 365300, 3103100, 28269800, ...

From the entry's comments (Peter Bala, Jun 01 2023): "Type 1: the prime p does not divide any
element of the sequence. It appears that for this sequence, unlike in A105750, there are no type 1
primes; i.e., every prime p divides some term of the sequence."

Conventions.
* The product is taken in the Gaussian integers (Mathlib's `GaussianInt`, pairs `⟨x, y⟩ = x + y*i`)
  and `a n` is its imaginary part.
* The term `a(0) = 0` is divisible by every prime, which would make the literal sentence empty, so
  the statement asks for a term of positive index: for every prime `p` there is `n ≥ 1` with
  `p ∣ a(n)`. (For example 2 divides a(3) = 10, 3 divides a(2) = 3 and 5 divides a(3) = 10.)
* The entry's conjectures on type 2 and type 3 primes are not part of this statement.
-/

namespace OMA.S_oeis_a231531

/-- `a(n)`: the imaginary part of `∏_{k=1}^{n} (k + i)`. -/
def a (n : ℕ) : ℤ := (∏ k ∈ Finset.Icc 1 n, (⟨(k : ℤ), 1⟩ : GaussianInt)).im

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ (p : ℤ) ∣ a n := by
  sorry

end OMA.S_oeis_a231531
