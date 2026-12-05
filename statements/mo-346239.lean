import Mathlib

/-!
# Entropy, magnitude, diversity of finite metric spaces in number theory

Source: https://mathoverflow.net/questions/346239
Credit: @xor2k

The question (MathOverflow 346239) reads:
  Consider subsets X_n := {1,...,n} of natural numbers with the 'abc'-metric
    d(a,b) = 1 - 2 gcd(a,b)^3 / (a b (a+b))
  [...] computed the matrix Z = exp(-d(a,b)) for some of these finite metric space.
  It seems that Z_n is positive definite and invertible [...]
  Is it possible to prove that:
  - Z_n is always positive definite and invertible.

What is stated: the first bullet, for every n. The further bullets (the Shannon entropy of the
weighting being well approximated by n log n, a number theoretic interpretation, irreversibility)
are an approximate observation and open-ended requests without a precise claim; they are not
stated.

Conventions:
* `d a b` is the real number 1 - 2 gcd(a,b)^3 / (a b (a+b)) for natural numbers a, b; it is
  only used for a, b in {1, ..., n}.
* `Z n` is the real n by n matrix indexed by `Fin n`, the index i standing for the point i + 1
  of X_n = {1, ..., n}, with entries exp(-d(a,b)).
* Positive definite is `Matrix.PosDef` of Mathlib (symmetric and x^T Z x > 0 for x nonzero);
  invertible is `IsUnit` in the ring of matrices. Every n is allowed; n = 0 (the empty matrix)
  is harmless.
-/

namespace OMA.S_mo_346239

/-- The abc-metric of the question: `d(a,b) = 1 - 2 gcd(a,b)^3 / (a b (a+b))`. -/
noncomputable def d (a b : ℕ) : ℝ :=
  1 - 2 * (Nat.gcd a b : ℝ) ^ 3 / ((a : ℝ) * b * (a + b))

/-- The similarity matrix `Z_n = (exp(-d(a,b)))` of `X_n = {1, ..., n}`, the index `i : Fin n`
standing for the point `i + 1`. -/
noncomputable def Z (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => Real.exp (-d (i.val + 1) (j.val + 1))

/-- For every `n`, the matrix `Z_n` is positive definite and invertible. -/
theorem main : ∀ n : ℕ, (Z n).PosDef ∧ IsUnit (Z n) := by
  sorry

end OMA.S_mo_346239
