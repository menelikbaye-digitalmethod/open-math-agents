import Mathlib

/-!
# Infinitely many projective primes

Source: https://arxiv.org/abs/2104.12015
(Klein's ten planar dessins of degree 11, and beyond)
Credit: @faddat

From the abstract: the authors use the Bateman-Horn Conjecture and extensive computer
searches to support a conjecture that there are infinitely many primes of the form
p = (q^n - 1)/(q - 1) for some prime power q.

In the paper these are called projective primes: (q^n - 1)/(q - 1) is the natural degree
of the group PSL_n(q), with n >= 2, and they include the Fermat primes (n = 2) and the
Mersenne primes (q = 2). The existence of infinitely many projective primes is described
there as an open problem.

The condition p = (q^n - 1)/(q - 1) is written without division as
p * (q - 1) = q^n - 1; a prime power q is at least 2, so q - 1 is not zero.
-/

namespace OMA.S_arxiv_2104_12015

/-- `p` is a projective prime: a prime of the form `(q ^ n - 1) / (q - 1)` with `q` a
prime power and `n ≥ 2`. -/
def IsProjectivePrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ q n : ℕ, IsPrimePow q ∧ 2 ≤ n ∧ p * (q - 1) = q ^ n - 1

/-- Conjecture: there are infinitely many projective primes. -/
theorem main : {p : ℕ | IsProjectivePrime p}.Infinite := by
  sorry

end OMA.S_arxiv_2104_12015
