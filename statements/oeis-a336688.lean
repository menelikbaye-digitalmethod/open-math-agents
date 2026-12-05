import Mathlib

/-!
# A336688: Primes p such that the Wendt determinant A048954(p) has prime factors less than p.

Source: https://oeis.org/A336688
Credit: @Squee451

Data: 3, 7, 13, 31, 73, 127, 307, 331, 757

Conjecture (in the entry's comments; the entry is by Frank M Jackson and Michael B Rees,
Jul 31 2020): Michael B Rees has conjectured that for all primes p, each fully exponentiated prime
factor less than p that divides the Wendt determinant W(p), if it exists, is of the form k*p + 1.

Conventions.
* The Wendt determinant W(n) (A048954) is the determinant of the n X n circulant matrix whose
  first row is binomial(n,0), binomial(n,1), ..., binomial(n,n-1), each later row being the
  previous one shifted cyclically one place to the right: the entry in row i, column j is
  `binomial(n, (j - i) mod n)`. `wendtAbs n` is its absolute value (1, 3, 28, 375, 3751, 0,
  6835648, ... for n = 1, 2, ...).
* "Prime factor less than p" is a prime `q < p` dividing W(p), as in the title, and its "fully
  exponentiated" factor is `q ^ v`, where `v` is the exponent of `q` in W(p)
  (`Nat.factorization`). Example from the entry: W(13) = 3^6 * 53^2 * 79^2 * 131^2 * 521^2 * 8191
  and 3^6 = 729 = 56 * 13 + 1.
* The statement: for every prime `p` and every prime `q < p` dividing W(p), there is `k ≥ 1` with
  `q ^ v = k * p + 1`.
-/

namespace OMA.S_oeis_a336688

/-- The circulant matrix with first row `binomial(n,0), ..., binomial(n,n-1)`. -/
def wendtMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => (Nat.choose n ((j.val + n - i.val) % n) : ℤ)

/-- The absolute value of the Wendt determinant W(n). -/
def wendtAbs (n : ℕ) : ℕ := (Matrix.det (wendtMatrix n)).natAbs

theorem main : ∀ p : ℕ, p.Prime → ∀ q : ℕ, q.Prime → q < p → q ∣ wendtAbs p →
    ∃ k : ℕ, 0 < k ∧ q ^ ((wendtAbs p).factorization q) = k * p + 1 := by
  sorry

end OMA.S_oeis_a336688
