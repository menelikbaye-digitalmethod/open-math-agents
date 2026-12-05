import Mathlib

/-!
# OEIS A141779: numbers k such that A120292(k) is composite

Source: https://oeis.org/A141779
Credit: Sudharsan Rajendiran

A141779 lists the numbers `k` such that A120292(k) is composite, where A120292(n) is the absolute
value of the numerator of the determinant of the `n × n` matrix with entries
`M[i,j] = prime(i)/(1 + prime(i))` if `i = j` and `1` otherwise. The entry (Alexander Adamchuk)
conjectures that all composite terms of A120292 are semiprimes. We state: for every `n ≥ 1`, if
A120292(n) is composite then it is a product of exactly two primes (counted with multiplicity).

Conventions: rows and columns are indexed by `Fin n` (0-based), so the diagonal entry in row `i`
uses `Nat.nth Nat.Prime i`, the `(i+1)`-th prime; the determinant is computed over `ℚ` and `num`
is the numerator of the reduced fraction. Composite means `1 < m` and not prime; semiprime means
`(Nat.primeFactorsList m).length = 2`.
-/

namespace OMA.S_oeis_a141779

/-- The `n × n` matrix with `prime(i)/(1 + prime(i))` on the diagonal and `1` elsewhere. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j =>
    if i = j then (Nat.nth Nat.Prime i : ℚ) / (1 + (Nat.nth Nat.Prime i : ℚ)) else 1

/-- A120292(n): absolute value of the numerator of `det (M n)`. -/
noncomputable def A120292 (n : ℕ) : ℕ := (M n).det.num.natAbs

theorem main :
    ∀ n : ℕ, 1 ≤ n → 1 < A120292 n → ¬ (A120292 n).Prime →
      (Nat.primeFactorsList (A120292 n)).length = 2 := by
  sorry

end OMA.S_oeis_a141779
