import Mathlib

/-!
# A120292: numerator of the determinant of the matrix with prime(i)/(1+prime(i)) on the diagonal

Source: https://oeis.org/A120292
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

`a(n)` (offset 1) is the absolute value of the numerator of the determinant of the `n × n`
matrix with entries `M[i,j] = prime(i)/(1+prime(i))` if `i = j` and `1` otherwise. The sequence
starts 2, 1, 1, 5, 1, 23, 1, 1, 1, 23, 17, 13, 5, ...; most terms are prime or 1, and the first
composite term is `a(58) = 3599 = 59*61`.

Conjecture (OEIS comment): all composite terms are semiprime.

Formalization notes:
* Rows and columns are indexed by `Fin n`, and `Nat.nth Nat.Prime i` is the `(i+1)`-th prime,
  so the diagonal entries are `prime(1)/(1+prime(1)), ..., prime(n)/(1+prime(n))`.
* The determinant is a rational number; its numerator is taken in lowest terms (`Rat.num`).
* A composite term is a term greater than `1` that is not prime; semiprime means a product of
  exactly two primes, not necessarily distinct, i.e. two prime factors counted with
  multiplicity.
-/

namespace OMA.S_oeis_a120292

/-- The `n × n` matrix with `prime(i)/(1+prime(i))` on the diagonal and `1` elsewhere. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.of fun i j : Fin n =>
    if i = j then (Nat.nth Nat.Prime (i : ℕ) : ℚ) / (1 + (Nat.nth Nat.Prime (i : ℕ) : ℚ)) else 1

/-- A120292(n): the absolute value of the numerator of `det (M n)`. -/
noncomputable def a (n : ℕ) : ℕ :=
  (M n).det.num.natAbs

/-- Every composite term of A120292 is a semiprime. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → 1 < a n → ¬ (a n).Prime → (a n).primeFactorsList.length = 2 := by
  sorry

end OMA.S_oeis_a120292
