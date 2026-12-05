import Mathlib

/-!
# An inequality for matrix norms

Source: https://mathoverflow.net/questions/319054
Credit: @JeremyDevs

Question (MathOverflow 319054, 2018). Let `A = (a_ij)` be a real symmetric `n × n` matrix with
trace equal to zero. If `λ_1, ..., λ_n` are all the eigenvalues of `A`, then
`∑_i |λ_i| ≥ (1/(n-1)) ∑_{i ≠ j} |a_ij - (a_ii + a_jj)/2|`. The asker has a very long
combinatorial proof and asks for a more straightforward one.

`main` states the inequality.

Conventions:
* `A : Matrix (Fin n) (Fin n) ℝ` with `A.IsHermitian` (symmetric, for real matrices); the
  eigenvalues with multiplicity are `hA.eigenvalues`.
* `n ≥ 2` is assumed so that `1/(n-1)` makes sense; the sum over `i ≠ j` runs over ordered pairs.
-/

namespace OMA.S_mo_319054

/-- For a real symmetric trace-zero `n × n` matrix, the sum of the absolute values of the
eigenvalues is at least `(1/(n-1)) ∑_{i ≠ j} |a_ij - (a_ii + a_jj)/2|`. -/
theorem main : ∀ (n : ℕ) (hn : 2 ≤ n) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian),
    A.trace = 0 →
    (1 / ((n : ℝ) - 1)) * ∑ i, ∑ j, (if i = j then 0 else |A i j - (A i i + A j j) / 2|)
      ≤ ∑ i, |hA.eigenvalues i| := by
  sorry

end OMA.S_mo_319054
