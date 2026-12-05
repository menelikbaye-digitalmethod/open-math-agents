import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Periodics of Coxeter matrices for truncated Nakayama algebras

Source: https://mathoverflow.net/questions/369054
Credit: @yhay81

For `n ≥ 3` and `r ≥ 3` the question lets `C_{n,r}` be the `n × n` matrix with
`c_{i,j} = 1` for `j = i, …, i + r - 1` (truncated at `n`) and `0` otherwise, and puts
`M_{n,r} = -C_{n,r}⁻¹ C_{n,r}ᵀ`, the Coxeter matrix of the Nakayama algebra `A_n / J^r`. It asks
for which `n` the matrix `M_{n,r}` is periodic and what the period is.

The boundary case `r = n` (equivalently any `r ≥ n`) is stated here: then `C_{n,n}` has ones
on and above the diagonal, `A_n / J^n = A_n` is the hereditary Nakayama algebra, and
`M_{n,n}` is periodic with period exactly `n + 1`. The statement is given for every `n ≥ 1`,
over `ℤ` (the matrix `C` has determinant `1`, so its inverse has integer entries).

Not stated here: the cases `r < n`, which are the content of the question (for example,
`M_{9,3}` is not periodic), and the question about the maximal finite period.
-/

namespace OMA.S_mo_369054

/-- `C_{n,n}`: the `n × n` matrix with ones on and above the diagonal. -/
def C (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => if i ≤ j then 1 else 0

/-- The Coxeter matrix `M_{n,n} = -C_{n,n}⁻¹ C_{n,n}ᵀ`. -/
noncomputable def M (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := -((C n)⁻¹ * (C n).transpose)

/-- `M_{n,n}` is periodic with period `n + 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → M n ^ (n + 1) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → M n ^ k ≠ 1 := by
  sorry

end OMA.S_mo_369054
