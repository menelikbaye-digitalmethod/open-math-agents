import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Classification of algebras of finite global dimension via determinants of certain 0-1-matrices

Source: https://mathoverflow.net/questions/324534
Credit: @yhay81

For natural numbers `n` and `w` with `2 ≤ w ≤ n`, the question associates to a Morita-Nakayama
algebra the `n × n` matrix `A = (a_{i,j})` with `a_{i,j} = 1` for `j = i, i+1, ..., i+w-1`
modulo `n` and `a_{i,j} = 0` otherwise. A comment on the question says: for `w` and `n` having
a sufficiently large common divisor, `A` has determinant `0`.

That claim is stated here in the sharp form: as soon as `n` and `w` have a common divisor
larger than `1`, the determinant of `A` (over the integers) is `0`. Rows and columns are
indexed by `Fin n = {0, ..., n-1}` instead of `{1, ..., n}`, which does not change the
determinant.

Not stated here: the question itself (for which vectors `v` the Cartan determinant
`det(A_T - B_T C_T)` is `±1`, i.e. which Morita-Nakayama algebras have finite global dimension),
the converse (whether `gcd(n, w) = 1` forces `det A ≠ 0`), and the other remarks in the
comments and answers.
-/

namespace OMA.S_mo_324534

/-- The question's matrix `A`: the entry in row `i` and column `j` is `1` when
`j ≡ i + t (mod n)` for some `t < w`, and `0` otherwise. -/
def cyclicBand (n w : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => if ∃ t < w, (i.val + t) % n = j.val then 1 else 0

/-- If `n` and `w` have a common divisor `> 1`, then `det A = 0`. -/
theorem main :
    ∀ n w : ℕ, 2 ≤ w → w ≤ n → 1 < Nat.gcd n w → (cyclicBand n w).det = 0 := by
  sorry

end OMA.S_mo_324534
