import Mathlib

/-!
# OEIS A293462: number of 1's in the n X n matrix with A(i,j) = [i+j is a perfect power]

Source: https://oeis.org/A293462
Credit: Sudharsan Rajendiran

Let `A_n` be the `n X n` matrix with entries `A_n(i, j) = 1` if `i + j` is a perfect power and
`0` otherwise (`1 ≤ i, j ≤ n`); A293462(n) counts the 1's in `A_n` (offset 1).
The entry states two conjectures: the golden ratio and the golden conjugate are eigenvalues of
`A_n` if and only if `n = 6, 8` or `9` (verified up to `n = 500`), and (Robert G. Wilson v,
Oct 2017) the sequence increases monotonically. We state both, the second as strict increase
`a(n) < a(n+1)` for `n ≥ 1` (the data is strictly increasing).

Conventions: a perfect power is `m ^ k` with `k ≥ 2` (only values `i + j ≥ 2` occur, so whether
`0` and `1` count does not matter). Indices are `Fin n` shifted by one, so the entry at `(i, j)`
tests `i + j + 2`. `A_n` is taken as a real matrix and an eigenvalue is a root of its
characteristic polynomial; the golden ratio and its conjugate are Galois conjugates, so they are
eigenvalues together or not at all, and we state the conjunction. For `n = 0` the
characteristic polynomial is `1`, consistent with the statement for all `n`.
-/

namespace OMA.S_oeis_a293462

/-- `x` is a perfect power `m ^ k` with `k ≥ 2`. -/
def IsPerfectPower (x : ℕ) : Prop := ∃ m k : ℕ, 2 ≤ k ∧ m ^ k = x

open Classical in
/-- The matrix `A_n` over `ℝ`, with rows and columns `1..n` encoded by `Fin n`. -/
noncomputable def A (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if IsPerfectPower (i.val + j.val + 2) then 1 else 0

open Classical in
/-- A293462(n): the number of pairs `(i, j)` in `1..n` with `i + j` a perfect power. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    fun p => IsPerfectPower (p.1.val + p.2.val + 2)).card

theorem main :
    (∀ n : ℕ, ((A n).charpoly.eval Real.goldenRatio = 0 ∧
        (A n).charpoly.eval Real.goldenConj = 0) ↔ n ∈ ({6, 8, 9} : Finset ℕ)) ∧
      ∀ n : ℕ, 1 ≤ n → a n < a (n + 1) := by
  sorry

end OMA.S_oeis_a293462
