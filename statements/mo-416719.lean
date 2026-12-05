import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Basic

/-!
# Has anyone met this "q-character" table for S₄?

Source: https://mathoverflow.net/questions/416719 (2022).
Credit: @yhay81

The question displays a `q`-analogue of the character table of `S₄`. Its columns are indexed
by representations `2+1+1, 3+1, 2+2, 1+1+1+1, 4` and its rows by classes `4, 2+2, 3+1, 2+1+1,
1+1+1+1`, with entries polynomial in `q` (`[n]_q = 1 + q + ⋯ + q^(n-1)`). It states that the
rows are orthogonal for the pairing `⟨u, v⟩ = ∑_λ a(λ) u_λ v_λ` with weights
`a = (q², q, q, q, 1)` on the columns in the same order.

Stated here: that row orthogonality, for `q` in an arbitrary commutative ring. Row `i` of `T`
is the row of the question's table in the order given there, and `a` lists the weights in the
column order of the table.

Not stated here: the column orthogonality (whose pairing is cut off in the source), the
specialisation to the ordinary character table at `q = 1`, and the actual question (whether
the table is known, and its relation to Okada algebras).
-/

namespace OMA.S_mo_416719

/-- The question's `q`-character table of `S₄` (rows: classes `4, 2+2, 3+1, 2+1+1, 1+1+1+1`;
columns: representations `2+1+1, 3+1, 2+2, 1+1+1+1, 4`). -/
def T {R : Type} [CommRing R] (q : R) : Matrix (Fin 5) (Fin 5) R :=
  !![1, -q, 0, -q, q ^ 2;
    -1, -1, q * (1 + q), q, q;
    0, 0, -1, q, q;
    -1, q, 0, -1, q;
    1 + q + q ^ 2, 1 + q + q ^ 2, 1 + q, 1, 1]

/-- The weights `a(λ)` of the pairing, in the column order of `T`. -/
def a {R : Type} [CommRing R] (q : R) : Fin 5 → R := ![q ^ 2, q, q, q, 1]

/-- Distinct rows of the `q`-character table are orthogonal for the pairing with weights `a`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (q : R) (i j : Fin 5), i ≠ j →
      ∑ k, a q k * T q i k * T q j k = 0 := by
  sorry

end OMA.S_mo_416719
