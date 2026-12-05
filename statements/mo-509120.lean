import Mathlib

/-!
# (Homological) interpretation of the Moore penrose number

Source: https://mathoverflow.net/questions/509120 (Mare, 15 March 2026).
Credit: @yhay81

For a finite dimensional algebra with Cartan matrix `W` (unitriangular), the question sets
`M := W - id` and defines the Moore-Penrose number as the sum of all entries of the
Moore-Penrose inverse `N` of `M`. It notes that for many algebras this number is a natural
number, and that some connected posets give a non-integer value. A comment names the smallest
such example: the "M"-shaped poset on `{0, 1, 2, 3, 4}` with cover relations
`2 < 4`, `2 < 3`, `1 < 4`, `0 < 3`.

That example is stated here. For the incidence algebra of a poset the Cartan matrix has entry
`1` at `(i, j)` exactly when `j ≤ i` (up to transposition), so `M` has entry `1` at `(i, j)`
exactly when `j < i`. This poset has no chains of length two, so the strict relations are
exactly the four covers. The Moore-Penrose inverse is characterised by the four Penrose
equations `M N M = M`, `N M N = N`, `(M N)ᵀ = M N`, `(N M)ᵀ = N M`, so the statement says: every
real matrix `N` satisfying them has entry sum `4 / 3`, which is not an integer. (Using the
transposed convention for `W` transposes `N` and leaves the sum unchanged.)

Not stated here: the general criterion for integrality and the homological interpretation
asked for in the question.
-/

namespace OMA.S_mo_509120

theorem main :
    ∀ M : Matrix (Fin 5) (Fin 5) ℝ,
      M = !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 1, 0, 1, 0, 0; 0, 1, 1, 0, 0] →
      ∀ N : Matrix (Fin 5) (Fin 5) ℝ,
        M * N * M = M → N * M * N = N → (M * N).transpose = M * N → (N * M).transpose = N * M →
          ∑ i, ∑ j, N i j = 4 / 3 ∧ ¬ ∃ k : ℤ, ∑ i, ∑ j, N i j = k := by
  sorry

end OMA.S_mo_509120
