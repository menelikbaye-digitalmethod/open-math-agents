import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Real.Basic

/-!
# Transition maps between coordinate charts on the Grassmann manifold

Source: https://mathoverflow.net/questions/425670
Credit: @yhay81

The question considers the Grassmannian `Gr_{n,k}` of `k`-dimensional subspaces of `ℝ^n` and
the map `φ : ℝ^{(n-k) × k} → Gr_{n,k}`, `A ↦ col (I_k over A)`, sending a matrix to the column
space of the `n × k` matrix with `I_k` on top of `A`. It states that `φ` is an injection into
`Gr_{n,k}`, and then asks for the transition maps between two such charts.

The first claim is stated here, with `m = n - k` and the rows of `(I_k over A)` indexed by
`Fin k ⊕ Fin m`: the column space of `(I_k over A)` is `k`-dimensional (so `φ A` is a point of
`Gr_{n,k}`), and `φ A = φ B` implies `A = B`.

Not stated here: the other charts `φ_{i_1, …, i_k}`, the atlas claim, and the transition maps
the question asks for.
-/

namespace OMA.S_mo_425670

/-- The column space of the matrix `(I_k over A)`. -/
noncomputable def colSpace {k m : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) :
    Submodule ℝ (Fin k ⊕ Fin m → ℝ) :=
  LinearMap.range (Matrix.fromRows (1 : Matrix (Fin k) (Fin k) ℝ) A).mulVecLin

/-- `φ A = col (I_k over A)` is `k`-dimensional, and `φ` is injective. -/
theorem main :
    ∀ (k m : ℕ) (A B : Matrix (Fin m) (Fin k) ℝ),
      Module.finrank ℝ (colSpace A) = k ∧ (colSpace A = colSpace B → A = B) := by
  sorry

end OMA.S_mo_425670
