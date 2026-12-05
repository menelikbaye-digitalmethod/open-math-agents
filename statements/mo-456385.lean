import Mathlib

/-!
# Exponential growth of shortest vector norm for successive lattices corresponding to powers of a matrix

Source: https://mathoverflow.net/questions/456385
Credit: @faddat

The question: Let `A ∈ M_{2×2}(ℤ)` be a two by two integer matrix such that `0, ±1` are not
eigenvalues of `A` and `|det(A)| > 1`. Let
`δ_n := min { ‖x‖₂ : x ∈ A^n ℤ² \ {0} }`.
I would like to understand for which matrices `A` there exists `α > 1` such that
`α^n = O(δ_n)`, i.e. `δ_n` has at least exponential growth. In particular is it true for all
such `A` (such that `0, ±1` are not eigenvalues of `A` and `|det(A)| > 1`)?

Formalisation choices.
* `norm2 v` is the Euclidean norm `√(v₀² + v₁²)` of an integer vector `v ∈ ℤ²`.
* `delta A n` is the infimum of `norm2 x` over the nonzero vectors `x` of the lattice
  `A^n ℤ² = { A^n y : y ∈ ℤ² }`. A lattice is discrete, so this infimum is the minimum of the
  question (and the set is nonempty because `det A ≠ 0`).
* `0, 1, -1 are not eigenvalues of A` is stated for the real matrix obtained from `A`, through
  Mathlib's `Module.End.HasEigenvalue` (these three numbers are real, so being an eigenvalue over
  `ℝ` or over `ℂ` is the same thing).
* `α^n = O(δ_n)` is Mathlib's `=O[atTop]` for the two sequences `n ↦ α^n` and `n ↦ δ_n`.
The statement is the asked claim: for every such `A` there is `α > 1` with `α^n = O(δ_n)`.
-/

namespace OMA.S_mo_456385

open Filter Asymptotics

/-- Euclidean norm of an integer vector of the plane. -/
noncomputable def norm2 (v : Fin 2 → ℤ) : ℝ :=
  Real.sqrt ((v 0 : ℝ) ^ 2 + (v 1 : ℝ) ^ 2)

/-- `δ_n`: the length of a shortest nonzero vector of the lattice `A^n ℤ²`. -/
noncomputable def delta (A : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ y : Fin 2 → ℤ, (A ^ n).mulVec y ≠ 0 ∧ r = norm2 ((A ^ n).mulVec y)}

/-- If `0, ±1` are not eigenvalues of the integer `2×2` matrix `A` and `|det A| > 1`, then the shortest vector length `δ_n` of `A^n ℤ²` grows at least exponentially. -/
theorem main : ∀ A : Matrix (Fin 2) (Fin 2) ℤ,
    (∀ μ ∈ ({0, 1, -1} : Set ℝ),
      ¬ Module.End.HasEigenvalue (Matrix.toLin' (A.map (Int.cast : ℤ → ℝ))) μ) →
    1 < |A.det| →
    ∃ α : ℝ, 1 < α ∧ (fun n : ℕ => α ^ n) =O[atTop] (delta A) := by
  sorry

end OMA.S_mo_456385
