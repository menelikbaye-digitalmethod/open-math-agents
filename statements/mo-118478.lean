import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Complex.Basic

/-!
# Eigenvalues of the products of a fixed unitary matrix with diagonal unitary matrices

Source: https://mathoverflow.net/questions/118478 (asked in January 2013).
Credit: @yhay81

For a unitary `U` let `S_U = {spec(DU) | D runs over all diagonal unitary matrices}`, where
`spec(X)` is the set of eigenvalues of `X`. The question's second example says: if `U` is the
cyclic permutation matrix (`U e_j = e_{j+1}`, indices mod the size, i.e. ones just below the
diagonal and in the top right corner), then
`S_U = {{w a, w² a, …, wⁿ a} | a ∈ ℂ₁, w a primitive root of 1}`, where `ℂ₁` is the unit
circle and `n` is the size of `U` (so `w` is a primitive `n`-th root of unity).

Stated here: that example, for every size `n + 1 ≥ 1` (indices `Fin (n + 1)`, arithmetic mod
`n + 1`). A diagonal unitary matrix is `diagonal d` with `‖d i‖ = 1`, and `spec(X)` is the set of
`μ : ℂ` with `X v = μ v` for some nonzero vector `v`.

Not stated here: the questions a), b), c) on `S_U` for random, other or Fourier `U`.
-/

namespace OMA.S_mo_118478

/-- The cyclic permutation matrix: `U i j = 1` when `i = j + 1` (mod `n + 1`), else `0`. -/
def cyc (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- The set of eigenvalues of `X`. -/
def spec {n : ℕ} (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Set ℂ :=
  {μ | ∃ v : Fin (n + 1) → ℂ, v ≠ 0 ∧ X.mulVec v = μ • v}

/-- `S_U` for the cyclic permutation `U` is `{{w a, w² a, …, w^(n+1) a} | ‖a‖ = 1, w primitive}`. -/
theorem main :
    ∀ n : ℕ,
      {s : Set ℂ | ∃ d : Fin (n + 1) → ℂ, (∀ i, ‖d i‖ = 1) ∧
          s = spec (Matrix.diagonal d * cyc n)} =
        {s : Set ℂ | ∃ a w : ℂ, ‖a‖ = 1 ∧ IsPrimitiveRoot w (n + 1) ∧
          s = {z | ∃ k ∈ Finset.Icc 1 (n + 1), z = w ^ k * a}} := by
  sorry

end OMA.S_mo_118478
