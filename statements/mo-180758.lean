import Mathlib

/-!
# Another kind of the positivity of matrices

Source: https://mathoverflow.net/questions/180758
Credit: @pankajarm

What is stated: for an `n × n` complex matrix `M`, `Form M x` is the real part of `x† M x`,
`CurvePos M` is the positivity of the question (`x† M x ≥ 0` for all `x = (z, z^2, ..., z^n)`, `z`
complex) and `AllPos M` is ordinary positive semidefiniteness of the form (`x† M x ≥ 0` for all
complex vectors `x`). Two facts about the cone asked for are recorded.
(1) For `n = 2` the cone has the closed form `positive semidefinite`: a Hermitian `2 × 2` matrix is
positive in the sense of the question if and only if it is positive semidefinite.
(2) For `n = 3` this is no longer so (as the asker remarks, the notion is not positive
semidefiniteness): there is a Hermitian `3 × 3` matrix that is positive in the sense of the question
but not positive semidefinite, namely the one with rows `(0,0,-1)`, `(0,2,0)`, `(-1,0,0)`.
Reading choices: for Hermitian `M` the number `x† M x` is real, so `≥ 0` is read on its real part.
Indices run over `Fin n`, so the vector is `x i = z^(i+1)`.
Asks left out: a closed form of the cone for general `n` (and a test for a given matrix) is not
given; only the case `n = 2` is described completely, and `n = 3` is shown to differ from the
positive semidefinite cone.
How it is settled: proved in the proof file; (1) since `(z, z^2) = z (1, z)` and every vector with
nonzero first entry is a multiple of some `(1, z)`, with the boundary cases by a limit argument,
(2) since the form of the displayed matrix at `(z, z^2, z^3)` equals `4 (Im z)^2 |z|^2`, while at
`(1, 0, 1)` it equals `-2`.
-/

namespace OMA.S_mo_180758

/-- The real part of `x† M x`. -/
noncomputable def Form {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → ℂ) : ℝ :=
  (star x ⬝ᵥ M.mulVec x).re

/-- Positivity in the sense of the question: on the vectors `(z, z^2, ..., z^n)` only. -/
def CurvePos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ z : ℂ, 0 ≤ Form M (fun i : Fin n => z ^ ((i : ℕ) + 1))

/-- Positivity of the form on all complex vectors. -/
def AllPos {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ x : Fin n → ℂ, 0 ≤ Form M x

theorem main :
    (∀ M : Matrix (Fin 2) (Fin 2) ℂ, M.IsHermitian → (CurvePos M ↔ AllPos M)) ∧
    (∃ M : Matrix (Fin 3) (Fin 3) ℂ, M.IsHermitian ∧ CurvePos M ∧ ¬ AllPos M) := by sorry

end OMA.S_mo_180758
