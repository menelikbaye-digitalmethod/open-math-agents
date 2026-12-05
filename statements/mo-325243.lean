import Mathlib

/-!
# Gaussian expectation of an outer product divided by a norm: is it a multiple of `M⁻¹`?

Source: https://mathoverflow.net/questions/325243

Question (MathOverflow 325243, 2019). For a symmetric, invertible, positive definite matrix `M`,
the asker wants "at least the directional component" of
`E_{v ~ N(0, I)} [ v vᵀ / ‖M v‖₂ ]` (the norm is not squared).  After a change of variables and an
independence heuristic the asker concludes: "Leaving us with `M⁻¹ · C` for some scalar `C`.
Is this correct?"

`main` is exactly that claim, for every dimension `n` and every positive definite `M`: the
expectation exists (every entry of `v vᵀ / ‖M v‖₂` is integrable) and equals `C • M⁻¹` for some
real number `C`.

Conventions and reading choices.
* `N(0, I)` on `ℝⁿ` is Mathlib's `ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))`;
  `n : ℕ` ranges over all dimensions (the matrix is indexed by `Fin n`, 0-based).
* `‖M v‖₂` is the norm of `EuclideanSpace ℝ (Fin n)` (the Euclidean 2-norm) of
  `Matrix.toEuclideanLin M v`, i.e. of the vector `M v`.
* The random matrix `v vᵀ / ‖M v‖₂` has `(i, j)` entry `v i * v j / ‖M v‖₂`, and its expectation is
  taken entrywise (Bochner integral of each entry).  Each entry is integrable for positive definite
  `M` (it is bounded by a multiple of `‖v‖`), so no junk value of the Bochner integral is involved;
  integrability is nevertheless part of the claim.  At `v = 0` Lean's `x / 0 = 0` gives `0`; this
  is a null set and does not affect the integral.
* "symmetric, invertible, PD" is `Matrix.PosDef` (Hermitian, i.e. symmetric over `ℝ`, and positive
  definite), which implies invertibility; `M⁻¹` is Mathlib's `Matrix.inv`.
* "some scalar `C`" is an arbitrary real number (no sign or size restriction), the weakest reading
  of "the directional component is `M⁻¹`".
-/

namespace OMA.S_mo_325243

open MeasureTheory ProbabilityTheory

/-- The random matrix `v vᵀ / ‖M v‖₂` evaluated at `v ∈ ℝⁿ`: its `(i, j)` entry is
`v i * v j / ‖M v‖₂`, where `‖·‖` is the Euclidean norm of `EuclideanSpace ℝ (Fin n)` and
`M v = Matrix.toEuclideanLin M v`. -/
noncomputable def outerOverNorm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => v i * v j / ‖Matrix.toEuclideanLin M v‖

/-- The expectation `E_{v ~ N(0, I)} [ v vᵀ / ‖M v‖₂ ]`, taken entrywise: its `(i, j)` entry is
the Bochner integral of `v i * v j / ‖M v‖₂` against the standard Gaussian measure. -/
noncomputable def expectation {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    ∫ v, outerOverNorm M v i j ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- For every `n` and every positive definite `M : Matrix (Fin n) (Fin n) ℝ`, the expectation
`E_{v ~ N(0, I)} [ v vᵀ / ‖M v‖₂ ]` exists and is a real scalar multiple of `M⁻¹`. -/
theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), M.PosDef →
      (∀ i j : Fin n, Integrable (fun v => outerOverNorm M v i j)
          (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
        ∃ C : ℝ, expectation M = C • M⁻¹ := by
  sorry

end OMA.S_mo_325243
