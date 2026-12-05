import Mathlib

/-!
# Real part of eigenvalues and Laplacian

Source: https://mathoverflow.net/questions/323612
Credit: @pankajarm

What is stated: the three spectral facts about the two explicit 6 x 6 matrices of the question,
whose different behaviour the asker wants explained. With `A₁` the first matrix (lower left block
the graph Laplacian of the path on three vertices) and `A₂` the second one (lower left block the
graph Laplacian plus the identity):
(1) every eigenvalue of `A₁` has non-negative real part;
(2) `0` is an eigenvalue of `A₁`, so the smallest real part of an eigenvalue of `A₁` is zero;
(3) every eigenvalue of `A₂` has strictly positive real part.
Reading choices: the matrices are copied entry by entry from the question and taken over the complex
numbers; `mu` is an eigenvalue of `A` when `A *ᵥ v = mu • v` for some nonzero complex vector `v`
(all complex eigenvalues are covered, not only the real ones).
Asks left out: the question asks for an explanation of the contrast; what is recorded here is the
precise contrast itself (the two facts the asker reports from computation), with a proof that uses
the positive definiteness of the lower left block in case (3), which is the explanation. No general
theorem about block matrices of this shape is stated.
How it is settled: proved in the proof file. Eliminating the second half of an eigenvector gives
`mu^2 x - mu D x + L x = 0`; pairing with the conjugate of `x` gives a quadratic for `mu` with
real coefficients whose roots have the stated sign of the real part.
-/

namespace OMA.S_mo_323612

/-- The first matrix of the question. -/
def A₁ : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, 0, 0, -1, 0, 0;
     0, 0, 0, 0, -1, 0;
     0, 0, 1, 0, 0, -1;
     2, -2, 0, 0, 0, 0;
     -2, 4, -2, 0, 0, 0;
     0, -2, 2, 0, 0, 0]

/-- The second matrix of the question (identity added to the lower left block). -/
def A₂ : Matrix (Fin 6) (Fin 6) ℂ :=
  !![1, 0, 0, -1, 0, 0;
     0, 0, 0, 0, -1, 0;
     0, 0, 1, 0, 0, -1;
     3, -2, 0, 0, 0, 0;
     -2, 5, -2, 0, 0, 0;
     0, -2, 3, 0, 0, 0]

theorem main :
    (∀ (μ : ℂ) (v : Fin 6 → ℂ), v ≠ 0 → A₁.mulVec v = μ • v → 0 ≤ μ.re) ∧
    (∃ v : Fin 6 → ℂ, v ≠ 0 ∧ A₁.mulVec v = (0 : ℂ) • v) ∧
    (∀ (μ : ℂ) (v : Fin 6 → ℂ), v ≠ 0 → A₂.mulVec v = μ • v → 0 < μ.re) := by sorry

end OMA.S_mo_323612
