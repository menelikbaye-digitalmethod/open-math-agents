import Mathlib

/-! # Chern character (form) of a Gauss-Manin connection
Source: https://mathoverflow.net/questions/244457

Use the angular tangent frame on the base circle (tangent coordinates in ℝ).
In the product fibration, the classes of 1 and of the fiber's angular form give
a constant basis of the total, ungraded fiber cohomology H⁰ ⊕ H¹. Endomorphisms
in this frame are two-by-two complex matrices. We prove the computation for
*every* curvature two-form in these frames, hence in particular for the induced
Gauss-Manin connection. No flatness assumption is needed on a circle. -/
namespace OMA.S_mo_244457

abbrev EndH := Matrix (Fin 2) (Fin 2) ℂ
abbrev CurvatureField := Circle → (ℝ [⋀^Fin 2]→ₗ[ℝ] EndH)

/-- Evaluation of the degree `2*k` Chern-Weil form on tangent vectors at `x`:
trace of the k-fold wedge product of the normalized curvature, divided by k!.
The permutation sum antisymmetrizes the ordered matrix product; the factor
`2^k` accounts for the two alternating arguments in each curvature factor. -/
noncomputable def ch (F : CurvatureField) (k : ℕ) (x : Circle) (v : Fin (k*2) → ℝ) : ℂ :=
  ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ ^ k / ((k.factorial : ℂ) * 2^k)) *
  ∑ σ : Equiv.Perm (Fin (k*2)), (((σ.sign : ℤˣ) : ℤ) : ℂ) *
    Matrix.trace (List.ofFn (fun i : Fin k => F x (fun j : Fin 2 =>
      v (σ (finProdFinEquiv (i,j)))))).prod

theorem main : ∀ (F : CurvatureField) (k : ℕ) (x : Circle) (v : Fin (k*2) → ℝ),
    ch F k x v = if k = 0 then 2 else 0 := by sorry

end OMA.S_mo_244457
