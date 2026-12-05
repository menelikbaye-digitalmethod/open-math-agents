import Mathlib
/-! # Homogeneity degree one functions of a matrix argument
https://mathoverflow.net/questions/122587

Affine charts on the rays of symmetric matrices. A list of arbitrary symmetric directions specifies an ordinary mixed derivative (including coordinate partials). Chart differentiation recursively acts only on the profile on the fixed hyperplane L=1. For the definite example we give its supporting linear forms in homogeneous spectral coordinates.
-/
namespace OMA.S_mo_122587
abbrev M := Matrix (Fin 3) (Fin 3) ℝ
def rot (O : M) := O * O.transpose = 1 ∧ O.det = 1
noncomputable def mixed (f : M → ℝ) : List M → M → ℝ
 | [], X => f X
 | H::hs, X => deriv (fun t : ℝ => mixed f hs (X+t • H)) 0
noncomputable def profile (L : M →ₗ[ℝ] ℝ) (g : M → ℝ) : List M → M → ℝ
 | [], Y => g Y
 | H::hs, Y => deriv (fun t : ℝ => (1+t*L H)^((1:ℤ)-hs.length) * profile L g hs ((1+t*L H)⁻¹ • (Y+t • H))) 0
noncomputable def val (X : M) (h : X.PosDef) := (∑ i, Real.sqrt (h.isHermitian.eigenvalues i))^2

theorem main :
 (∀ (f : M → ℝ), (∀ O A, rot O → A.IsSymm → f (O*A*O.transpose) = f A) → (∀ (a : ℝ) (A : M), A.IsSymm → f (a • A) = a*f A) →
 ∀ (L : M →ₗ[ℝ] ℝ) (hs : List M), (∀ H ∈ hs, H.IsSymm) → ∀ X : M, X.IsSymm → L X ≠ 0 → mixed f hs X = (L X)^((1:ℤ)-hs.length) * profile L f hs ((L X)⁻¹ • X)) ∧
 (∀ (X : M) (h : X.PosDef), IsLeast {v : ℝ | ∃ w : Fin 3 → ℝ, (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ v = ∑ i, h.isHermitian.eigenvalues i / w i} (val X h)) := by sorry
end OMA.S_mo_122587
