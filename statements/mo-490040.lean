import Mathlib
/-! # Change of variables of Laplacian on Hermitian matrices
https://mathoverflow.net/questions/490040

Trace metric normalization. `lap` takes the trace of the Hessian in the Hermitian Cartesian frame (diagonal units and real/imaginary off-diagonal units of length √2). `orbit` expands conjugation by a unitary two-column rotation at fixed spectrum. The angular Laplacian is the weighted sum of squares along these rotations on the flag orbit. `radial` uses the expanded logarithmic derivative of the squared Vandermonde.
-/
namespace OMA.S_mo_490040
open Matrix
open scoped Matrix.Norms.L2Operator
abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
noncomputable def D {n} (l : Fin n → ℝ) : M n := diagonal (fun i => (l i : ℂ))
noncomputable def H {n} (i j : Fin n) : M n := single i i 1 - single j j 1
noncomputable def B {n} (i j : Fin n) (z : ℂ) : M n := single i j z + single j i (star z)
noncomputable def orbit {n} (l : Fin n → ℝ) (i j : Fin n) (z : ℂ) (t : ℝ) : M n := D l + ((l j-l i)*Real.sin t*Real.cos t) • B i j z + ((l j-l i)*Real.sin t^2) • H i j
noncomputable def second {n} (f : M n → ℝ) (x v : M n) := fderiv ℝ (fderiv ℝ f) x v v
noncomputable def lap {n} (f : M n → ℝ) (x : M n) := (∑ i, second f x (single i i 1)) + ∑ i, ∑ j ∈ Finset.Ioi i, (second f x (B i j 1) + second f x (B i j Complex.I))/2
noncomputable def radial {n} (f : M n → ℝ) (l : Fin n → ℝ) := (∑ i, second f (D l) (single i i 1)) + ∑ i, ∑ j ∈ Finset.Ioi i, 2 / (l i-l j) * fderiv ℝ f (D l) (H i j)
noncomputable def angular {n} (f : M n → ℝ) (l : Fin n → ℝ) := ∑ i, ∑ j ∈ Finset.Ioi i, (deriv (deriv (f ∘ orbit l i j 1)) 0 + deriv (deriv (f ∘ orbit l i j Complex.I)) 0)/(2*(l j-l i)^2)

theorem main : ∀ (n : ℕ) (l : Fin n → ℝ), Function.Injective l → ∀ (U : Matrix.unitaryGroup (Fin n) ℂ) (F : M n → ℝ), ContDiff ℝ 2 F →
 let f := fun A : M n => F (U.val * A * U.val.conjTranspose)
 lap f (D l) = radial f l + angular f l := by sorry
end OMA.S_mo_490040
