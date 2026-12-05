import Mathlib
/-! # Support of functions on compact groups, and their Fourier transforms
https://mathoverflow.net/questions/118977

Use SU(2) and its diagonal maximal torus in the principal angle coordinate,
with zero extension outside the fundamental interval. Class functions are
written on ambient matrices and only their restrictions to SU(2) matter.
-/
noncomputable section
namespace OMA.S_mo_118977
open Matrix MeasureTheory
abbrev M := Matrix (Fin 2) (Fin 2) ℂ
def ClassFn (f : M → ℂ) : Prop := ∀ a ∈ specialUnitaryGroup (Fin 2) ℂ, ∀ b ∈ specialUnitaryGroup (Fin 2) ℂ, f (a*b) = f (b*a)
def logFn (f : M → ℂ) (x : ℝ) : ℂ := if x ∈ Set.Ioc (-Real.pi) Real.pi then f !![Complex.exp (x * Complex.I), 0; 0, Complex.exp (-(x : ℂ) * Complex.I)] else 0
def ft (h : ℝ → ℂ) (ξ : ℝ) := ∫ x, Complex.exp (-(ξ*x : ℝ) * Complex.I) * h x
theorem main : ∀ f g : M → ℂ, ClassFn f → ClassFn g → Convex ℝ (tsupport (logFn f)) → Convex ℝ (tsupport (logFn g)) → ft (logFn f) = ft (logFn g) → tsupport (logFn f) = tsupport (logFn g) := by sorry
end OMA.S_mo_118977
