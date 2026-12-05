import Mathlib

/-! # Bochner-Weitzenbock formula for flat bundle Laplacian
https://mathoverflow.net/questions/210893

Counterexample model on the standard metric circle of length 2π. Sections of the
trivial complex plane bundle and coefficients of one-forms in dx are periodic
pairs of functions. In the unitary trivialization dᴴ is differentiation,
δᴴ(b dx) = -b' by periodic integration by parts. The connection matrix is
A dx; it is automatically flat in dimension one. On zero-forms only the
Ψ* dᴴ and δᴴ Ψ summands survive.
-/
namespace OMA.S_mo_210893
open scoped ContDiff
abbrev V := ℂ × ℂ
def B (u v : V) : ℂ := u.1*v.2 + u.2*v.1
noncomputable def cartan (v : V) : V := (-star v.2, -star v.1)
noncomputable def H (u v : V) : ℂ := -(B u (cartan v))
noncomputable def A (a : ℝ → ℝ) (x : ℝ) (u : V) : V := ((a x : ℂ)*u.1, -(a x : ℂ)*u.2)
def SmoothCircle {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (u : ℝ → F) : Prop :=
  ContDiff ℝ ∞ u ∧ Function.Periodic u (2 * Real.pi)
/-- Degree-zero mixed term, with Ψ* given by the Hermitian coefficient A contracting dx. -/
noncomputable def mixed (a : ℝ → ℝ) (u : ℝ → V) (x : ℝ) : V :=
  A a x (deriv u x) - deriv (fun t => A a t (u t)) x
/-- Does the claimed vanishing hold even on this family of flat circle bundles?
The displayed fiber identities express B-parallelness and H-self-adjointness. -/
theorem main : ∀ (a : ℝ → ℝ), SmoothCircle a →
    (∀ x u v, B (A a x u) v + B u (A a x v) = 0) →
    (∀ x u v, H (A a x u) v = H u (A a x v)) →
    ∀ u : ℝ → V, SmoothCircle u → ∀ x, mixed a u x = 0 := by sorry
end OMA.S_mo_210893
