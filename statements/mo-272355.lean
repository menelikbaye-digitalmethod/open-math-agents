import Mathlib
/-! # Characterising critical points of the squared exterior-square energy
https://mathoverflow.net/questions/272355

Use the oriented flat open unit ball in three-space, with interior variations. The energy density in Cartesian coordinates is half the sum of squares of the two-by-two minors. The critical point equation is the contracted Euler–Lagrange equation given in the question.
-/
namespace OMA.S_mo_272355
open scoped ContDiff
open MeasureTheory
abbrev V := Fin 3 → ℝ
noncomputable def grad (u : V → ℝ) (p : V) : V := fun i => deriv (fun t => u (Function.update p i t)) (p i)
noncomputable def area (f : V → V) (a b : Fin 3) (p : V) : V := crossProduct (grad (fun x => f x a) p) (grad (fun x => f x b) p)
noncomputable def curlArea (f : V → V) (a b : Fin 3) (p : V) : V :=
 let D := fun i => grad (fun x => area f a b x i) p
 ![D 2 1 - D 1 2, D 0 2 - D 2 0, D 1 0 - D 0 1]
noncomputable def density (f : V → V) (p : V) := (∑ a : Fin 3, ∑ b : Fin 3, ∑ i : Fin 3, (area f a b p i)^2)/4
abbrev domain := Metric.ball (0 : V) 1
def stationary (f : V → V) : Prop := ∀ p ∈ domain, ∀ a, (∑ b : Fin 3, dotProduct (grad (fun x => f x b) p) (curlArea f a b p)) = 0
theorem main : ∃ f : V → V, ContDiff ℝ ∞ f ∧ IntegrableOn (density f) domain ∧ stationary f ∧ ∃ p ∈ domain, ∃ a b, curlArea f a b p ≠ 0 := by sorry
end OMA.S_mo_272355
