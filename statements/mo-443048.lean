import Mathlib
/-! # Continuity of solutions of Elliptic PDE with respect to parameters
https://mathoverflow.net/questions/443048

Given the solutions in the question for nonzero parameter, they can always be extended at zero to give a family that is not even pointwise continuous. The forcing is arbitrary.
-/
namespace OMA.S_mo_443048
open scoped ContDiff
noncomputable def lap (v : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (deriv (fun x => v (x,p.2))) p.1 + deriv (deriv (fun y => v (p.1,y))) p.2

def Solves (f : SchwartzMap (ℝ × ℝ) ℝ) (a : ℝ) (v : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ v ∧ ∀ p, lap v p + Real.exp (v p) = a * f p

theorem main : ∀ (f : SchwartzMap (ℝ × ℝ) ℝ) (u : ℝ → ℝ × ℝ → ℝ),
    (∀ a ≠ 0, Solves f a (u a)) →
    ∃ w : ℝ → ℝ × ℝ → ℝ, (∀ a ≠ 0, w a = u a) ∧
      (∀ a, Solves f a (w a)) ∧ ¬ ContinuousAt (fun a => w a (0,0)) 0 := by sorry
end OMA.S_mo_443048
