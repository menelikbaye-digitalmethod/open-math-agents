import Mathlib

/-!
# Affine solutions of the max-transport equation

For affine initial data L(x₁,x₂,0) = a x₁ + b x₂, the function
L(x₁,x₂,t) = a x₁ + b x₂ + t max(a,b) solves the PDE in the question.
We state the partial derivative assertions on all of ℝ, hence also for
positive time.

Source: https://mathoverflow.net/questions/227735
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_227735

def L (a b x y t : ℝ) := a * x + b * y + t * max a b

theorem main : ∀ a b x y t : ℝ,
    L a b x y 0 = a * x + b * y ∧
    HasDerivAt (fun s => L a b x y s) (max a b) t ∧
    HasDerivAt (fun s => L a b s y t) a x ∧
    HasDerivAt (fun s => L a b x s t) b y := by sorry

end OMA.S_mo_227735