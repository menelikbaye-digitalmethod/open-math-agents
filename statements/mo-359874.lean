import Mathlib
/-! # Is this 1-form harmonic?
https://mathoverflow.net/questions/359874

Coordinate counterexample formulation. Take the connected oriented compact cylinder
(R/2πZ)² × [0,1] and the circle projection u=[x], so h=dx. Consider metrics
A(x)² dx² + B(x)² dy² + C(x)² dt². The positive smooth periodic scale
factors define a metric globally. The normal is ±∂t/C, hence the Neumann
condition holds. The volume density is ABC and grad x = ∂x/A²; thus the
harmonic map equation in the angular coordinate is ∂x(ABC/A²)=0.
On t=1 the rotated dual of dx is (B/A)dy, closed iff ∂x(B/A)=0.
Failure of closedness also rules out harmonicity on this closed boundary.
-/
namespace OMA.S_mo_359874
open scoped ContDiff

def Scale (f : ℝ → ℝ) : Prop := ContDiff ℝ ∞ f ∧ Function.Periodic f (2 * Real.pi) ∧ ∀ x, 0 < f x

theorem main : ∀ A B C : ℝ → ℝ, Scale A → Scale B → Scale C →
    (∀ x, HasDerivAt (fun s => A s * B s * C s / A s ^ 2) 0 x) →
    ∀ x, HasDerivAt (fun s => B s / A s) 0 x := by sorry
end OMA.S_mo_359874
