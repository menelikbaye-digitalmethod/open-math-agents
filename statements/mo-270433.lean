import Mathlib
/-! # Simplicial approximation of a fibration
https://mathoverflow.net/questions/270433 -/
namespace OMA.S_mo_270433
abbrev I := unitInterval
/-- Homotopy lifting with parameter space Z. -/
def Lifts (f : I → I) (Z : Type) [TopologicalSpace Z] := ∀ (g : C(Z,I)) (H : C(Z × I,I)), (∀ z, H (z,0) = f (g z)) → ∃ L : C(Z × I,I), (∀ z, L (z,0) = g z) ∧ ∀ z t, f (L (z,t)) = H (z,t)
/-- Edges of the domain are the four consecutive quarter intervals. Their vertex images are 0,0,1,0,1 in the unsubdivided target edge. -/
noncomputable def values (x : ℝ) := if x ≤ 1/4 then 0 else if x ≤ 1/2 then 4*x-1 else if x ≤ 3/4 then 3-4*x else 4*x-3
/-- Carrier criterion for simplicial approximation into an edge: at an endpoint the image must equal that endpoint, and in the interior the whole closed edge is allowed. -/
def Approximates (q p : I → I) := ∀ x, (p x = 0 → q x = 0) ∧ (p x = 1 → q x = 1)
/-- Even for the identity (a singleton-fiber bundle), the approximation can fail point lifting and have a non-path-connected fiber, unlike the singleton fiber of the identity. -/
theorem main : (∀ (Z : Type) [TopologicalSpace Z], Lifts id Z) ∧ ∃ q : C(I,I), (∀ x, (q x : ℝ) = values x) ∧ Approximates q id ∧ ¬ Lifts q Unit ∧ ¬ PathConnectedSpace {x : I // q x = 1} := by sorry
end OMA.S_mo_270433
