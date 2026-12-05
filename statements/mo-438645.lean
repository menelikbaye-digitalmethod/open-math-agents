import Mathlib
/-! # The minimal surface equation in a Riemannian metric
https://mathoverflow.net/questions/438645

Pointwise coordinate formulation. Slot zero is vertical and slots `i.succ` are horizontal. `dg a b c` is the a-th partial of the metric entry b,c, and p,X are the coordinate first and second partials of the height function. Minimality means that the induced trace of the ambient covariant second derivative of the immersion has zero normal component, i.e. is tangent.
-/
namespace OMA.S_mo_438645
abbrev I := Fin 2
abbrev J := Fin 3
abbrev M := Matrix J J ℝ
def T (p : I → ℝ) (i : I) : J → ℝ := Fin.cases (p i) (fun j => if i = j then 1 else 0)
noncomputable def weights (g : M) (p : I → ℝ) : Matrix I I ℝ := (Matrix.of (fun i j => ∑ a, ∑ b, T p i a * g a b * T p j b))⁻¹
noncomputable def christ (g : M) (dg : J → M) (c a b : J) : ℝ := (∑ d, g⁻¹ c d * (dg a b d + dg b a d - dg d a b)) / 2
/-- Trace of the ambient covariant acceleration: second partial of the parametrization plus the connection term. -/
noncomputable def curvatureRep (w : Matrix I I ℝ) (C : J → J → J → ℝ) (p : I → ℝ) (X : Matrix I I ℝ) (c : J) : ℝ := ∑ i, ∑ j, w i j * ((if c = 0 then X i j else 0) + ∑ a, ∑ b, T p i a * T p j b * C c a b)
def expanded (C : J → J → J → ℝ) (p : I → ℝ) (i j : I) (c : J) := C c i.succ j.succ + p i * C c 0 j.succ + p j * C c i.succ 0 + p i * p j * C c 0 0
theorem main : ∀ (g : M) (_hg : g.PosDef) (dg : J → M) (p : I → ℝ) (X : Matrix I I ℝ),
 let w := weights g p
 let C := christ g dg
 let V := curvatureRep w C p X
 (∃ v : I → ℝ, ∀ c, V c = ∑ i, v i * T p i c) ↔
 (∑ i, ∑ j, w i j * (X i j + expanded C p i j 0)) - (∑ k, p k * ∑ i, ∑ j, w i j * expanded C p i j k.succ) = 0 := by sorry
end OMA.S_mo_438645
