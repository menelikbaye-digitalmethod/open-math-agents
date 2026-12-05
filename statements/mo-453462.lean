import Mathlib
/-! # Geometric interpretation of a connection whose horizontal fields generate all fields
https://mathoverflow.net/questions/453462

Local tangent-bundle coordinates near the zero section. `A` is the matrix of connection coefficients: the horizontal lift of `u` at `(x,v)` has vertical component `A x u v` (absorbing the conventional minus sign). `Gen` closes the smooth local horizontal fields under the real Lie algebra operations. -/
namespace OMA.S_mo_453462
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev Field (E : Type) := E × E → E × E
noncomputable def br (F G : Field E) : Field E := fun p => fderiv ℝ G p (F p) - fderiv ℝ F p (G p)
inductive Gen (U : Set (E × E)) (A : E → E →L[ℝ] E →L[ℝ] E) : Field E → Prop where
| hor (F : Field E) (hs : ContDiffOn ℝ ∞ F U) (h : ∀ p ∈ U, (F p).2 = A p.1 (F p).1 p.2) : Gen U A F
| add {F G} : Gen U A F → Gen U A G → Gen U A (F+G)
| scale (r : ℝ) {F} : Gen U A F → Gen U A (r • F)
| bracket {F G} : Gen U A F → Gen U A G → Gen U A (br F G)
| localEq {F G} : Gen U A F → Set.EqOn F G U → Gen U A G

theorem main : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (U : Set (E × E)) (hU : IsOpen U) (x : E) (hx : (x,0) ∈ U)
    (A : E → E →L[ℝ] E →L[ℝ] E) (hA : ContDiff ℝ ∞ A),
    (∀ F, Gen U A F → (F (x,0)).2 = 0) ∧ ∃ F : Field E, ContDiffOn ℝ ∞ F U ∧ ¬ Gen U A F := by sorry
end OMA.S_mo_453462
