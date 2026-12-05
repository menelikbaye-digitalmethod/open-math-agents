import Mathlib
/-! # Can two flat surfaces in the 3-sphere intersect in a surface?
https://mathoverflow.net/questions/500706

Use Cartesian coordinates on the unit sphere in R⁴. A single flat chart
suffices for the examples: the pullback metric in its plane coordinates is a
positive constant multiple of the Euclidean metric (tested on all velocities).
-/
namespace OMA.S_mo_500706
abbrev P := ℝ × ℝ
abbrev E := Fin 4 → ℝ
def FlatChart (S : Set E) : Prop := ∃ (U : Set P) (f : P → E) (c : ℝ),
  U.Nonempty ∧ IsOpen U ∧ IsPreconnected U ∧ ContDiff ℝ ⊤ f ∧
  Topology.IsEmbedding (fun x : U => f x) ∧ S = f '' U ∧ 0 < c ∧
  ∀ x ∈ U, (∑ i, (f x i)^2) = 1 ∧ ∀ v : P,
    (∑ i, (deriv (fun t : ℝ => f (x + t • v) i) 0)^2) = c * (v.1^2 + v.2^2)
theorem main : ∃ S T : Set E, FlatChart S ∧ FlatChart T ∧ S ≠ T ∧ FlatChart (S ∩ T) := by sorry
end OMA.S_mo_500706
