import Mathlib

/-! # Which polytopes can be deformed while keeping their edge-lengths?
https://mathoverflow.net/questions/373754

An affirmative example: the right triangular prism, a 3-polytope with triangular
facets (so not a zonotope). Use the product face structure of a triangle times a
segment: two distinct vertices are adjacent just when exactly one index differs. The
deformation is by nonsingular linear maps, hence takes the entire convex hull
and its face lattice along. Squared Euclidean distances are in Cartesian coordinates.
-/
namespace OMA.S_mo_373754
abbrev V := Fin 3 × Bool
abbrev E := Fin 3 → ℝ
def p (v : V) : E := ![if v.1 = 1 then 1 else 0, if v.1 = 2 then 1 else 0, if v.2 then 1 else 0]
def ds (a b : E) : ℝ := (a 0-b 0)^2 + (a 1-b 1)^2 + (a 2-b 2)^2
theorem main : ∃ F : ℝ → E →ₗ[ℝ] E,
 (∀ x, ContinuousOn (fun t => F t x) (Set.Icc 0 1)) ∧
 (∀ x, F 0 x = x) ∧ (∀ t ∈ Set.Icc 0 1, Function.Bijective (F t)) ∧
 (∀ t ∈ Set.Icc 0 1, ∀ u v : V, (u.1 = v.1 ∨ u.2 = v.2) → ds (F t (p u)) (F t (p v)) = ds (p u) (p v)) ∧
 (∃ u v : V, ∀ a b : V, ds (p a) (p b) < ds (F 1 (p u)) (F 1 (p v))) := by sorry
end OMA.S_mo_373754
