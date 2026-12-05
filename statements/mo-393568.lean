import Mathlib
/-! # Implications of combinatorial results towards discrete function theory on circle packings
https://mathoverflow.net/questions/393568

An example other than four coloring: graph connectivity and propagation of maxima give the maximum-modulus principle for the radius derivative of an unbranched Euclidean circle-packing map. The carrier map sends corresponding centers to one another and is affine on each face. `corners v` lists the ordered pairs of consecutive petals about v, one per incident triangle. We only need paths to the boundary, not simple connectivity. The angle formula is the cosine law for a triangle of three mutually tangent disks.
-/
namespace OMA.S_mo_393568
open Finset
noncomputable def angle (a b c : ℝ) := Real.arccos (1 - 2 * (b / (a+b)) * (c / (a+c)))
structure Packing {V : Type} (corners : V → Finset (V × V)) (boundary : Set V) where
  center : V → ℂ
  radius : V → ℝ
  pos : ∀ v, 0 < radius v
  tangent : ∀ v t, t ∈ corners v → dist (center v) (center t.1) = radius v + radius t.1 ∧ dist (center v) (center t.2) = radius v + radius t.2 ∧ dist (center t.1) (center t.2) = radius t.1 + radius t.2
  flat : ∀ v, v ∉ boundary → ∑ t ∈ corners v, angle (radius v) (radius t.1) (radius t.2) = 2 * Real.pi

theorem main : ∀ (V : Type) [Fintype V] [Nonempty V] (corners : V → Finset (V × V)) (B : Set V),
  (∀ v, ∃ w ∈ B, Relation.ReflTransGen (fun x y => ∃ z, (y,z) ∈ corners x) v w) →
  ∀ P Q : Packing corners B, ∃ w ∈ B, ∀ v, Q.radius v / P.radius v ≤ Q.radius w / P.radius w := by sorry
end OMA.S_mo_393568
