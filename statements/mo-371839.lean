import Mathlib
/-! # Etale maps from smooth affinoids to balls
https://mathoverflow.net/questions/371839

We give the obstruction on rational points in ball coordinates. The smooth affinoid
counterexample is the finite disjoint union of standard balls of dimensions 0 and 1
(affinoid algebra `K × K⟨T⟩`). In standard smooth charts, étaleness implies that
the coordinate map has invertible derivative. We rule out even this necessary
condition, allowing arbitrary functions on rational points. -/
namespace OMA.S_mo_371839
abbrev Coord (K : Type*) (n : ℕ) := Fin n → K
def Ball (K : Type*) [NormedField K] (n : ℕ) := {x : Coord K n // ‖x‖ ≤ 1}
/-- In these standard charts (the unit polydisc is open on nonarchimedean
rational points), the differential must be an isomorphism at each point. -/
def InvertibleDifferential {K : Type*} [NontriviallyNormedField K] {d n : ℕ}
    (f : Ball K d → Ball K n) : Prop :=
  ∀ x : Ball K d, ∃ (g : Coord K d → Coord K n) (L : Coord K d ≃L[K] Coord K n),
    (∀ y : Ball K d, g y.val = (f y).val) ∧ HasFDerivAt g L.toContinuousLinearMap x.val

theorem main : ∀ (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K],
  ¬ ∃ (n : ℕ) (f : Ball K 0 ⊕ Ball K 1 → Ball K n),
    InvertibleDifferential (fun x => f (.inl x)) ∧ InvertibleDifferential (fun x => f (.inr x)) := by sorry
end OMA.S_mo_371839
