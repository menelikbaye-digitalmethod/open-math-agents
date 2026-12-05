import Mathlib

/-! Source: https://mathoverflow.net/questions/474055 -/

namespace OMA.S_mo_474055

/-- A poset is realized by a closed transitive relation on X exactly when it
can be given a Hausdorff topology with closed order and obtained as a continuous
image of a closed subset of X. This applies in particular to compact metric X. -/
theorem main :
    ∀ (X P : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] [PartialOrder P],
      (∃ R : X → X → Prop, IsClosed {xy : X × X | R xy.1 xy.2} ∧ Transitive R ∧
        ∃ f : {x : X // R x x} → P, Function.Surjective f ∧
          ∀ x y, R x.val y.val ↔ f x ≤ f y) ↔
      (∃ (D : Set X) (t : TopologicalSpace P), letI := t
        IsClosed D ∧ T2Space P ∧ IsClosed {uv : P × P | uv.1 ≤ uv.2} ∧
          ∃ f : D → P, Continuous f ∧ Function.Surjective f) := by sorry

end OMA.S_mo_474055
