import Mathlib

/-! Source: https://mathoverflow.net/questions/472987 -/

open scoped Topology

namespace OMA.S_mo_472987

/-- For the topological forgetful functor Top → Set, the unit of reflection
into the full subcategory of indiscrete spaces is universal, but need not
be initial. The source here has two points with the discrete topology. -/
theorem main :
    Continuous[⊥, ⊤] (id : Bool → Bool) ∧
    (∀ (Y : Type) (f : Bool → Y), Continuous[⊥, ⊤] f →
      ∃! g : Bool → Y, Continuous[⊤, ⊤] g ∧ g ∘ id = f) ∧
    (TopologicalSpace.induced (id : Bool → Bool) (⊤ : TopologicalSpace Bool) ≠ ⊥) :=
  by sorry

end OMA.S_mo_472987
