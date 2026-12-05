import Mathlib

/-! # Adjoints to forcing
https://mathoverflow.net/questions/321231

We use the locale presentation of the geometric-morphism question. The
presheaf topos on a poset is localic with frame of opens the downsets, and
its double-negation subtopos has frame of opens the double-negation fixed
points. Between localic toposes, geometric morphisms correspond to frame
homomorphisms in the inverse-image direction. The hom categories are
posetal up to equivalence, so the unit and composition isomorphisms of a
pseudofunctor give equalities of these frame maps. We ask for arbitrary
maps on morphisms, not necessarily ones induced by restriction.
-/
namespace OMA.S_mo_321231

/-- Double-negation saturation, given by density below each condition. -/
def dn {P : Type} [PartialOrder P] (U : Set P) : Set P :=
  {p | ∀ q ≤ p, ∃ r ≤ q, r ∈ U}

/-- Fixed points are automatically downsets. Their joins are saturated unions. -/
def Reg (P : Type) [PartialOrder P] := {U : Set P // dn U = U}

/-- Inverse image on opens, preserving finite meets and arbitrary joins. -/
structure Inv (P Q : Type) [PartialOrder P] [PartialOrder Q] where
  obj : Reg Q → Reg P
  top : ∀ U, U.val = Set.univ → (obj U).val = Set.univ
  meet : ∀ U V W, W.val = U.val ∩ V.val → (obj W).val = (obj U).val ∩ (obj V).val
  join : ∀ (S : Set (Reg Q)) W, W.val = dn (⋃ U ∈ S, U.val) →
    (obj W).val = dn (⋃ U ∈ S, (obj U).val)

theorem main : ∃ F : ∀ {P Q : Type} [PartialOrder P] [PartialOrder Q], (P →o Q) → Inv P Q,
  (∀ (P : Type) [PartialOrder P] (U : Reg P), (F (OrderHom.id (α := P))).obj U = U) ∧
  (∀ {P Q R : Type} [PartialOrder P] [PartialOrder Q] [PartialOrder R]
      (f : P →o Q) (g : Q →o R) (U : Reg R),
    (F (g.comp f)).obj U = (F f).obj ((F g).obj U)) := by sorry

end OMA.S_mo_321231
