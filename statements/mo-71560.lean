import Mathlib

/-!
# A noncentral lift of the trivial action on a point

Source: https://mathoverflow.net/questions/71560

Atiyah and Singer, The Index of Elliptic Operators III, Proposition (2.17),
Remark 2, assert that a lift of a trivial base action on an H-structure
comes from a homomorphism into the centre of H. The statement tests this
assertion on the connected compact oriented manifold consisting of one point.
Finite groups carry their discrete compact Lie group structures. Over the
point a principal bundle is an H-torsor, and its associated zero vector bundle
must be identified equivariantly with the tangent bundle of the point.
-/

namespace OMA.S_mo_71560

abbrev PointTangent := Fin 0 → ℝ

/-- The associated bundle for the zero real representation of H. -/
def associatedTangent {H P : Type} [Group H] (right : Hᵐᵒᵖ →* Equiv.Perm P) :=
  Quot (fun a b : P × PointTangent ↦
    ∃ h : H, right (MulOpposite.op h) a.1 = b.1 ∧ a.2 = b.2)

structure EquivariantPointStructure (G H P : Type) [Group G] [Group H] where
  left : G →* Equiv.Perm P
  right : Hᵐᵒᵖ →* Equiv.Perm P
  torsor : Nonempty P ∧ ∀ p q : P, ∃! h : H, right (MulOpposite.op h) p = q
  commutes : ∀ g h p, left g (right (MulOpposite.op h) p) =
    right (MulOpposite.op h) (left g p)
  tangentIso : associatedTangent right ≃ PointTangent
  tangentEquivariant : ∀ g p v,
    tangentIso (Quot.mk _ (left g p, v)) = tangentIso (Quot.mk _ (p, v))

theorem main : ∀ (G H P : Type) [Group G] [Group H] [Finite G] [Finite H] [Finite P]
    (s : EquivariantPointStructure G H P),
    ∃ ρ : G →* Subgroup.center H, ∀ g p,
      s.left g p = s.right (MulOpposite.op (ρ g : H)) p := by
  sorry

end OMA.S_mo_71560
