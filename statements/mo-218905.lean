import Mathlib

namespace OMA.S_mo_218905

/-- Surjectivity of the relative tangent map in the smooth Weierstrass atlas. -/
def tangentSurjective {k : Type*} [Field k] (E : WeierstrassCurve k) : Prop :=
  ∀ v : k, ∃ (D : WeierstrassCurve (DualNumber k)) (hD : D.IsElliptic),
    D.map (TrivSqZeroExt.fstHom k k k).toRingHom = E ∧
      (@WeierstrassCurve.j _ _ D hD).snd = v

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k]
    (E : WeierstrassCurve k) [E.IsElliptic],
    E.j = 0 ∨ E.j = 1728 → ¬ tangentSurjective E := by
  sorry

end OMA.S_mo_218905
