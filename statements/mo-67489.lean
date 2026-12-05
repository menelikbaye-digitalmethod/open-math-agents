import Mathlib

/-!
# Shrinking Group Actions

Source: https://mathoverflow.net/questions/67489
Credit: @marcusbuffett

If the invariant subset meets every orbit and identifies no extra orbits,
the induced map of orbit spaces is a continuous bijection. It is a
homeomorphism if the subset is open, or if it is compact and the target
orbit space is Hausdorff.
-/

namespace OMA.S_mo_67489

open Set

/-- The map induced by inclusion of an invariant subset for a subgroup. -/
def shrinkMap {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (Y : SubMulAction H X) :
    Quotient (MulAction.orbitRel H Y) → Quotient (MulAction.orbitRel G X) :=
  Quotient.map' Subtype.val <| by
    intro y z h
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h ⊢
    obtain ⟨g, hg⟩ := h
    exact ⟨g.val, congrArg Subtype.val hg⟩

theorem main :
    ∀ (G X : Type*) [Group G] [TopologicalSpace X] [MulAction G X] [ContinuousConstSMul G X]
      (H : Subgroup G) (Y : SubMulAction H X),
      (∀ x : X, ∃ y : Y, x ∈ MulAction.orbit G (y : X)) →
      (∀ y z : Y, (y : X) ∈ MulAction.orbit G (z : X) → y ∈ MulAction.orbit H z) →
      Continuous (shrinkMap H Y) ∧ Function.Bijective (shrinkMap H Y) ∧
      ((IsOpen (Y : Set X) ∨ (IsCompact (Y : Set X) ∧
        T2Space (Quotient (MulAction.orbitRel G X)))) →
        ∃ e : Quotient (MulAction.orbitRel H Y) ≃ₜ Quotient (MulAction.orbitRel G X),
          ⇑e = shrinkMap H Y) := by
  sorry

end OMA.S_mo_67489
