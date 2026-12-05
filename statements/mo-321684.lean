import Mathlib
/-! # Splittings in the difference bundle construction of Atiyah-Hirzebruch
https://mathoverflow.net/questions/321684

Two-chart transition-function formulation on the plane with doubled origin:
the charts are copies of ℂ, identified by the identity away from zero.
A middle bundle is glued by `T` (the reverse transition is its inverse).
In both charts the sequence is z ↦ (z,0), then projection to the second
coordinate. The two transition identities descend these maps to the base.
A right inverse is described by its two local families of linear maps.
-/
namespace OMA.S_mo_321684
abbrev U := {x : ℂ // x ≠ 0}
abbrev V := ℂ × ℂ
theorem main : ∀ T : U → (V ≃ₗ[ℂ] V),
    Continuous (fun p : U × V => T p.1 p.2) →
    Continuous (fun p : U × V => (T p.1).symm p.2) →
    (∀ x z, T x (z,0) = (z,0)) → (∀ x v, (T x v).2 = v.2) →
    ∃ a b : ℂ → (ℂ →ₗ[ℂ] V),
      Continuous (fun p : ℂ × ℂ => a p.1 p.2) ∧
      Continuous (fun p : ℂ × ℂ => b p.1 p.2) ∧
      (∀ x z, (a x z).2 = z ∧ (b x z).2 = z) ∧
      ∀ (x : U) z, T x (a x.val z) = b x.val z := by sorry
end OMA.S_mo_321684
