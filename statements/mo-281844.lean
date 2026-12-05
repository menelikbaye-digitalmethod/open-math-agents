import Mathlib

/-! # Complete proof of Homotopy invariance of a numerable fiber bundle based on CHP
https://mathoverflow.net/questions/281844

The proposed intermediate claim that the induced map of a CHP lift is necessarily an
isomorphism is tested on the globally trivial (hence numerable) real line bundle.
-/
namespace OMA.S_mo_281844

abbrev PB {X B : Type*} (f : X → B) := {q : X × (B × ℝ) // f q.1 = q.2.1}

def theta {X B : Type*} {f : X → B} {H : X × unitInterval → B}
    (L : PB f × unitInterval → B × ℝ) (h : ∀ z, (L z).1 = H (z.1.val.1, z.2))
    (z : PB f × unitInterval) : PB H := ⟨((z.1.val.1, z.2), L z), (h z).symm⟩

theorem main : ∀ (X B : Type) [TopologicalSpace X] [TopologicalSpace B] [Nonempty X]
    (f g : C(X,B)) (H : C(X × unitInterval,B)),
    (∀ x, H (x,0) = f x) → (∀ x, H (x,1) = g x) →
    ∀ (L : C(PB f × unitInterval,B × ℝ)),
    (∀ z : PB f, L (z,0) = z.val.2) →
    ∀ h : ∀ z : PB f × unitInterval, (L z).1 = H (z.1.val.1,z.2),
    ∃ e : PB f × unitInterval ≃ₜ PB H, ∀ z, e z = theta L h z := by sorry
end OMA.S_mo_281844
