import Mathlib
/-! # A question on a proof that fine sheaves are soft
https://mathoverflow.net/questions/24389

In the étalé-space model a restricted section is a continuous lift of the inclusion.
-/
namespace OMA.S_mo_24389
open Set
universe u v
theorem main : ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (E : Type v) [TopologicalSpace E] (p : E → X), IsLocalHomeomorph p →
    ∀ (S : Set X), IsClosed S → ∀ s : S → E, Continuous s → (∀ x, p (s x) = x.val) →
    ∃ (U : Set X) (_ : IsOpen U) (h : S ⊆ U) (t : U → E), Continuous t ∧
      (∀ x, p (t x) = x.val) ∧ ∀ x : S, t ⟨x.val, h x.property⟩ = s x := by sorry
end OMA.S_mo_24389
