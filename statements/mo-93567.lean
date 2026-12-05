import Mathlib

/-!
# Exactness for sequential unions of monomorphisms?

Source: https://mathoverflow.net/questions/93567
Credit: @marcusbuffett
-/

namespace OMA.S_mo_93567

open scoped BigOperators

open CategoryTheory CategoryTheory.Limits

/-- Shulman's exactness condition for a sequential union of monomorphisms
is the van Kampen property. It suffices to test the pullback condition on
successive maps of the sequence. -/
theorem main :
    ∀ {C : Type*} [Category C] [HasPullbacks C] (A : ℕ ⥤ C) (a : Cocone A),
      IsColimit a → (∀ n : ℕ, Mono (A.map (homOfLE (Nat.le_succ n)))) →
      (IsVanKampenColimit a ↔
        ∀ (B : ℕ ⥤ C) (b : Cocone B) (α : B ⟶ A) (f : b.pt ⟶ a.pt),
          α ≫ a.ι = b.ι ≫ (Functor.const ℕ).map f →
          (∀ n : ℕ, IsPullback (B.map (homOfLE (Nat.le_succ n))) (α.app n)
            (α.app (n + 1)) (A.map (homOfLE (Nat.le_succ n)))) →
          (Nonempty (IsColimit b) ↔
            ∀ n : ℕ, IsPullback (b.ι.app n) (α.app n) f (a.ι.app n))) := by sorry

end OMA.S_mo_93567
