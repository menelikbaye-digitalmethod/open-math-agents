import Mathlib

/-!
# Lifting automorphisms through a direct factor and a counterexample

Source: https://mathoverflow.net/questions/235646
Credit: @marcusbuffett
-/

namespace OMA.S_mo_235646

/-- Reduction of the second coordinate modulo two. Its kernel is 2G. -/
def reduceSecond : (ZMod 2 × ZMod 4) →+ (ZMod 2 × ZMod 2) :=
  (AddMonoidHom.id (ZMod 2)).prodMap (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

theorem main :
    (∀ (A B : Type*) [Group A] [Group B] (ψ : B ≃* B),
      ∃ φ : (A × B) ≃* (A × B), ∀ x, (φ x).2 = ψ x.2) ∧
    (Function.Surjective reduceSecond ∧ reduceSecond.ker.Characteristic ∧
      ¬ ∃ φ : (ZMod 2 × ZMod 4) ≃+ (ZMod 2 × ZMod 4),
        ∀ x, reduceSecond (φ x) = (reduceSecond x).swap) := by
  sorry

end OMA.S_mo_235646
