import Mathlib

/-! # Induced morphism of completions of local rings
https://mathoverflow.net/questions/337675
-/
namespace OMA.S_mo_337675
open IsLocalRing

theorem main : ∀ {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] (g : A →+* B) [IsLocalHom g]
    (e : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal B) B),
    (∀ a, e (algebraMap A _ a) = algebraMap B _ (g a)) →
    Function.Injective g ∧ Ideal.map g (maximalIdeal A) = maximalIdeal B := by sorry
end OMA.S_mo_337675
