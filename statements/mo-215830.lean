import Mathlib
/-! # Ramification under compositum of number fields
https://mathoverflow.net/questions/215830

Restriction embeds the Galois group of the compositum over K in that of F/E,
and carries inertia at each finite prime into inertia at the contracted prime.
Thus trivial inertia (unramifiedness) is preserved.
-/
namespace OMA.S_mo_215830
open NumberField
/-- Congruence to the identity modulo a finite prime on all algebraic integers. -/
def Inert {A B : Type*} [Field A] [Field B] [Algebra A B] (P : Ideal (𝓞 B)) (s : B ≃ₐ[A] B) : Prop := ∀ x : 𝓞 B, ∃ y : 𝓞 B, y ∈ P ∧ (y : B) = s (x : B) - x

theorem main : ∀ {E K F L : Type*} [Field E] [Field K] [Field F] [Field L] [NumberField E] [NumberField K] [NumberField F] [NumberField L] [Algebra E K] [Algebra E F] [Algebra K L] [Algebra F L] [Algebra E L] [IsScalarTower E K L] [IsScalarTower E F L] [IsGalois E F],
  IntermediateField.adjoin K (Set.range (algebraMap F L)) = ⊤ →
  ∃ r : (L ≃ₐ[K] L) →* (F ≃ₐ[E] F), Function.Injective r ∧
    (∀ s x, algebraMap F L (r s x) = s (algebraMap F L x)) ∧
    ∀ (P : Ideal (𝓞 L)), P.IsMaximal → ∀ s, Inert P s → Inert (P.comap (algebraMap (𝓞 F) (𝓞 L))) (r s) := by sorry
end OMA.S_mo_215830
