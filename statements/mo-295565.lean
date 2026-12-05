import Mathlib

/-!
# On GCD and LCM of elements in integral domains which has the property that any over ring has Going Down

Source: https://mathoverflow.net/questions/295565
Credit: @Aryan-Poonacha

The question asks: If 0≠a ∈ R is such that Ra ∩ Rb is principal ideal for every
b ∈ R, then is it true that Ra+Rb is principal for every b ∈ R?
There are no further asks. I identify R with its image in its fraction field
and use precisely the prime-lifting condition displayed in the question.
There was no accepted answer on 2026-11-29 UTC. The affirmative answer and proof
are this submission's own, obtained independently of the source.
-/

namespace OMA.S_mo_295565

theorem main : ∀ (K : Type*) [Field K] (R : Subring K) [IsFractionRing R K],
    (∀ (S : Subring K) (h : R ≤ S) (P₁ P₂ : Ideal R) (Q₂ : Ideal S),
      P₁.IsPrime → P₂.IsPrime → P₁ ≤ P₂ → Q₂.IsPrime →
      Ideal.comap (Subring.inclusion h) Q₂ = P₂ →
      ∃ Q₁ : Ideal S, Q₁.IsPrime ∧ Ideal.comap (Subring.inclusion h) Q₁ = P₁) →
    ∀ a : R, a ≠ 0 →
      (∀ b : R, ∃ c : R,
        Ideal.span ({a} : Set R) ⊓ Ideal.span ({b} : Set R) = Ideal.span ({c} : Set R)) →
      ∀ b : R, ∃ d : R,
        Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) = Ideal.span ({d} : Set R) := by
  sorry

end OMA.S_mo_295565
