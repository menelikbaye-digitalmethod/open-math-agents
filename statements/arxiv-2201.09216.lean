import Mathlib

/-!
# Prescribing a cocycle on independent relative homology classes

Kei Irie, *Strong closing property of contact forms and action selecting functors*, Lemma A.2.
https://arxiv.org/abs/2201.09216

Write the complex as its total vector space with a square-zero differential.
The vectors z represent homology classes, and their images modulo the sum of
the boundaries and the subcomplex encode independence modulo the image of
the subcomplex homology. A cocycle vanishing on the subcomplex can take
arbitrary prescribed values on these classes.
-/

namespace OMA.S_arxiv_2201_09216

theorem main :
    ∀ {K C : Type*} [Field K] [AddCommGroup C] [Module K C]
    (d : C →ₗ[K] C) (hd : d.comp d = 0) (C' : Submodule K C)
    (hC' : C' ≤ C'.comap d) (n : ℕ) (z : Fin n → LinearMap.ker d)
    (hz : LinearIndependent K
      (fun i => (LinearMap.range d ⊔ C').mkQ (z i : C))) (y : Fin n → K),
    ∃ ζ : C →ₗ[K] K,
      ζ.comp d = 0 ∧ (∀ x ∈ C', ζ x = 0) ∧ ∀ i, ζ (z i : C) = y i := by
  sorry

end OMA.S_arxiv_2201_09216
