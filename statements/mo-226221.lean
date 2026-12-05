import Mathlib

/-! # Commutative noetherian domains with large fixed rings
Source: https://mathoverflow.net/questions/226221

A partial characterization: principal ideal domains whose unit groups are torsion
have large fixed rings for every ring automorphism, in particular for every
infinite-order automorphism. Principal ideal domains are noetherian.
-/

namespace OMA.S_mo_226221

/-- Every nonzero invariant ideal meets the fixed ring nontrivially. -/
def Large {R : Type*} [CommRing R] (σ : R ≃+* R) : Prop :=
  ∀ I : Ideal R, I ≠ ⊥ → I.map σ.toRingHom = I →
    ∃ x ∈ I, x ≠ 0 ∧ σ x = x

/-- Torsion of the unit group is a sufficient condition in the class of
principal ideal domains. No restriction on the order of the automorphism is needed. -/
theorem main : ∀ (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R],
    (∀ u : Rˣ, ∃ n : ℕ, 0 < n ∧ u ^ n = 1) →
    ∀ σ : R ≃+* R, Large σ := by sorry

end OMA.S_mo_226221
