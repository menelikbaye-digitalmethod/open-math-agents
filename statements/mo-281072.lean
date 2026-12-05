import Mathlib

/-! # On isomorphisms of closed subsets in Grothendieck rings of varieties
Source: https://mathoverflow.net/questions/281072

We test the proposed assertion on finite closed point sets lying in the standard chart
`X₀ ≠ 0` of projective `n`-space. This chart is `Spec k[X₁,…,Xₙ]`; its closed points
are also closed in projective space (their residue fields are finite over `k`). The
reduced coordinate ring of such a set is the quotient by its vanishing ideal, the
intersection of the point ideals. An abstract `k`-isomorphism of the sets with their
reduced variety structures is equivalently an isomorphism of these `k`-algebras. -/
namespace OMA.S_mo_281072

abbrev Chart (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin n) k

noncomputable def vanishing {k : Type} [Field k] {n : ℕ} (C : Finset (PrimeSpectrum (Chart k n))) : Ideal (Chart k n) :=
  ⨅ p ∈ C, p.asIdeal

theorem main : ∀ (k : Type) [Field k] (n : ℕ), 2 ≤ n →
    ∀ C D : Finset (PrimeSpectrum (Chart k n)),
    (∀ p ∈ C, IsClosed ({p} : Set _)) → (∀ p ∈ D, IsClosed ({p} : Set _)) →
    C.card = D.card → Nonempty ((Chart k n ⧸ vanishing C) ≃ₐ[k] (Chart k n ⧸ vanishing D)) := by
  sorry

end OMA.S_mo_281072
