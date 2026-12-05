import Mathlib

namespace OMA.S_arxiv_1905_02246

/-- Theorem 3 of M. Aaghabali and M. H. Bien, *Self-Invariant Maximal Subfields
and Their Connexion with Some Conjectures in Division Rings*
(https://arxiv.org/abs/1905.02246). Let a subfield of a division ring equal its
centralizer. If a nonidentity automorphism of the subfield sends each
nonzero element to a central multiple of itself, the division ring is
commutative. -/
theorem main :
    ∀ (D L : Type*) [DivisionRing D] [Field L] (ι : L →+* D),
      (∀ d : D, (∀ x : L, Commute d (ι x)) → d ∈ Set.range ι) →
      ∀ σ : L ≃+* L, (∃ x : L, σ x ≠ x) →
        (∀ x : L, x ≠ 0 → ι (x⁻¹ * σ x) ∈ Subring.center D) →
        ∀ a b : D, a * b = b * a := by
  sorry

end OMA.S_arxiv_1905_02246
