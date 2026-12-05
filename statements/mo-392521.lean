import Mathlib

/-! Source: https://mathoverflow.net/questions/392521 -/

namespace OMA.S_mo_392521

open MeasureTheory

/-- The two coset spaces in the covolume comparison are canonically
equivariantly homeomorphic. Transporting the invariant quotient measure
along this identification gives equal covolumes. The identification does
not require discreteness or compactness, so the statement covers uniform
lattices by taking H to be Γ and the larger subgroup to be ΓN. -/
theorem main : ∀ (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (N H : Subgroup G) [N.Normal],
    let Q := H.map (QuotientGroup.mk' N)
    ∃ e : ((G ⧸ N) ⧸ Q) ≃ₜ (G ⧸ (H ⊔ N : Subgroup G)),
      (∀ g : G, e (QuotientGroup.mk (QuotientGroup.mk g : G ⧸ N)) = QuotientGroup.mk g) ∧
      (∀ (g : G) (x : (G ⧸ N) ⧸ Q), e (QuotientGroup.mk' N g • x) = g • e x) ∧
      letI := borel ((G ⧸ N) ⧸ Q)
      letI := borel (G ⧸ (H ⊔ N : Subgroup G))
      ∀ μ : Measure ((G ⧸ N) ⧸ Q), SMulInvariantMeasure (G ⧸ N) _ μ →
        ∃ ν : Measure (G ⧸ (H ⊔ N : Subgroup G)),
          SMulInvariantMeasure G _ ν ∧ MeasurePreserving e μ ν ∧
            ν Set.univ = μ Set.univ := by sorry

end OMA.S_mo_392521
