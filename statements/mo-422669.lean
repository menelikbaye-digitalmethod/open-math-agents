import Mathlib

/-!
# Is a fixed subgroup of a compact Lie group cotorally included in finitely many conjugacy classes?
[Source](https://mathoverflow.net/questions/422669)
-/

namespace OMA.S_mo_422669

open scoped ContDiff Manifold

/-- A closed subgroup `H` is cotorally included in a closed subgroup `K` (`H ≤_ct K`) if
`H ≤ K`, `H` is normal in `K`, and the quotient `K / H` is a torus (isomorphic as a
topological group to `(S¹)^d` for some `d : ℕ`). -/
def IsCotoral {G : Type*} [Group G] [TopologicalSpace G] (H K : Subgroup G) : Prop :=
  IsClosed (K : Set G) ∧
  H ≤ K ∧
  ∃ hN : (H.subgroupOf K).Normal,
    haveI := hN
    ∃ d : ℕ, Nonempty ((K ⧸ H.subgroupOf K) ≃ₜ* (Fin d → Circle))

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [CompactSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
      (H : Subgroup G),
      IsClosed (H : Set G) →
      ∃ S : Finset (Subgroup G),
        ∀ K : Subgroup G, IsCotoral H K →
          ∃ K' ∈ S, ∃ g : G, K'.map (MulAut.conj g).toMonoidHom = K := by
  sorry

end OMA.S_mo_422669
