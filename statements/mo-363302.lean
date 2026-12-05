import Mathlib

namespace OMA.S_mo_363302

theorem main :
    ∀ {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (K : Subgroup G) (hK : IsCompact (K : Set G))
    (P : Set G) (hP : IsClosed P)
    (e : V ≃ₜ P)
    (h0 : ((e 0 : P) : G) = 1)
    (hpow : ∀ (n : ℕ) (v : V),
      ((e (n • v) : P) : G) = (((e v : P) : G) ^ n))
    (hdecomp : ∀ g : G, ∃ p : K × V,
      g = (p.1 : G) * ((e p.2 : P) : G)),
    ∀ K1 : Subgroup G, IsCompact (K1 : Set G) → K ≤ K1 → K1 ≤ K := by sorry

end OMA.S_mo_363302
