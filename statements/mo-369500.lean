import Mathlib

open scoped BigOperators

namespace OMA.S_mo_369500

/-- Elementary abelian subgroups of rank two. -/
abbrev Elementary (p : ℕ) (G : Type) [Group G] :=
  {A : Subgroup G // Nonempty (A ≃* Multiplicative (ZMod p × ZMod p))}

/-- Count incidences of elementary abelian subgroups with Sylow subgroups.
This applies to GL over a prime field, using its upper unitriangular Sylow
subgroup for P. The incidence multiplicity can vary with the subgroup. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [Finite G] (P : Sylow p G),
      letI : Fintype (Elementary p G) := Fintype.ofFinite _
      Nat.card (Sylow p G) * Nat.card (Elementary p P) =
        ∑ A : Elementary p G, Nat.card {Q : Sylow p G // A.1 ≤ (Q : Subgroup G)} := by
  sorry

end OMA.S_mo_369500
