import Mathlib

/-!
The question asks when the normalizer of a Sylow subgroup is a maximal subgroup of a finite simple
group. This file states the link between Sylow subgroups and their normalizers that the question
starts from: the number of Sylow p-subgroups equals the index of the normalizer of any one of them.

Source: https://mathoverflow.net/questions/345722
-/

namespace OMA.S_mo_345722

/-- The number of Sylow p-subgroups is the index of the normalizer of a Sylow p-subgroup. -/
theorem main : ∀ (G : Type) [Group G] (p : ℕ) [Fact p.Prime] [Finite (Sylow p G)] (P : Sylow p G),
    Nat.card (Sylow p G) = (Subgroup.normalizer (P : Set G)).index := by
  sorry

end OMA.S_mo_345722
