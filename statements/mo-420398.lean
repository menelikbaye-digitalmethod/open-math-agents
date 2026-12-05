import Mathlib
/-! # Different definitions of p-fusion and Mislin's theorem
https://mathoverflow.net/questions/420398

Compare the centralizer condition on p-subgroups with control of conjugation
on subsets of a fixed Sylow subgroup.
-/
namespace OMA.S_mo_420398

theorem main : ∀ {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
  (H : Subgroup G) (P : Sylow p G) (_hp : P.toSubgroup ≤ H),
 (∀ (K : Subgroup G), IsPGroup p K → K ≤ H → ∀ g : G,
    (∀ x ∈ K, g*x*g⁻¹ ∈ H) → ∃ h ∈ H, h⁻¹*g ∈ Subgroup.centralizer (K : Set G)) ↔
 (∀ S : Set G, S ⊆ (P.toSubgroup : Set G) → ∀ g : G,
    (∀ x ∈ S, g*x*g⁻¹ ∈ P.toSubgroup) → ∃ h ∈ H,
      ∀ x ∈ S, g*x*g⁻¹ = h*x*h⁻¹) := by sorry
end OMA.S_mo_420398
