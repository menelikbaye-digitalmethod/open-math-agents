import Mathlib

namespace OMA.S_arxiv_2409_17454

/-- The semi-p^i-abelian property of the paper uses exponent m = p^i. -/
def SemiAbelian (G : Type*) [Group G] (m : ℕ) : Prop :=
  ∀ a b : G, (a * b)^m = 1 ↔ a^m * b^m = 1

/-- Commutator in the inverse-first convention. -/
def comm {G : Type*} [Group G] (a b : G) : G :=
  a⁻¹ * (b⁻¹ * a * b)

/-- Source: https://arxiv.org/abs/2409.17454, Lemma 2.2.
The semi-p^i-abelian property passes to subgroups and detects vanishing
of the commutator after taking the p^i-th power. -/
theorem main : ∀ (G : Type*) [Group G] (p i : ℕ), Nat.Prime p → IsPGroup p G →
    SemiAbelian G (p^i) →
    (∀ H : Subgroup G, IsPGroup p H ∧ SemiAbelian H (p^i)) ∧
    ∀ a b : G, comm (a^(p^i)) b = 1 ↔ (comm a b)^(p^i) = 1 := by
  sorry

end OMA.S_arxiv_2409_17454
