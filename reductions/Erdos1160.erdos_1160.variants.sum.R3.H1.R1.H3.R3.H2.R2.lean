import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3
import Mathlib.GroupTheory.Solvable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Split the nonsolvable count by the index of the solvable radical.
A group is in the first class if it has a solvable normal subgroup of
index at most the square root of the logarithmic cutoff.
-/

open CategoryTheory Erdos1160 Finset

namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R2

/-- Prescribed-Sylow bound for nonsolvable groups with a small radical quotient. -/
def H1 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2 ^ m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧ R.index * R.index ≤ m + 1}).ncard ≤
    2 ^ (E * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

/-- Prescribed-Sylow bound for nonsolvable groups with a larger radical quotient. -/
def H2 : Prop := ∃ E : ℕ, ∀ n m : ℕ, 0 < n → n < 2 ^ m →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧
      ¬ ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧ R.index * R.index ≤ m + 1}).ncard ≤
    2 ^ (E * (m + 1) ^ 2) * ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3.H2 := by
  classical
  rintro ⟨A, small⟩ ⟨B, large⟩
  refine ⟨max A B + 1, fun n m hn hnm => ?_⟩
  let S (G : FiniteGrp.{0}) : Prop :=
    ∃ R : Subgroup G, R.Normal ∧ Group.IsSolvable R ∧ R.index * R.index ≤ m + 1
  let X := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧ S G}
  let Y := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G ∧ ¬ S G}
  have cover : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ ¬ Group.IsSolvable G} = X ∪ Y := by
    ext c
    constructor
    · rintro ⟨G, ⟨hcard, hns⟩, rfl⟩
      by_cases hs : S G
      · exact Or.inl ⟨G, ⟨hcard, hns, hs⟩, rfl⟩
      · exact Or.inr ⟨G, ⟨hcard, hns, hs⟩, rfl⟩
    · rintro (⟨G, ⟨hcard, hns, _⟩, rfl⟩ | ⟨G, ⟨hcard, hns, _⟩, rfl⟩) <;>
        exact ⟨G, ⟨hcard, hns⟩, rfl⟩
  let F := ∏ p ∈ n.primeFactors, g (p ^ n.factorization p)
  have widen (E : ℕ) (hE : E ≤ max A B) :
      2 ^ (E * (m+1)^2) * F ≤ 2 ^ (max A B * (m+1)^2) * F :=
    Nat.mul_le_mul_right F (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hE))
  have absorb : 2 * 2 ^ (max A B * (m+1)^2) ≤ 2 ^ ((max A B+1) * (m+1)^2) := by
    rw [Nat.mul_comm 2, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.zero_le (m^2), Nat.zero_le m]
  rw [cover]
  calc
    _ ≤ X.ncard + Y.ncard := Set.ncard_union_le _ _
    _ ≤ (2 ^ (max A B * (m+1)^2) * F) + (2 ^ (max A B * (m+1)^2) * F) :=
      Nat.add_le_add ((small n m hn hnm).trans (widen A (le_max_left ..)))
        ((large n m hn hnm).trans (widen B (le_max_right ..)))
    _ = (2 * 2 ^ (max A B * (m+1)^2)) * F := by ring
    _ ≤ _ := Nat.mul_le_mul_right F absorb

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H3_R3_H2_R2
