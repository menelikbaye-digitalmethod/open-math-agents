import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1
import Mathlib

/- This removes the odd-order theorem from the hypotheses: instead of showing that every
group of odd order is solvable, it also counts the non-solvable groups of odd order and
adds the two counts. Credit: adapts reduction R2 of this step by @michelzerasafadaum-gif
and the union arithmetic of R3.H1.R1.H3.R3 by @Dolcruz. -/
open Erdos1160 CategoryTheory
namespace OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R3

/-- Count only isomorphism classes represented by solvable groups of odd order
(the same statement as H2 of reduction R2 of this step). -/
def H1 : Prop := ∃ E : ℕ, ∀ q r : ℕ, Odd q → q < 2^r →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = q ∧ Group.IsSolvable G}).ncard ≤
    2^(E*(r+1)^2) * ∏ p ∈ q.primeFactors, g (p^q.factorization p)

/-- Count isomorphism classes represented by non-solvable groups of odd order. This is
weaker than the odd-order theorem, and a special case of the non-solvable prescribed-Sylow
count R3.H1.R1.H3.R3.H2. -/
def H2 : Prop := ∃ E : ℕ, ∀ q r : ℕ, Odd q → q < 2^r →
  (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = q ∧ ¬ Group.IsSolvable G}).ncard ≤
    2^(E*(r+1)^2) * ∏ p ∈ q.primeFactors, g (p^q.factorization p)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1.H3 := by
  intro hs hu
  obtain ⟨A,sol⟩ := hs
  obtain ⟨B,nonsol⟩ := hu
  refine ⟨max A B + 1, fun q r odd lt => ?_⟩
  let S := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = q ∧ Group.IsSolvable G}
  let U := Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = q ∧ ¬ Group.IsSolvable G}
  have cover : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = q} = S ∪ U := by
    ext c
    constructor
    · rintro ⟨G,hG,rfl⟩
      by_cases h : Group.IsSolvable G
      · exact Or.inl ⟨G,⟨hG,h⟩,rfl⟩
      · exact Or.inr ⟨G,⟨hG,h⟩,rfl⟩
    · rintro (⟨G,⟨hG,_⟩,rfl⟩ | ⟨G,⟨hG,_⟩,rfl⟩) <;> exact ⟨G,hG,rfl⟩
  let F := ∏ p ∈ q.primeFactors, g (p^q.factorization p)
  have widen (x : ℕ) (hx : x ≤ max A B) :
      2^(x*(r+1)^2) * F ≤ 2^(max A B*(r+1)^2) * F :=
    Nat.mul_le_mul_right F (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hx))
  have absorb : 2 * 2^(max A B*(r+1)^2) ≤ 2^((max A B+1)*(r+1)^2) := by
    rw [Nat.mul_comm 2, ← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith only [Nat.zero_le (r^2), Nat.zero_le r]
  change (Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = q}).ncard ≤ _
  rw [cover]
  calc
    _ ≤ S.ncard + U.ncard := Set.ncard_union_le _ _
    _ ≤ _ := Nat.add_le_add ((sol q r odd lt).trans (widen A (le_max_left ..)))
      ((nonsol q r odd lt).trans (widen B (le_max_right ..)))
    _ = (2 * 2^(max A B*(r+1)^2))*F := by ring
    _ ≤ _ := Nat.mul_le_mul_right F absorb

end OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R1_H2_R1_H3_R3
