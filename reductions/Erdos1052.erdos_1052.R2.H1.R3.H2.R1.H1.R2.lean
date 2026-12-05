import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1
import Mathlib

/-! An odd retained component contributes a factor of two to its shifted
numerator. Cancelling the odd simple primes with an internal supplier leaves
two external sources, the binary shift and the omitted repeated shifts.
One source must account for at least the square root of the required product.
The two open estimates ask whether each source can sustain that rate as
both the retained support and the smallest omitted component grow. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2

open Finset

def H1 : Prop :=
  ∀ n c : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      2 ^ (P ∪ U).card ≤
      2 * c * (P.prod id).gcd (1+2^n.factorization 2) *
        (P.prod id).gcd (∏ q ∈ R \ U, (1+q^n.factorization q))

def H2 : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      2 * c * ((P.prod id).gcd (1 + 2 ^ n.factorization 2)) ^ 2 < 2 ^ (P ∪ U).card

def H3 : Prop :=
  ∀ c : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U ⊆ R, (∏ q ∈ U, q ^ n.factorization q) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → K < (P ∪ U).card →
      (∀ q ∈ R \ U, K < q ^ n.factorization q) →
      2 * c * ((P.prod id).gcd (∏ q ∈ R \ U, (1 + q ^ n.factorization q))) ^ 2 < 2 ^ (P ∪ U).card

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1.H1 := by
  classical
  intro cut binary omitted c
  obtain ⟨A,ha⟩ := binary c
  obtain ⟨B,hb⟩ := omitted c
  let K := max A B
  refine ⟨K+1,?_⟩
  intro n hn hs
  dsimp only
  intro U hu hc pre ne
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let S := P ∪ U
  let b := (P.prod id).gcd (1+2^n.factorization 2)
  let d := (P.prod id).gcd (∏ q ∈ R \ U, (1+q^n.factorization q))
  have cap : (n.primeFactors \ (R \ U)).card ≤ S.card + 1 := by
    have sub : n.primeFactors \ (R \ U) ⊆ insert 2 S := by
      intro p h
      obtain ⟨hp,hd⟩ := mem_sdiff.mp h
      by_cases h2 : p = 2
      · exact mem_insert.mpr (Or.inl h2)
      apply mem_insert_of_mem
      by_cases he : n.factorization p = 1
      · exact mem_union_left _ (mem_filter.mpr ⟨hp,h2,he⟩)
      · exact mem_union_right _ (by
          by_contra hU
          exact hd (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,h2,he⟩,hU⟩))
    exact (card_le_card sub).trans (card_insert_le ..)
  by_cases sm : S.card ≤ K
  · exact Or.inl (cap.trans (by omega))
  right
  by_contra! large
  have far (q : ℕ) (hq : q ∈ R \ U) : K < q^n.factorization q := by
    have := large q hq
    omega
  have aK : A ≤ K := le_max_left .. 
  have bK : B ≤ K := le_max_right ..
  have lo : 2^S.card ≤ 2*c*b*d := cut n c hn U hu hc
  have bsmall : 2*c*b^2 < 2^S.card :=
    ha n hn hs U hu hc pre ne (by change A < S.card; omega) (fun q h => aK.trans_lt (far q h))
  have dsmall : 2*c*d^2 < 2^S.card :=
    hb n hn hs U hu hc pre ne (by change B < S.card; omega) (fun q h => bK.trans_lt (far q h))
  rcases le_total b d with h | h
  · have bd := Nat.mul_le_mul_right d h
    have t := Nat.mul_le_mul_left (2*c) bd
    rw [Nat.mul_assoc] at lo
    simp only [sq] at dsmall
    omega
  · have bd := Nat.mul_le_mul_left b h
    have t := Nat.mul_le_mul_left (2*c) bd
    rw [Nat.mul_assoc] at lo
    simp only [sq] at bsmall
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2
