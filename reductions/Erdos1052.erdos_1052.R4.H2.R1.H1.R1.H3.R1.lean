import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1

open Finset

-- The odd part of q squared plus one divides the unitary divisor sum.
-- Its prime divisors admit a square root of minus one.
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → q ∈ n.primeFactors →
    11 ≤ q → n.factorization q % 4 = 2 →
    let p := ((q ^ 2 + 1) / 2).minFac
    p ∈ n.primeFactors ∧ p % 4 = 1

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter fun p => p % 4 = 1 ∧
      ∃ q ∈ n.primeFactors, 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
        (q % 5 = 1 ∨ q % 5 = 4) ∧ ((q ^ 2 + 1) / 2).minFac = p).card ≤ A

def H3 : Prop :=
  ∃ B : ℕ, ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors →
    p % 4 = 1 →
    (n.primeFactors.filter fun q => 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
      (q % 5 = 1 ∨ q % 5 = 4) ∧ ((q ^ 2 + 1) / 2).minFac = p).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1.H3 := by
  rintro h ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨A * B, fun n hn => ?_⟩
  let f := fun q : ℕ => ((q ^ 2 + 1) / 2).minFac
  let S := n.primeFactors.filter fun q => 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
    (q % 5 = 1 ∨ q % 5 = 4)
  let T := n.primeFactors.filter fun p => p % 4 = 1 ∧
    ∃ q ∈ n.primeFactors, 11 ≤ q ∧ n.factorization q % 4 = 2 ∧
      (q % 5 = 1 ∨ q % 5 = 4) ∧ f q = p
  have cover : ∀ q ∈ S, f q ∈ T := by
    intro q hq
    obtain ⟨hm, hl, he, hr⟩ := mem_filter.mp hq
    obtain ⟨hp, hmod⟩ := h n q hn hm hl he
    exact mem_filter.mpr ⟨hp, hmod, q, hm, hl, he, hr, rfl⟩
  calc
    _ ≤ S.card := by
      apply card_le_card
      intro q hq
      obtain ⟨hm, _, hl, he, hr, _⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hm, hl, he, hr⟩
    _ = ∑ p ∈ T, (S.filter fun q => f q = p).card := by
      rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr cover]
    _ ≤ ∑ _p ∈ T, B := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hm, hr, _⟩ := mem_filter.mp hp
      apply le_trans _ (hb n p hn hm hr)
      apply card_le_card
      intro q hq
      obtain ⟨hs, heq⟩ := mem_filter.mp hq
      obtain ⟨hq, hl, he, hres⟩ := mem_filter.mp hs
      exact mem_filter.mpr ⟨hq, hl, he, hres, heq⟩
    _ = T.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (ha n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R1_H3_R1
