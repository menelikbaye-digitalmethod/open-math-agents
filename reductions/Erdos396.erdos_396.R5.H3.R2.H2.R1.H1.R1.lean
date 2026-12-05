import OMAReductions.R_Erdos396_erdos_396_R5_H3_R2_H2_R1

namespace OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H1_R1

open Finset

/-- In blocks of cofactors of length p^(log_p X - 1), at most two thirds
of the digits in each position avoid a carry. Two positions save a factor
of two. The leading factor two covers the final incomplete block. -/
def H1 : Prop :=
  ∀ X p : ℕ, p.Prime → p ≤ X →
    ((Icc 1 X).filter fun m => p ∣ m ∧ ¬ p ∣ m.centralBinom).card ≤
      (2 * (X / p)) / 2 ^ ((Nat.log p X - 1) / 2)

/-- The weighted prime sum has a vanishing tail. Grouping primes by
j = floor(log_p X), the reciprocal prime sum in each group is bounded
uniformly by the reciprocal prime sum between y and y squared, for
y = X^(1/(j+1)). The remaining weights decrease geometrically. -/
def H2 : Prop :=
  ∀ A : ℕ, ∃ r ≥ 1, ∃ X₀ : ℕ, ∀ X ≥ X₀,
    A * (∑ p ∈ (Icc 2 X).filter (fun p => p.Prime ∧ p ^ r ≤ X),
      (2 * (X / p)) / 2 ^ ((Nat.log p X - 1) / 2)) ≤ X

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1.H1 := by
  classical
  intro hcount hsum A
  obtain ⟨r, hr, X₀, hX₀⟩ := hsum A
  refine ⟨r, hr, X₀, fun X hX => ?_⟩
  let P := (Icc 2 X).filter (fun p => p.Prime ∧ p ^ r ≤ X)
  let E := fun p : ℕ => (Icc 1 X).filter fun m => p ∣ m ∧ ¬ p ∣ m.centralBinom
  apply le_trans (Nat.mul_le_mul_left A _) (hX₀ X hX)
  apply le_trans (b := (P.biUnion E).card) (card_le_card ?_)
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hp
    obtain ⟨hi, hprime, _⟩ := mem_filter.mp hp
    exact hcount X p hprime (mem_Icc.mp hi).2
  · intro m hm
    obtain ⟨hi, p, hp, hcut, hfail⟩ := mem_filter.mp hm
    obtain ⟨hprime, hd, hn⟩ := Nat.mem_primeFactors.mp hp
    have hpm := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    exact mem_biUnion.mpr ⟨p, mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hprime.two_le, hpm.trans (mem_Icc.mp hi).2⟩, hprime, hcut⟩,
      mem_filter.mpr ⟨hi, hd, hfail⟩⟩

end OMA.R_Erdos396_erdos_396_R5_H3_R2_H2_R1_H1_R1
