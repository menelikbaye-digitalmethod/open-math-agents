import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1

/-- Uniformly bound the number of multiplicative orders represented in the seed. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    ((2 ^ padicValNat 2 n + 1).primeFactors.image
      (fun p => orderOf (2 : ZMod p))).card ≤ A

/-- Uniformly bound the number of seed primes belonging to one order. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ d : ℕ, ((2 ^ padicValNat 2 n + 1).primeFactors.filter
      (fun p => orderOf (2 : ZMod p) = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨A * B, ?_⟩
  intro n P hn hp hm hd
  let S := (2 ^ padicValNat 2 n + 1).primeFactors
  let f := fun p : ℕ => orderOf (2 : ZMod p)
  have hc : S.card = ∑ d ∈ S.image f, (S.filter fun p => f p = d).card := by
    exact Finset.card_eq_sum_card_image f S
  calc
    S.card = _ := hc
    _ ≤ ∑ _d ∈ S.image f, B := Finset.sum_le_sum fun d _ => hB n P hn hp hm hd d
    _ = (S.image f).card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right B (hA n P hn hp hm hd)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R2_H1_R1
