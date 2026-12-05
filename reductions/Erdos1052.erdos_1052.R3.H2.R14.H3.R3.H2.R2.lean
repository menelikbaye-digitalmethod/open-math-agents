import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3

/-! Split the component count at the square root of the largest prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R2

-- Count only components strictly below the square root of the largest prime.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n P r d k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 2 ≤ d →
    orderOf (r : ZMod P) = 2 * d → n.factorization r = d * (2 * k + 1) →
    (n.primeFactors.filter (fun q => q ^ 2 < P)).card ≤ A

-- Control the radical on the scale of the largest prime.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n P r d k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 2 ≤ d →
    orderOf (r : ZMod P) = 2 * d → n.factorization r = d * (2 * k + 1) →
    (∏ q ∈ n.primeFactors, q) ≤ P ^ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3.H2 := by
  rintro ⟨A, ha⟩ ⟨C, hc⟩
  refine ⟨A + C * 2, ?_⟩
  intro n P r d k hn hP hm hr hodd hd ho he
  specialize ha n P r d k hn hP hm hr hodd hd ho he
  specialize hc n P r d k hn hP hm hr hodd hd ho he
  let S := n.primeFactors.filter (fun q => ¬ q ^ 2 < P)
  have hprod : (∏ q ∈ S, q) ≤ ∏ q ∈ n.primeFactors, q := by
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
    intro q hq _
    exact (Nat.prime_of_mem_primeFactors hq).one_le
  have hp : P ^ S.card ≤ P ^ (C * 2) := calc
    P ^ S.card ≤ ∏ q ∈ S, q ^ 2 :=
      Finset.pow_card_le_prod S _ P fun q hq => le_of_not_gt (Finset.mem_filter.mp hq).2
    _ = (∏ q ∈ S, q) ^ 2 := Finset.prod_pow S 2 id
    _ ≤ (P ^ C) ^ 2 := Nat.pow_le_pow_left (hprod.trans hc) _
    _ = _ := (pow_mul _ _ _).symm
  have hcard := (Nat.pow_le_pow_iff_right (Nat.prime_of_mem_primeFactors hP).one_lt).mp hp
  have hsum := Finset.card_filter_add_card_filter_not (s := n.primeFactors) (p := fun q => q ^ 2 < P)
  dsimp [S] at hcard
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3_H2_R2
