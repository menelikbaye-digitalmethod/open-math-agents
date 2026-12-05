import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2

-- Dividing the unitary product identity by the forced factor of two
-- places every half-successor among the divisors of n.
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ p ∈ n.primeFactors,
    p ≠ 2 → n.factorization p = 1 → (p + 1) / 2 ∣ n

-- Count composite divisors which generate a simple prime via d ↦ 2*d-1.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.divisors.filter (fun d => ¬ d.Prime ∧ d % 3 = 1 ∧
      n.factorization (2 * d - 1) = 1)).card ≤ C

-- Prime divisors generating such a start must themselves be repeated.
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => 2 ≤ n.factorization q ∧ q % 3 = 1 ∧
      n.factorization (2 * q - 1) = 1)).card ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1.H1 := by
  rintro hdiv ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨C + D, fun n hn => ?_⟩
  let A := n.divisors.filter (fun d => ¬ d.Prime ∧ d % 3 = 1 ∧
    n.factorization (2 * d - 1) = 1)
  let B := n.primeFactors.filter (fun q => 2 ≤ n.factorization q ∧ q % 3 = 1 ∧
    n.factorization (2 * q - 1) = 1)
  apply le_trans (Finset.card_le_card (t := (A ∪ B).image (fun d => 2 * d - 1)) ?_)
  · exact Finset.card_image_le.trans ((Finset.card_union_le A B).trans
      (Nat.add_le_add (hC n hn) (hD n hn)))
  intro p hp
  obtain ⟨hs, hex⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpn, hp2, he, hr⟩ := Finset.mem_filter.mp hs
  let d := (p + 1) / 2
  obtain ⟨j, hj⟩ := (Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2
  have hrec : 2 * d - 1 = p := by dsimp [d]; omega
  have hmod : d % 3 = 1 := by dsimp [d]; omega
  have hd := hdiv n hn p hpn hp2 he
  refine Finset.mem_image.mpr ⟨d, Finset.mem_union.mpr ?_, hrec⟩
  by_cases hprime : d.Prime
  · right
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hprime, hd, hn.2.ne'⟩,
      hex.resolve_left (fun h => h hprime), hmod, hrec.symm ▸ he⟩
  · left
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, hn.2.ne'⟩,
      hprime, hmod, hrec.symm ▸ he⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2
