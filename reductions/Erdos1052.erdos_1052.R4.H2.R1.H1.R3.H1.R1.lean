import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1

/-- Contributions from the component at two. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    (S.filter (fun q => q ∣ 1 + 2 ^ n.factorization 2)).card ≤ A

/-- Linear factors of the sums from odd bases of odd exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (n.factorization p))
    (S.filter (fun q => ∃ p ∈ U, q ∣ 1 + p)).card ≤ B

/-- Residual factors after dividing out the linear factor. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
    let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (n.factorization p))
    (S.filter (fun q => ∃ p ∈ U, q ∣ (1 + p ^ n.factorization p) / (1 + p))).card ≤ C

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨A + B + C, fun n hn => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ 2 ∧ Even (n.factorization q))
  let U := n.primeFactors.filter (fun p => p ≠ 2 ∧ Odd (n.factorization p))
  let X := S.filter (fun q => q ∣ 1 + 2 ^ n.factorization 2)
  let Y := S.filter (fun q => ∃ p ∈ U, q ∣ 1 + p)
  let Z := S.filter (fun q => ∃ p ∈ U, q ∣ (1 + p ^ n.factorization p) / (1 + p))
  have hsub : S.filter (fun q => q ∣ ∏ p ∈ n.primeFactors \ S, (1 + p ^ n.factorization p))
      ⊆ (X ∪ Y) ∪ Z := by
    intro q hq
    obtain ⟨hqS, hd⟩ := Finset.mem_filter.mp hq
    have hprime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hqS).1
    obtain ⟨p, hp, hqp⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
    obtain ⟨hpn, hpS⟩ := Finset.mem_sdiff.mp hp
    simp only [Finset.mem_union]
    by_cases hp2 : p = 2
    · subst p
      exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hqS, hqp⟩))
    have he : Odd (n.factorization p) := by
      apply Nat.not_even_iff_odd.mp
      exact fun h => hpS (Finset.mem_filter.mpr ⟨hpn, hp2, h⟩)
    have hpU : p ∈ U := Finset.mem_filter.mpr ⟨hpn, hp2, he⟩
    obtain ⟨t, _, ht⟩ :=
      OMA.R_Erdos1052_erdos_1052_R4_H2_R1.one_add_pow_odd_eq_mul_odd
        ((Nat.prime_of_mem_primeFactors hpn).odd_of_ne_two hp2) he
    rw [ht] at hqp
    rcases hprime.dvd_mul.mp hqp with hlin | hres
    · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hqS, p, hpU, hlin⟩))
    · apply Or.inr
      apply Finset.mem_filter.mpr
      refine ⟨hqS, p, hpU, ?_⟩
      simpa [ht, Nat.mul_div_cancel_left _ (by omega : 0 < 1 + p)] using hres
  exact (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
    Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add (hA n hn) (hB n hn))) (hC n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H1_R3_H1_R1
