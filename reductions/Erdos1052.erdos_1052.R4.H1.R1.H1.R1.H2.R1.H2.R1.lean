import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1

-- Control the small prime divisors in an admissible order class.
def H1 : Prop :=
  ∃ k B : ℕ, 0 < k ∧ ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    2 ≤ n.factorization 2 → Even (n.factorization 2) →
    ∀ d : ℕ, d ∣ 2 * n.factorization 2 → ¬ d ∣ n.factorization 2 →
    (n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1 ∧
      orderOf (2 : ZMod p) = d ∧ p ^ k ≤ 2 ^ d)).card ≤ B

-- Large prime divisors of the same order consume the product budget of 2^d - 1.
def H2 : Prop :=
  ∀ k d : ℕ, 0 < k → 0 < d → ∀ S : Finset ℕ,
    (∀ p ∈ S, p.Prime ∧ orderOf (2 : ZMod p) = d ∧ 2 ^ d < p ^ k) →
    S.card ≤ k

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨k, B, hk, hB⟩ hlarge
  refine ⟨B + k, fun n hn ha he d hd hnd => ?_⟩
  have hdpos : 0 < d := by
    by_contra! h
    have : d = 0 := by omega
    subst d
    simp_all
  let S := n.primeFactors.filter (fun p => p % 12 = 1 ∧ n.factorization p = 1 ∧
    orderOf (2 : ZMod p) = d)
  change S.card ≤ B + k
  let T := S.filter (fun p => p ^ k ≤ 2 ^ d)
  have ht : T.card ≤ B := by
    apply le_trans _ (hB n hn ha he d hd hnd)
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hs, hl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hnp, hm, hv, ho⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_filter.mpr ⟨hnp, hm, hv, ho, hl⟩
  have hu : (S \ T).card ≤ k := by
    apply hlarge k d hk hdpos
    intro p hp
    obtain ⟨hs, ht'⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hnp, _, _, ho⟩ := Finset.mem_filter.mp hs
    refine ⟨Nat.prime_of_mem_primeFactors hnp, ho, lt_of_not_ge ?_⟩
    intro hl
    exact ht' (Finset.mem_filter.mpr ⟨hs, hl⟩)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hsub] at hu
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1
