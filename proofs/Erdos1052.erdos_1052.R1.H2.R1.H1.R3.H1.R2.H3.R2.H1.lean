import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3_H1_R2_H3_R2.H1 := by
  intro n hn S hS S_even S_odd P hsum2
  have hpos : 0 < n := (sum_udiv_of_isUnitaryPerfect hn).1
  have hn0 : n ≠ 0 := hpos.ne'
  have hdisj_eo : Disjoint S_even S_odd := by
    rw [Finset.disjoint_left]
    intro q hqe hqo
    have he := (Finset.mem_filter.mp hqe).2
    have ho := (Finset.mem_filter.mp hqo).2
    exact (Nat.not_odd_iff_even.mpr he) ho
  have hunion_eo : S_even ∪ S_odd = S := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, S_even, S_odd]
    constructor
    · rintro (⟨hq, -⟩ | ⟨hq, -⟩) <;> exact hq
    · intro hq
      rcases Nat.even_or_odd (n.factorization q) with he | ho
      · exact Or.inl ⟨hq, he⟩
      · exact Or.inr ⟨hq, ho⟩
  have hev1 : ∀ q ∈ S_even, (1 + q ^ n.factorization q).factorization 2 = 1 := by
    intro q hq
    obtain ⟨hqS, he⟩ := Finset.mem_filter.mp hq
    obtain ⟨hpr, hq2, -⟩ := (hS q).mp hqS
    exact one_add_even_pow_factorization_two hpr hq2 he
  obtain ⟨hdisj_SP, hunion_SP⟩ := union_S_P_eq_erase_two hn0 hS
  have hP_eq : ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 =
      ∑ p ∈ P, (1 + p).factorization 2 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hev_sum : ∑ q ∈ S_even, (1 + q ^ n.factorization q).factorization 2 = S_even.card := by
    calc
      ∑ q ∈ S_even, (1 + q ^ n.factorization q).factorization 2 = ∑ _q ∈ S_even, 1 :=
        Finset.sum_congr rfl fun q hq => hev1 q hq
      _ = S_even.card := by simp
  have hdecomp : padicValNat 2 n + 1 =
      S_even.card +
      (∑ q ∈ S_odd, (1 + q ^ n.factorization q).factorization 2) +
      (∑ p ∈ P, (1 + p).factorization 2) := by
    rw [hsum2, ← hunion_SP, Finset.sum_union hdisj_SP, ← hunion_eo,
      Finset.sum_union hdisj_eo, hev_sum, hP_eq]
  exact ⟨hdisj_eo, hunion_eo, hev1, hdecomp⟩
