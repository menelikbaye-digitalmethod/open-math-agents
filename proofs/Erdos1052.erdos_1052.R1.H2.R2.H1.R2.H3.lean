import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2

-- Problem: Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H3
-- Credit: @mijuny

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R2.H3 := by
  intro n hn hnsq
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hsum hge1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hRS_disj : Disjoint R S :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1.2 h2.2
  have herase_eq : n.primeFactors.erase 2 = R ∪ S := by
    ext p
    simp only [R, S, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : n.factorization p = 1 <;> tauto
  have hS3_ge2 : ∀ p ∈ S, (1 + if p % 4 = 3 then 1 else 0) ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp_er : p ∈ n.primeFactors.erase 2 := by
      rw [herase_eq]; exact Finset.mem_union_right R hp
    split_ifs with hmod
    · have hp1 : n.factorization p = 1 := (Finset.mem_filter.mp hp).2.2
      rw [hp1, pow_one]
      have hdvd4 : 2 ^ 2 ∣ 1 + p := by
        rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]; omega
      exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd4
    · exact hge1 p hp_er
  have hS_sum : (S.filter (fun p => p % 4 = 3)).card + S.card ≤
      ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
    have hrew : (S.filter (fun p => p % 4 = 3)).card + S.card =
        ∑ p ∈ S, (1 + if p % 4 = 3 then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.card_filter, add_comm]
    rw [hrew]
    exact Finset.sum_le_sum hS3_ge2
  have hR_sum : R.card ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 := by
    calc R.card = ∑ _q ∈ R, 1 := by simp
      _ ≤ ∑ q ∈ R, (1 + q ^ n.factorization q).factorization 2 :=
        Finset.sum_le_sum fun q hq => hge1 q (by rw [herase_eq]; exact Finset.mem_union_left S hq)
  have htot : (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ padicValNat 2 n + 1 := by
    rw [hsum, herase_eq, Finset.sum_union hRS_disj]
    omega
  have hR1 : 1 ≤ R.card := by
    set a := padicValNat 2 n
    have hdvd : 2 ^ a ∣ n := pow_padicValNat_dvd
    set m := n / 2 ^ a
    have hm0 : m ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hn.2 hdvd) (by positivity)).ne'
    have hm_not_sq : ∃ r : ℕ, 2 ≤ m.factorization r := by
      by_contra hall
      push Not at hall
      apply hnsq
      exact (Nat.squarefree_iff_factorization_le_one hm0).mpr fun r => by
        have := hall r; omega
    obtain ⟨r, hr2⟩ := hm_not_sq
    have hm_fac2 : m.factorization 2 = 0 := by
      rw [Nat.factorization_div hdvd, Finsupp.tsub_apply,
        Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
        Nat.factorization_def n Nat.prime_two]
      omega
    have hr_ne2 : r ≠ 2 := by rintro rfl; omega
    have hm_dvd_n : m ∣ n := Nat.div_dvd_of_dvd hdvd
    have hle : m.factorization r ≤ n.factorization r :=
      (Nat.factorization_le_iff_dvd hm0 hn0).mpr hm_dvd_n r
    have hr_mem : r ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hrR : r ∈ R := Finset.mem_filter.mpr ⟨hr_mem, hr_ne2, by omega⟩
    exact Finset.card_pos.mpr ⟨r, hrR⟩
  exact ⟨htot, hR1⟩
