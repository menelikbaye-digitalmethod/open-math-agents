import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2

/-! Finiteness for fixed support size via the antichain of prime-power tuples. -/
open OMA.R_Erdos1052_erdos_1052_R2

private lemma exact_bound (k : ℕ) : ∃ N : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card = k → n ≤ N := by
  classical
  let S : Set (Fin k → ℕ) := {x | (∀ i, 0 < x i) ∧
    (∏ i, (1 + (1 : ℚ) / x i)) = 2}
  have hs : S.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hne hle
    obtain ⟨i, hi⟩ : ∃ i, x i < y i := by
      by_contra! h
      exact hne (funext fun i => le_antisymm (hle i) (h i))
    have hh : (∏ j, (1 + (1 : ℚ) / y j)) < ∏ j, (1 + (1 : ℚ) / x j) := by
      apply Finset.prod_lt_prod
      · intro j _
        positivity
      · intro j _
        apply add_le_add_right
        apply one_div_le_one_div_of_le
        · exact_mod_cast hx.1 j
        · exact_mod_cast hle j
      · refine ⟨i, Finset.mem_univ _, add_lt_add_right ?_ _⟩
        apply one_div_lt_one_div_of_lt
        · exact_mod_cast hx.1 i
        · exact_mod_cast hi
    rw [hy.2, hx.2] at hh
    exact lt_irrefl _ hh
  obtain ⟨N, hN⟩ := (hs.image (fun x => ∏ i, x i)).bddAbove
  refine ⟨N, ?_⟩
  intro n hn hk
  let e : Fin k ≃ ↥n.primeFactors := (Fintype.equivFinOfCardEq (by simpa using hk)).symm
  let x (i : Fin k) : ℕ := (e i).val ^ n.factorization (e i).val
  have transport (f : ℕ → ℕ) : (∏ i, f (e i).val) = ∏ p ∈ n.primeFactors, f p := by
    rw [e.prod_comp (fun p => f p.val), Finset.prod_coe_sort]
  have hx : ∏ i, x i = n :=
    (transport (fun p => p ^ n.factorization p)).trans (prod_primeFactors_pow_self hn.2.ne')
  have ha : (∏ i, (1 + x i)) = 2 * n :=
    (transport (fun p => 1 + p ^ n.factorization p)).trans
      ((sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2)
  have hp (i) : 0 < x i := pow_pos (Nat.prime_of_mem_primeFactors (e i).property).pos _
  apply hN
  refine ⟨x, ⟨hp, ?_⟩, hx⟩
  calc
    _ = ∏ i, ((1 + (x i : ℚ)) / x i) := by
      apply Finset.prod_congr rfl
      intro i _
      have h : (x i : ℚ) ≠ 0 := by exact_mod_cast (hp i).ne'
      field_simp
      ring
    _ = 2 := by
      rw [Finset.prod_div_distrib, div_eq_iff]
      · exact_mod_cast ha.trans (congrArg (2 * ·) hx.symm)
      · exact_mod_cast (hx.trans_ne hn.2.ne')

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R2_H1_R2.H3 := by
  intro k
  induction k with
  | zero =>
    obtain ⟨N, h⟩ := exact_bound 0
    exact ⟨N, fun n hn hk => h n hn (by omega)⟩
  | succ k ih =>
    obtain ⟨N, h⟩ := ih
    obtain ⟨M, g⟩ := exact_bound (k + 1)
    refine ⟨max N M, fun n hn hk => ?_⟩
    by_cases hc : n.primeFactors.card ≤ k
    · exact (h n hn hc).trans (le_max_left _ _)
    · exact (g n hn (by omega)).trans (le_max_right _ _)
