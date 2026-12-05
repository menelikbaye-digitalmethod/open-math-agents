import OMAStatements.S_mse_3821760

namespace OMA.P3821760

open Polynomial

/-- A nonzero polynomial has fewer sign variations than nonzero terms. -/
lemma sv_lt_card : ∀ (k : ℕ) (P : ℝ[X]), P.support.card = k → P ≠ 0 →
    signVariations P + 1 ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hk hP
    have hpos : 0 < P.support.card := Finset.card_pos.mpr (nonempty_support_iff.mpr hP)
    by_cases h0 : P.eraseLead = 0
    · have hm : P = monomial P.natDegree P.leadingCoeff := by
        have h := eraseLead_add_monomial_natDegree_leadingCoeff P
        rw [h0, zero_add] at h
        exact h.symm
      have hsv : signVariations P = 0 := by
        rw [hm]
        exact signVariations_monomial _ _
      omega
    · have h3 : P.eraseLead.support.card < P.support.card := eraseLead_support_card_lt hP
      have h1 := ih P.eraseLead.support.card (by omega) P.eraseLead rfl h0
      have h2 := signVariations_le_eraseLead_succ (P := P)
      omega

end OMA.P3821760

open Polynomial OMA.S_mse_3821760 OMA.P3821760 in
theorem OMA.solution : type_of% @OMA.S_mse_3821760.main := by
  intro n hn a₀ a b hb p hp hdeg
  have hnd : 0 < p.natDegree := by
    rw [hdeg]
    exact hb _
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, natDegree_zero] at hnd
    exact lt_irrefl _ hnd
  -- the support has at most n + 1 elements
  have hsub : p.support ⊆ insert 0 (Finset.univ.image b) := by
    intro m hm
    rw [mem_support_iff] at hm
    by_contra hc
    apply hm
    have h0 : m ≠ 0 := fun h => hc (by rw [h]; exact Finset.mem_insert_self _ _)
    have hi : ∀ i, m ≠ b i := fun i h =>
      hc (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h.symm⟩))
    rw [hp, coeff_add, coeff_C, if_neg h0, zero_add, finset_sum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul, coeff_X_pow, if_neg (hi i), mul_zero]
  have hcard : p.support.card ≤ n + 1 := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
    have h1 : (Finset.univ.image b).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at h1
    omega
  have hsv := sv_lt_card p.support.card p rfl hp0
  have hdes := roots_countP_pos_le_signVariations p
  have hF : ((p.roots.filter (fun t => 0 < t)).toFinset).card ≤ n := by
    have h1 := Multiset.toFinset_card_le (p.roots.filter (fun t => 0 < t))
    rw [← Multiset.countP_eq_card_filter] at h1
    omega
  have hS : {t : ℝ | 0 ≤ t ∧ p.eval t = 0} ⊆
      ((insert 0 ((p.roots.filter (fun t => 0 < t)).toFinset) : Finset ℝ) : Set ℝ) := by
    intro t ht
    rw [Finset.mem_coe, Finset.mem_insert]
    rcases eq_or_lt_of_le ht.1 with h | h
    · left
      exact h.symm
    · right
      rw [Multiset.mem_toFinset, Multiset.mem_filter]
      exact ⟨(mem_roots hp0).mpr ht.2, h⟩
  have hfin : ((insert 0 ((p.roots.filter (fun t => 0 < t)).toFinset) : Finset ℝ) :
      Set ℝ).Finite := Finset.finite_toSet _
  refine ⟨⟨hfin.subset hS, ?_⟩, ?_⟩
  · refine (Set.ncard_le_ncard hS hfin).trans ?_
    rw [Set.ncard_coe_finset]
    exact (Finset.card_insert_le _ _).trans (by omega)
  · have hd : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [degree_map]
      exact natDegree_pos_iff_degree_pos.mp hnd
    obtain ⟨z, hz⟩ := Complex.exists_root hd
    refine ⟨z, ?_⟩
    rw [aeval_def, ← eval_map]
    exact hz
