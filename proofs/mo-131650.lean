import OMAStatements.S_mo_131650

namespace MO131650Proof

open Polynomial OMA.S_mo_131650

abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ

lemma card_eigs (N : M4) : (eigs N).card = 4 := by
  unfold eigs
  rw [Matrix.charpoly_map,
    IsAlgClosed.card_roots_map_eq_natDegree_of_injective _ (algebraMap ℝ ℂ).injective,
    Matrix.charpoly_natDegree_eq_dim]
  simp

lemma real_add_nonreal (N : M4) : realCount N + nonrealCount N = 4 := by
  unfold realCount nonrealCount
  rw [← Multiset.card_add, Multiset.filter_add_not, card_eigs]

lemma mem_eigs (N : M4) (r : ℝ) (h : N.charpoly.IsRoot r) : (r : ℂ) ∈ eigs N := by
  unfold eigs
  rw [Matrix.charpoly_map, mem_roots (Monic.ne_zero ((Matrix.charpoly_monic N).map _))]
  have := h.map (f := algebraMap ℝ ℂ)
  simpa using this

lemma mem_real (N : M4) (r : ℝ) (h : N.charpoly.IsRoot r) :
    (r : ℂ) ∈ (eigs N).filter (fun z => z.im = 0) :=
  Multiset.mem_filter.2 ⟨mem_eigs N r h, by simp⟩

lemma eval_zero_charpoly (N : M4) : N.charpoly.eval 0 = N.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero]
  norm_num

lemma real_ge_one (N : M4) (h : N.det = 0) : 1 ≤ realCount N := by
  have h0 : N.charpoly.IsRoot 0 := by
    simp only [IsRoot, eval_zero_charpoly, h]
  exact Multiset.card_pos_iff_exists_mem.2 ⟨_, mem_real N 0 h0⟩

lemma real_ge_two (N : M4) (h : N.det < 0) : 2 ≤ realCount N := by
  set q := N.charpoly with hqdef
  have hq0 : q.eval 0 < 0 := by rw [hqdef, eval_zero_charpoly]; exact h
  have hdeg : q.natDegree = 4 := by simp [q, Matrix.charpoly_natDegree_eq_dim]
  have hmon : q.Monic := Matrix.charpoly_monic N
  have t1 := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg q
    (by rw [degree_eq_natDegree hmon.ne_zero, hdeg]; norm_num)
    (by rw [hmon.leadingCoeff]; norm_num)
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.1 (t1.eventually (Filter.eventually_gt_atTop 0))
  have hpos : 0 < q.eval (max B 1) := hB _ (le_max_left _ _)
  have hB1 : (0 : ℝ) ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨a, ⟨ha0, -⟩, ha⟩ := intermediate_value_Icc hB1 q.continuous.continuousOn
    ⟨hq0.le, hpos.le⟩
  have ha' : 0 < a := lt_of_le_of_ne ha0 (by rintro rfl; linarith)
  set r := q.comp (-X) with hrdef
  have hr_lc : r.leadingCoeff = 1 := by
    rw [hrdef, comp_neg_X_leadingCoeff_eq, hdeg, hmon.leadingCoeff]; norm_num
  have hr_deg : r.natDegree = 4 := by
    rw [hrdef, natDegree_comp]; simp [hdeg]
  have t2 := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg r
    (by rw [degree_eq_natDegree (by intro h0; rw [h0] at hr_lc; simp at hr_lc), hr_deg]; norm_num)
    (by rw [hr_lc]; norm_num)
  obtain ⟨C, hC⟩ := Filter.eventually_atTop.1 (t2.eventually (Filter.eventually_gt_atTop 0))
  have hneg : 0 < q.eval (-(max C 1)) := by
    have := hC (max C 1) (le_max_left _ _)
    simpa [hrdef, eval_comp] using this
  have hC1 : -(max C 1) ≤ (0 : ℝ) := by
    have : (1 : ℝ) ≤ max C 1 := le_max_right _ _
    linarith
  obtain ⟨b, ⟨-, hb0⟩, hb⟩ := intermediate_value_Icc' hC1 q.continuous.continuousOn
    ⟨hq0.le, hneg.le⟩
  have hb' : b < 0 := lt_of_le_of_ne hb0 (by rintro rfl; linarith)
  have hab : (a : ℂ) ≠ (b : ℂ) := by
    intro e; have := Complex.ofReal_injective e; linarith
  have hnd : ({(a : ℂ), (b : ℂ)} : Multiset ℂ).Nodup := by
    rw [Multiset.insert_eq_cons, Multiset.nodup_cons]
    exact ⟨by simpa using hab, Multiset.nodup_singleton _⟩
  have hsub : ({(a : ℂ), (b : ℂ)} : Multiset ℂ) ≤ (eigs N).filter (fun z => z.im = 0) := by
    rw [Multiset.le_iff_subset hnd]
    intro z hz
    rw [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact mem_real N a ha
    · exact mem_real N b hb
  have := Multiset.card_le_card hsub
  rw [Multiset.insert_eq_cons, Multiset.card_cons, Multiset.card_singleton] at this
  exact this

lemma pairs_le_two (N : M4) : nonrealCount N / 2 ≤ 2 := by
  have := real_add_nonreal N; omega

lemma pairs_le_one (N : M4) (h : N.det ≤ 0) : nonrealCount N / 2 ≤ 1 := by
  rcases h.lt_or_eq with h | h
  · have := real_ge_two N h; have := real_add_nonreal N; omega
  · have := real_ge_one N h; have := real_add_nonreal N; omega

lemma det_swap_mul (M : M4) (i j : Fin 4) (hij : i ≠ j) (σ : Equiv.Perm (Fin 4)) :
    (M.submatrix (⇑(Equiv.swap i j * σ)) id).det = -(M.submatrix σ id).det := by
  rw [Matrix.det_permute, Matrix.det_permute, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
  push_cast; ring

lemma pair_le (M : M4) (i j : Fin 4) (hij : i ≠ j) (σ : Equiv.Perm (Fin 4)) :
    nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2 ≤ 3 := by
  have hd := det_swap_mul M i j hij σ
  rcases le_or_gt (M.submatrix σ id).det 0 with h | h
  · have := pairs_le_one _ h; have := pairs_le_two (M.submatrix (⇑(Equiv.swap i j * σ)) id)
    omega
  · have := pairs_le_one (M.submatrix (⇑(Equiv.swap i j * σ)) id) (by rw [hd]; linarith)
    have := pairs_le_two (M.submatrix σ id)
    omega

lemma sum_pair (M : M4) (i j : Fin 4) :
    2 * c M = ∑ σ : Equiv.Perm (Fin 4), (nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2) := by
  rw [Finset.sum_add_distrib]
  have h1 := Equiv.sum_comp (Equiv.mulLeft (Equiv.swap i j))
    (fun σ : Equiv.Perm (Fin 4) => nonrealCount (M.submatrix σ id) / 2)
  simp only [Equiv.coe_mulLeft] at h1
  rw [h1, c]; ring

lemma card_perm4 : Fintype.card (Equiv.Perm (Fin 4)) = 24 := by
  rw [Fintype.card_perm, Fintype.card_fin]; rfl

lemma c_le (M : M4) : c M ≤ 36 := by
  have h := sum_pair M 0 1
  have h2 : ∑ σ : Equiv.Perm (Fin 4), (nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap (0 : Fin 4) 1 * σ)) id) / 2)
      ≤ ∑ _σ : Equiv.Perm (Fin 4), 3 :=
    Finset.sum_le_sum (fun σ _ => pair_le M 0 1 (by decide) σ)
  rw [Finset.sum_const, Finset.card_univ, card_perm4, smul_eq_mul] at h2
  omega

lemma swap_case (A B : M4) (hd : B.det = -A.det) (hA : nonrealCount A / 2 = 2)
    (hB : nonrealCount B / 2 = 1) : realCount A = 0 ∧ realCount B = 2 := by
  have hA0 : 0 < A.det := by
    by_contra hc; push_neg at hc; have := pairs_le_one A hc; omega
  have := real_ge_two B (by rw [hd]; linarith)
  have := real_add_nonreal A; have := real_add_nonreal B
  constructor <;> omega

end MO131650Proof

open OMA.S_mo_131650 MO131650Proof in
theorem OMA.solution : type_of% @OMA.S_mo_131650.main := by
  refine ⟨c_le, fun M hM i j hij => ?_⟩
  have h := sum_pair M i j
  have hle : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin 4))),
      nonrealCount (M.submatrix σ id) / 2
        + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2 ≤ 3 :=
    fun σ _ => pair_le M i j hij σ
  have hsum : ∑ σ : Equiv.Perm (Fin 4), (nonrealCount (M.submatrix σ id) / 2
      + nonrealCount (M.submatrix (⇑(Equiv.swap i j * σ)) id) / 2)
      = ∑ _σ : Equiv.Perm (Fin 4), 3 := by
    rw [← h, hM, Finset.sum_const, Finset.card_univ, card_perm4, smul_eq_mul]
  have h1 := (Finset.sum_eq_sum_iff_of_le hle).1 hsum 1 (Finset.mem_univ _)
  rw [mul_one] at h1
  have hM1 : M.submatrix (⇑(1 : Equiv.Perm (Fin 4))) id = M := by
    rw [Equiv.Perm.coe_one]; exact Matrix.submatrix_id_id M
  rw [hM1] at h1
  have hd := det_swap_mul M i j hij 1
  rw [mul_one, hM1] at hd
  have hdA : M.det = -(M.submatrix (⇑(Equiv.swap i j)) id).det := by rw [hd]; ring
  have hA2 := pairs_le_two M
  have hB2 := pairs_le_two (M.submatrix (⇑(Equiv.swap i j)) id)
  rcases Nat.lt_or_ge (nonrealCount M / 2) 2 with hlt | hge
  · obtain ⟨e1, e2⟩ := swap_case _ _ hdA (by omega) (by omega)
    rw [e1, e2]; rfl
  · obtain ⟨e1, e2⟩ := swap_case _ _ hd (by omega) (by omega)
    rw [e1, e2]; rfl
