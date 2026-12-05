import OMAStatements.S_arxiv_2302_14194

open scoped BigOperators
open RealInnerProductSpace

private theorem variance {I E : Type} [Fintype I] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : I → ℝ) (ha : ∑ i, a i = 1) (x : I → E) :
    (∑ i, a i * ‖x i‖ ^ 2) = ‖∑ i, a i • x i‖ ^ 2 +
      (1 / 2) * ∑ i, ∑ j, a i * a j * dist (x i) (x j) ^ 2 := by
  have hleft : (∑ i, ∑ j, a i * a j * ‖x i‖ ^ 2) = ∑ i, a i * ‖x i‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro i _
    calc
      (∑ j, a i * a j * ‖x i‖ ^ 2) = (a i * ‖x i‖ ^ 2) * ∑ j, a j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [ha, mul_one]
  have hright : (∑ i, ∑ j, a i * a j * ‖x j‖ ^ 2) = ∑ i, a i * ‖x i‖ ^ 2 := by
    rw [Finset.sum_comm, ← hleft]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmid : (∑ i, ∑ j, a i * a j * (2 * ⟪x i, x j⟫)) =
      2 * ‖∑ i, a i • x i‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [real_inner_comm (x j) (x i)]
    ring
  simp_rw [dist_eq_norm, norm_sub_sq_real, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, hleft, hright, hmid]
  ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_14194.main := by
  intro d p q h0 hedge hradial
  let a := fun i => q.coord i 0
  have ha : ∑ i, a i = 1 := q.sum_coord_apply_eq_one 0
  have hapos : ∀ i, 0 < a i := by
    rwa [q.interior_convexHull] at h0
  have hq : ∑ i, a i • q i = 0 := q.linear_combination_coord_eq_self 0
  have hr : (∑ i, a i * ‖p i‖ ^ 2) ≤ ∑ i, a i * ‖q i‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hapos i).le
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
    simpa using hradial i
  rw [variance a ha, variance a ha, hq, norm_zero] at hr
  have hs : (∑ i, ∑ j, a i * a j * dist (p i) (p j) ^ 2) ≤
      ∑ i, ∑ j, a i * a j * dist (q i) (q j) ^ 2 := by
    linarith [sq_nonneg ‖∑ i, a i • p i‖]
  have hterm (i j : Fin (d + 1)) :
      a i * a j * dist (q i) (q j) ^ 2 ≤ a i * a j * dist (p i) (p j) ^ 2 :=
    mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ dist_nonneg dist_nonneg).2 (hedge i j)) (mul_nonneg (hapos i).le (hapos j).le)
  have hdist : ∀ i j, dist (p i) (p j) = dist (q i) (q j) := by
    intro i j
    by_contra h
    have hlt := lt_of_le_of_ne (hedge i j) (Ne.symm h)
    have ht := mul_lt_mul_of_pos_left
      ((sq_lt_sq₀ dist_nonneg dist_nonneg).2 hlt) (mul_pos (hapos i) (hapos j))
    have hrow := Finset.sum_lt_sum (fun k _ => hterm i k) ⟨j, Finset.mem_univ _, ht⟩
    exact (not_lt_of_ge hs) (Finset.sum_lt_sum
      (fun k _ => Finset.sum_le_sum fun l _ => hterm k l) ⟨i, Finset.mem_univ _, hrow⟩)
  let f := fun x => Finset.univ.affineCombination ℝ q (fun i => p.coord i x)
  let g := fun x => Finset.univ.affineCombination ℝ p (fun i => q.coord i x)
  have hf x i : q.coord i (f x) = p.coord i x :=
    q.coord_apply_combination_of_mem (Finset.mem_univ i) (p.sum_coord_apply_eq_one x)
  have hg x i : p.coord i (g x) = q.coord i x :=
    p.coord_apply_combination_of_mem (Finset.mem_univ i) (q.sum_coord_apply_eq_one x)
  refine ⟨⟨f, g, fun x => p.ext_elem fun i => (hg _ i).trans (hf _ i),
    fun x => q.ext_elem fun i => (hf _ i).trans (hg _ i)⟩, ?_, ?_⟩
  · apply Isometry.of_dist_eq
    intro x y
    change dist (f x) (f y) = dist x y
    have hp := EuclideanGeometry.dist_affineCombination p
      (p.sum_coord_apply_eq_one x) (p.sum_coord_apply_eq_one y)
    have hq' := EuclideanGeometry.dist_affineCombination q
      (p.sum_coord_apply_eq_one x) (p.sum_coord_apply_eq_one y)
    rw [p.affineCombination_coord_eq_self, p.affineCombination_coord_eq_self] at hp
    simp_rw [← hdist] at hq'
    exact (mul_self_inj_of_nonneg dist_nonneg dist_nonneg).mp (hq'.trans hp.symm)
  · intro i
    change f (p i) = q i
    apply q.ext_elem
    intro j
    rw [hf]
    rw [p.coord_apply, q.coord_apply]
