import OMAStatements.S_mo_322054
open Matrix

-- Proof. Fix x outside the union. For each y pick g_y : X -> [0,1] vanishing on pts y with
-- g_y x = 1. The trace of phi(g_y) at y' is the real sum of g_y over pts y', hence continuous in
-- y' and 0 at y'= y; finitely many sets {sum < 1/2} cover Y, and the intersection of the
-- corresponding {g_y > 1/2} is an open neighbourhood of x missing the union.

theorem OMA.solution : type_of% @OMA.S_mo_322054.main := by
  intro X Y _ _ _ _ _ _ n φ u pts h
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  have hg : ∀ y, ∃ g : C(X, ℝ), (∀ i, g (pts y i) = 0) ∧ g x = 1 ∧ ∀ x', 0 ≤ g x' := fun y => by
    obtain ⟨g, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed
      (Set.finite_range (pts y)).isClosed isClosed_singleton
      (Set.disjoint_singleton_right.mpr fun hy => hx (Set.mem_iUnion.mpr ⟨y, hy⟩))
    exact ⟨g, fun i => h0 ⟨i, rfl⟩, h1 rfl, fun x' => (h01 x').1⟩
  choose g hg0 hg1 hgnn using hg
  have hT : ∀ y, Continuous fun y' => ∑ i, g y (pts y' i) := fun y => by
    let f : C(X, ℂ) := ⟨_, Complex.continuous_ofReal.comp (g y).continuous⟩
    have e : ∀ y', ∑ j, φ f j j y' = ∑ i, (g y (pts y' i) : ℂ) := fun y' => by
      have e := congrArg Matrix.trace (h y' f)
      rw [trace_mul_comm, ← Matrix.mul_assoc, mem_unitaryGroup_iff'.mp (u y').2, Matrix.one_mul,
        trace_diagonal] at e
      simpa [Matrix.trace, f] using e
    simpa [Function.comp_def, e] using
      Complex.continuous_re.comp (continuous_finsetSum Finset.univ fun j _ => (φ f j j).continuous)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => {y' | ∑ i, g y (pts y' i) < 1 / 2})
    (fun y => isOpen_lt (hT y) continuous_const) fun y _ => Set.mem_iUnion.mpr ⟨y, by simp [hg0]⟩
  refine ⟨⋂ y ∈ t, {x' | 1 / 2 < g y x'}, ?_,
    isOpen_biInter_finset fun y _ => isOpen_lt continuous_const (g y).continuous, by norm_num [hg1]⟩
  intro x' hx' hS
  obtain ⟨y', i, rfl⟩ := Set.mem_iUnion.mp hS
  obtain ⟨y, hyt, hyV⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y'))
  have := Finset.single_le_sum (fun k _ => hgnn y (pts y' k)) (Finset.mem_univ i)
  have := Set.mem_iInter₂.mp hx' y hyt
  simp at hyV this
  linarith
