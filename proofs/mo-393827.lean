import OMAStatements.S_mo_393827

/- Each node has a neighborhood containing no other node. A smooth bump
supported there interpolates its own value without affecting any other. -/

theorem OMA.solution : type_of% @OMA.S_mo_393827.main := by
  classical
  intro k _ n m I _ e y he
  let others (i : Fin I) := (Finset.univ.erase i).image e
  have bump (i : Fin I) := exists_contDiff_tsupport_subset (n := ⊤)
    ((others i).finite_toSet.isClosed.isOpen_compl.mem_nhds (x := e i) (by
      simp [others, he.eq_iff]))
  choose b hsupport hcompact hsmooth _ hone using bump
  have off {i j : Fin I} (h : j ≠ i) : b i (e j) = 0 := by
    by_contra hne
    exact hsupport i (subset_tsupport _ hne)
      (Finset.mem_image_of_mem e (Finset.mem_erase.mpr ⟨h, Finset.mem_univ j⟩))
  let term (i : Fin I) (x : EuclideanSpace ℝ (Fin n)) := b i x • y i
  let f := ∑ i, term i
  have eval (x) : f x = ∑ i, term i x := by simp [f, Finset.sum_apply]
  have smooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    rw [funext eval]
    exact ContDiff.sum fun i _ => (hsmooth i).smul contDiff_const
  have compact : HasCompactSupport f :=
    HasCompactSupport.finset_sum fun i _ => (hcompact i).smul_right (f' := fun _ => y i)
  refine ⟨f, smooth.of_le (by exact_mod_cast le_top), ?_, ?_⟩
  · exact ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := 1)
      (compact.iteratedFDeriv k) (smooth.iteratedFDeriv_right (by exact_mod_cast le_top)) (by simp)
  · intro i
    rw [eval, Finset.sum_eq_single i]
    · simp [term, hone]
    · intro j _ hji
      simp [term, off hji.symm]
    · simp
