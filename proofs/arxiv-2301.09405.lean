import OMAStatements.S_arxiv_2301_09405

open Set MeasureTheory OMA.S_arxiv_2301_09405

private def cubicCoordinate (t : ℝ) : ℝ :=
  (6 * t - 1) * (6 * t - 3) * (6 * t - 5)

private def path (t : ℝ) : Fin 2 → ℝ := ![cubicCoordinate t, 0]

private theorem path_lipschitz : IsLipschitz path := by
  have h : ContDiff ℝ 1 path := by
    apply contDiff_pi.2
    intro i
    fin_cases i
    · change ContDiff ℝ 1 cubicCoordinate
      unfold cubicCoordinate
      fun_prop
    · change ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ))
      exact contDiff_const
  exact h.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc

private theorem path_volume (a b : ℝ) :
    volume (convexHull ℝ (path '' Icc a b)) = 0 := by
  let s : Fin 2 → Set ℝ := ![univ, {0}]
  have hsub : convexHull ℝ (path '' Icc a b) ⊆ univ.pi s := by
    apply convexHull_min
    · rintro _ ⟨t, _, rfl⟩ i _
      fin_cases i
      · exact mem_univ _
      · simp [path, s]
    · apply convex_pi
      intro i _
      fin_cases i
      · exact convex_univ
      · exact convex_singleton _
  apply measure_mono_null hsub
  rw [volume_pi_pi, Fin.prod_univ_two]
  simp [s]

private theorem path_signature (a b : ℝ) : alternatingSignature path a b = 0 := by
  unfold alternatingSignature
  have h (t : Fin 2 → ℝ) :
      (Matrix.of (fun (i j : Fin 2) => derivWithin (fun s => path s i) (Icc a b) (t j))).det =
        0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 2)
    intro j
    change derivWithin (fun _ : ℝ => (0 : ℝ)) (Icc a b) (t j) = 0
    simp
  simp only [h, integral_zero, mul_zero]

private theorem path_not_cyclic : ¬ IsCyclic path := by
  intro hc
  obtain ⟨y, ⟨⟨K, hK⟩, horder⟩, hy⟩ := hc 1 one_pos
  let f : ℝ → ℝ := fun t => y t 0
  have hnear (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : |cubicCoordinate t - f t| < 1 := by
    have h := (dist_le_pi_dist (path t) (y t) 0).trans_lt (hy t ht)
    rw [Real.dist_eq] at h
    exact h
  have h0 : f 0 < 0 := by
    have h := (abs_lt.mp (hnear 0 (by norm_num))).1
    norm_num [cubicCoordinate] at h
    linarith
  have h1 : 0 < f (1/3) := by
    have h := (abs_lt.mp (hnear (1/3) (by constructor <;> norm_num))).2
    norm_num [cubicCoordinate] at h
    linarith
  have h2 : f (2/3) < 0 := by
    have h := (abs_lt.mp (hnear (2/3) (by constructor <;> norm_num))).1
    norm_num [cubicCoordinate] at h
    linarith
  have h3 : 0 < f 1 := by
    have h := (abs_lt.mp (hnear 1 (by norm_num))).2
    norm_num [cubicCoordinate] at h
    linarith
  have hf : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (continuous_apply 0).comp_continuousOn hK.continuousOn
  have hfa : ContinuousOn f (Icc (0 : ℝ) (1/3)) :=
    hf.mono (Icc_subset_Icc le_rfl (by norm_num))
  have hfb : ContinuousOn f (Icc (1/3 : ℝ) (2/3)) :=
    hf.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have hfc : ContinuousOn f (Icc (2/3 : ℝ) 1) :=
    hf.mono (Icc_subset_Icc (by norm_num) le_rfl)
  obtain ⟨u, hu, huf⟩ := intermediate_value_Ioo (by norm_num) hfa ⟨h0, h1⟩
  obtain ⟨v, hv, hvf⟩ := intermediate_value_Ioo' (by norm_num) hfb ⟨h2, h1⟩
  obtain ⟨w, hw, hwf⟩ := intermediate_value_Ioo (by norm_num) hfc ⟨h2, h3⟩
  have hmono : StrictMono (![u, v, w] : Fin 3 → ℝ) := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact hu.2.trans hv.1
    · exact hv.2.trans hw.1
  have hmem (i : Fin 3) : (![u, v, w] : Fin 3 → ℝ) i ∈ Icc (0 : ℝ) 1 := by
    fin_cases i
    · exact ⟨hu.1.le, hu.2.le.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 1/3).trans hv.1.le, hv.2.le.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (0 : ℝ) ≤ 2/3).trans hw.1.le, hw.2.le⟩
  have hpos := horder ![u, v, w] hmono hmem
  have hdet : (Matrix.of (fun (i j : Fin 3) =>
      Fin.cases (1 : ℝ) (fun k => y (![u, v, w] j) k) i)).det = (0 : ℝ) := by
    apply Matrix.det_eq_zero_of_row_eq_zero (1 : Fin 3)
    intro j
    fin_cases j
    · exact huf
    · exact hvf
    · exact hwf
  exact (lt_irrefl (0 : ℝ)) (hdet ▸ hpos)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2301_09405.main) := by
  intro h
  refine path_not_cyclic ((h 2 (by decide) path path_lipschitz).2 ?_)
  intro a b _ _ _
  rw [path_volume, path_signature, ENNReal.toReal_zero]
