import OMAStatements.S_mo_216353

open MeasureTheory Filter Topology OMA.S_mo_216353

namespace ZetaAux

lemma measurableSet_meshCube (d : ℕ) (r : ℝ) (j : Fin d → ℤ) :
    MeasurableSet (meshCube d r j) := by
  have : meshCube d r j = ⋂ i, (fun x : Fin d → ℝ => x i) ⁻¹'
      Set.Ico ((j i : ℝ) * r) (((j i : ℝ) + 1) * r) := by
    ext x; simp [meshCube, Set.mem_iInter]
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_Ico.preimage (measurable_pi_apply i)

lemma disjoint_meshCube (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Pairwise (Function.onFun Disjoint (meshCube d r)) := by
  intro j k hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hj hk
  apply hjk
  funext i
  obtain ⟨h1, h2⟩ := hj i
  obtain ⟨h3, h4⟩ := hk i
  have a1 : (j i : ℝ) < k i + 1 := lt_of_mul_lt_mul_right (h1.trans_lt h4) hr.le
  have a2 : (k i : ℝ) < j i + 1 := lt_of_mul_lt_mul_right (h3.trans_lt h2) hr.le
  have b1 : j i < k i + 1 := by exact_mod_cast a1
  have b2 : k i < j i + 1 := by exact_mod_cast a2
  omega

lemma iUnion_meshCube (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ⋃ j, meshCube d r j = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.2 ⟨fun i => ⌊x i / r⌋, fun i => ⟨?_, ?_⟩⟩
  · have := Int.floor_le (x i / r)
    calc (⌊x i / r⌋ : ℝ) * r ≤ x i / r * r := by gcongr
      _ = x i := by field_simp
  · have := Int.lt_floor_add_one (x i / r)
    calc x i = x i / r * r := by field_simp
      _ < ((⌊x i / r⌋ : ℝ) + 1) * r := by gcongr

lemma finite_meshSet (d : ℕ) {r : ℝ} (hr : 0 < r) {F : Set (Fin d → ℝ)}
    (hF : Bornology.IsBounded F) :
    {j : Fin d → ℤ | (meshCube d r j ∩ F).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := hF.subset_closedBall 0
  apply (Set.Finite.pi (t := fun _ : Fin d => Set.Icc ⌊-R / r⌋ ⌊R / r⌋)
    (fun _ => Set.finite_Icc _ _)).subset
  intro j hj
  obtain ⟨x, hxC, hxF⟩ := hj
  have hx := hR hxF
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  intro i
  have hxi : |x i| ≤ R := (norm_le_pi_norm x i).trans hx
  obtain ⟨h1, h2⟩ := hxC i
  have hl := (abs_le.1 hxi).1
  have hu := (abs_le.1 hxi).2
  constructor
  · have : -R / r < (j i : ℝ) + 1 := by
      rw [div_lt_iff₀ hr]; linarith
    have := (Int.floor_le (-R / r)).trans_lt this
    have : ⌊-R / r⌋ < j i + 1 := by exact_mod_cast this
    omega
  · apply Int.le_floor.2
    rw [le_div_iff₀ hr]; linarith

lemma key (d : ℕ) (μ : Measure (Fin d → ℝ)) [IsFiniteMeasure μ] (q : ℝ) (hq : 1 < q)
    (hb : Bornology.IsBounded μ.support) (hne : μ.support.Nonempty) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) :
    Real.log (cubeMomentSum d μ q r) / ((q - 1) * Real.log r) ≤
      Real.log (meshCount d μ.support r) / (-Real.log r) +
        (q * Real.log (μ.real Set.univ) / (q - 1)) / Real.log r := by
  set S := {j : Fin d → ℤ | (meshCube d r j ∩ μ.support).Nonempty} with hSdef
  have hS : S.Finite := finite_meshSet d hr hb
  set s := hS.toFinset with hsdef
  have hzero : ∀ j ∉ s, μ (meshCube d r j) = 0 := by
    intro j hj
    by_contra h
    apply hj
    rw [Set.Finite.mem_toFinset]
    exact Measure.nonempty_inter_support_of_pos (pos_iff_ne_zero.2 h)
  have hT : cubeMomentSum d μ q r = ∑ j ∈ s, (μ.real (meshCube d r j)) ^ q := by
    unfold cubeMomentSum
    apply tsum_eq_sum
    intro j hj
    simp [measureReal_def, hzero j hj, Real.zero_rpow (by linarith : q ≠ 0)]
  have hM : μ.real Set.univ = ∑ j ∈ s, μ.real (meshCube d r j) := by
    have h1 : μ Set.univ = ∑' j, μ (meshCube d r j) := by
      rw [← iUnion_meshCube d hr, measure_iUnion (disjoint_meshCube d hr)
        (measurableSet_meshCube d r)]
    have h2 : ∑' j, μ (meshCube d r j) = ∑ j ∈ s, μ (meshCube d r j) :=
      tsum_eq_sum (fun j hj => hzero j hj)
    rw [measureReal_def, h1, h2, ENNReal.toReal_sum (fun j _ => measure_ne_top μ _)]
    rfl
  have hN : (meshCount d μ.support r : ℝ) = (s.card : ℝ) := by
    unfold meshCount
    rw [Set.ncard_eq_toFinset_card _ hS]
  have hμ0 : μ ≠ 0 := Measure.nonempty_support_iff.1 hne
  have hMpos : 0 < μ.real Set.univ := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hμ0) (measure_ne_top μ _)
  have hcard : 0 < (s.card : ℝ) := by
    have : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [hM, h] at hMpos
      simp at hMpos
    exact_mod_cast this.card_pos
  have hpm := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := s)
    (f := fun j => μ.real (meshCube d r j)) hq.le (fun j _ => measureReal_nonneg)
  rw [← hM, ← hT] at hpm
  set T := cubeMomentSum d μ q r
  set M := μ.real Set.univ
  set N := (s.card : ℝ)
  have hMq : 0 < M ^ q := Real.rpow_pos_of_pos hMpos q
  have hNq : 0 < N ^ (q - 1) := Real.rpow_pos_of_pos hcard _
  have hTpos : 0 < T := by
    by_contra h
    have := mul_le_mul_of_nonneg_left (not_lt.1 h) hNq.le
    linarith
  have hlog : q * Real.log M - (q - 1) * Real.log N ≤ Real.log T := by
    have h1 : M ^ q / N ^ (q - 1) ≤ T := by
      rw [div_le_iff₀ hNq]; linarith
    have h2 := Real.log_le_log (div_pos hMq hNq) h1
    rw [Real.log_div hMq.ne' hNq.ne', Real.log_rpow hMpos, Real.log_rpow hcard] at h2
    exact h2
  have hlr : Real.log r < 0 := Real.log_neg hr hr1
  have hden : (q - 1) * Real.log r < 0 := mul_neg_of_pos_of_neg (by linarith) hlr
  rw [hN]
  calc Real.log T / ((q - 1) * Real.log r)
      ≤ (q * Real.log M - (q - 1) * Real.log N) / ((q - 1) * Real.log r) :=
        div_le_div_of_nonpos_of_le hden.le hlog
    _ = Real.log N / (-Real.log r) + (q * Real.log M / (q - 1)) / Real.log r := by
        have : q - 1 ≠ 0 := by linarith
        field_simp
        ring

end ZetaAux

theorem OMA.solution : type_of% @OMA.S_mo_216353.main := by
  intro d μ _ q D B hq hb hne hD hB
  have h0 : Tendsto (fun r => (q * Real.log (μ.real Set.univ) / (q - 1)) / Real.log r)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
  have hsum := hB.add h0
  rw [add_zero] at hsum
  apply le_of_tendsto_of_tendsto hD hsum
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with r hr
  exact ZetaAux.key d μ q hq hb hne hr.1 hr.2

