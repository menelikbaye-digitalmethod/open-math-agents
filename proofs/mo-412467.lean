import OMAStatements.S_mo_412467

open Set Filter Topology

namespace Mo412467

abbrev countableCoordinates (T E : Type*) : MeasurableSpace (T → E) where
  MeasurableSet' S := ∃ I : Set T, I.Countable ∧
    ∀ ⦃x y : T → E⦄, EqOn x y I → (x ∈ S ↔ y ∈ S)
  measurableSet_empty := ⟨∅, countable_empty, by intro x y heq; rfl⟩
  measurableSet_compl := by
    rintro S ⟨I, hI, h⟩
    refine ⟨I, hI, ?_⟩
    intro x y heq
    exact not_congr (h heq)
  measurableSet_iUnion := by
    intro S hS
    choose I hI h using hS
    refine ⟨⋃ i, I i, countable_iUnion hI, ?_⟩
    intro x y heq
    simp only [mem_iUnion]
    exact exists_congr fun i => h i (heq.mono (subset_iUnion I i))

lemma countable_of_measurable {T E : Type*} [MeasurableSpace E]
    {S : Set (T → E)} (h : MeasurableSet S) :
    ∃ I : Set T, I.Countable ∧ ∀ ⦃x y : T → E⦄, EqOn x y I → (x ∈ S ↔ y ∈ S) := by
  have hle : MeasurableSpace.pi ≤ countableCoordinates T E := by
    change (⨆ t : T, MeasurableSpace.comap (fun x : T → E => x t) inferInstance) ≤ _
    refine iSup_le fun t s hs => ?_
    rcases hs with ⟨A, _, rfl⟩
    refine ⟨{t}, countable_singleton t, ?_⟩
    intro x y heq
    change x t ∈ A ↔ y t ∈ A
    rw [heq (mem_singleton t)]
  exact hle S h

noncomputable def step (t : NNReal) : ℝ := if t < 1 then 0 else 1

lemma step_right (t : NNReal) : Tendsto step (𝓝[>] t) (𝓝 (step t)) := by
  apply tendsto_const_nhds.congr'
  by_cases ht : t < 1
  · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds ht)] with s hs
    exact (if_pos ht).trans (if_pos hs).symm
  · filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
    have hst : t < s := hs
    exact (if_neg ht).trans (if_neg (not_lt.mpr ((not_lt.mp ht).trans hst.le))).symm

lemma step_left (t : NNReal) :
    Tendsto step (𝓝[<] t) (𝓝 (if t ≤ 1 then 0 else 1)) := by
  apply tendsto_const_nhds.congr'
  by_cases ht : t ≤ 1
  · filter_upwards [self_mem_nhdsWithin (s := Iio t)] with s hs
    have hst : s < t := hs
    exact (if_pos ht).trans (if_pos (hst.trans_le ht)).symm
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (lt_of_not_ge ht))] with s hs
    have hst : 1 < s := hs
    exact (if_neg ht).trans (if_neg (not_lt.mpr hst.le)).symm

lemma exists_outside {I : Set NNReal} (hI : I.Countable) : ∃ t > 1, t ∉ I := by
  by_contra! h
  have hc : ((fun t : NNReal => (t : ℝ)) '' I).Countable := hI.image _
  have hn : ¬ (Ioo (1 : ℝ) 2).Countable := by simp
  refine hn (hc.mono ?_)
  intro t ht
  let u : NNReal := ⟨t, zero_le_one.trans ht.1.le⟩
  exact ⟨u, h u ht.1, rfl⟩

end Mo412467

open OMA.S_mo_412467 Mo412467

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412467.main) := by
  classical
  intro h
  let _ : MeasurableSpace ℝ := borel ℝ
  have hf : Measurable (jumps (E := ℝ)) := h ℝ
  let S : Set (NNReal → ℝ) := {x | jumps x 1 ≠ 0}
  have hS : MeasurableSet S :=
    ((measurable_pi_apply (1 : NNReal)).comp hf)
      (isClosed_singleton (x := (0 : ℝ))).measurableSet.compl
  obtain ⟨I, hI, hcoord⟩ := countable_of_measurable hS
  obtain ⟨t, ht, htI⟩ := exists_outside hI
  let y : NNReal → ℝ := fun s => if s = t then 0 else step s
  have heq : EqOn step y I := by
    intro s hs
    have hne : s ≠ t := fun he => htI (he ▸ hs)
    change step s = if s = t then 0 else step s
    rw [if_neg hne]
  have hstep : Cadlag step := ⟨step_right, fun s _ => ⟨_, step_left s⟩⟩
  have hzero : Tendsto step (𝓝[<] (1 : NNReal)) (𝓝 0) := by simpa using step_left 1
  have : NeBot (𝓝[<] (1 : NNReal)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hleft : limUnder (𝓝[<] (1 : NNReal)) step = 0 := hzero.limUnder_eq
  have hs : step ∈ S := by
    change jumps step 1 ≠ 0
    simp [jumps, hstep, hleft, step]
  have hy : ¬ Cadlag y := by
    intro hy
    have htend : Tendsto y (𝓝[>] t) (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [self_mem_nhdsWithin (s := Ioi t)] with s hs
      have hst : t < s := hs
      simp [y, step, hst.ne', not_lt.mpr (ht.trans hst).le]
    have hn := tendsto_nhds_unique (hy.1 t) htend
    simp [y] at hn
  have hbad := (hcoord heq).mp hs
  change jumps y 1 ≠ 0 at hbad
  exact hbad (by simp [jumps, hy])
