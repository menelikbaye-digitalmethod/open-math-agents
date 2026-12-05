import OMAStatements.S_mo_449508

open OMA.S_mo_449508 MeasureTheory Set
open scoped NNReal ENNReal Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449508.main) := by
  intro hclaim
  let A : Set (E 1) := {0}
  let x : A := ⟨0, by simp [A]⟩
  haveI : Subsingleton A := inferInstanceAs (Subsingleton ↥({0} : Set (E 1)))
  let h : ℝ≥0 → ℝ≥0∞ := fun _ ↦ 1
  have hg : gaugeMeasure A h = (μH[0] : Measure A) := by
    simp [gaugeMeasure, h, Measure.hausdorffMeasure]
  have hu : (univ : Set A) = {x} := by ext y; simp [Subsingleton.elim y x]
  have hm : gaugeMeasure A h univ = 1 := by rw [hg, hu, Measure.hausdorffMeasure_zero_singleton]
  haveI : IsFiniteMeasure (gaugeMeasure A h) := ⟨by rw [hm]; exact ENNReal.one_lt_top⟩
  obtain ⟨B, hB, _, ν, hν, _, ht⟩ := hclaim 1 A h monotone_const
    (fun _ _ ↦ zero_lt_one) (fun _ ↦ continuousWithinAt_const) (hm ▸ zero_lt_one) (hm ▸ ENNReal.one_lt_top)
  have hB' : B = univ := by
    apply eq_univ_of_forall
    intro f
    apply hB
    change Integrable f.val (gaugeMeasure A h)
    have hf : f.val = fun _ ↦ f.val x := funext fun y ↦ congrArg f.val (Subsingleton.elim y x)
    rw [hf]
    exact integrable_const _
  let v : MeasFns A := ⟨fun _ ↦ 0, measurable_const⟩
  have hh := ht v
  rw [hB', preimage_univ] at hh
  exact one_ne_zero (hν.measure_univ.symm.trans hh)
