import OMAStatements.S_mo_182955

open MeasureTheory ProbabilityTheory OMA.S_mo_182955
open scoped ENNReal

private def configs (k : ℕ) (r : ℝ) (D : Set Plane) : Set (Fin k → Plane) :=
  {x | (∀ i, x i ∈ D) ∧ (∀ i j, i < j → 2*r ≤ dist (x i) (x j))}

private theorem configs_measurable {k : ℕ} {r : ℝ} {D : Set Plane} (hD : MeasurableSet D) :
    MeasurableSet (configs k r D) := by
  simp only [configs, Set.setOf_and, Set.setOf_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => (measurable_pi_apply i) hD) ?_
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_le measurable_const
      ((measurable_pi_apply i).dist (measurable_pi_apply j))

private theorem cons_mem {k : ℕ} (x : Plane) (v : Fin k → Plane) (r : ℝ) (D : Set Plane) :
    Fin.cons (α := fun _ => Plane) x v ∈ configs (k+1) r D ↔
      x ∈ D ∧ v ∈ configs k r (D \ Metric.ball x (2*r)) := by
  change ((∀ i, Fin.cons (α := fun _ => Plane) x v i ∈ D) ∧ _) ↔ _
  constructor
  · rintro ⟨hd, hsep⟩
    refine ⟨hd 0, fun i => ⟨hd i.succ, ?_⟩, fun i j hij => ?_⟩
    · have hi := hsep 0 i.succ (Fin.succ_pos _)
      simpa only [Fin.cons_zero, Fin.cons_succ, Metric.mem_ball, not_lt, dist_comm] using hi
    · exact hsep i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
  · rintro ⟨hx, hv, hh⟩
    constructor
    · exact Fin.forall_fin_succ.mpr ⟨hx, fun i => (hv i).1⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · intro j
        refine Fin.cases (by simp) (fun j _ => ?_) j
        simpa only [Fin.cons_zero, Fin.cons_succ, Metric.mem_ball, not_lt, dist_comm] using (hv j).2
      · intro j
        refine Fin.cases (by simp) (fun j hij => ?_) j
        exact hh i j (Fin.succ_lt_succ_iff.mp hij)

private theorem compute (μ : Measure Plane) [IsProbabilityMeasure μ] (r : ℝ)
    (k : ℕ) (D : Set Plane) (hD : MeasurableSet D) :
    (Measure.pi fun _ : Fin k => μ) (configs k r D) = insertion μ r k D := by
  classical
  induction k generalizing D with
  | zero =>
    simp [configs, insertion]
  | succ k ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Plane) 0
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => μ) 0).symm
    have hC := configs_measurable (k := k+1) (r := r) hD
    rw [← hp.measure_preimage hC.nullMeasurableSet]
    rw [Measure.prod_apply (hp.measurable hC)]
    rw [insertion, ← lintegral_indicator hD]
    apply lintegral_congr
    intro x
    have section_eq :
        Prod.mk x ⁻¹' (e.symm ⁻¹' configs (k+1) r D) =
          if x ∈ D then configs k r (D \ Metric.ball x (2*r)) else ∅ := by
      ext v
      change e.symm (x,v) ∈ configs (k+1) r D ↔ _
      have hv : e.symm (x,v) = Fin.cons (α := fun _ => Plane) x v := by
        simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero]
      rw [hv, cons_mem]
      by_cases hx : x ∈ D <;> simp [hx]
    change (Measure.pi fun _ : Fin k => μ) (Prod.mk x ⁻¹' (e.symm ⁻¹' _)) = _
    rw [section_eq]
    by_cases hx : x ∈ D
    · simp [hx, ih _ (hD.diff Metric.isOpen_ball.measurableSet)]
    · simp [hx]

theorem OMA.solution : type_of% @OMA.S_mo_182955.main := by
  intro S _ hpos hfin k r _
  let μ := ProbabilityTheory.cond volume S
  letI : IsProbabilityMeasure μ := cond_isProbabilityMeasure_of_finite hpos hfin
  simpa [configs] using compute μ r k Set.univ MeasurableSet.univ
