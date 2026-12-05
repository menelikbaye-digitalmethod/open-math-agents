import OMAStatements.S_mo_345084
import Mathlib
open MeasureTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_345084.main := by
  intro X G _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ μ _ _ _ v _ _ _ x hp D hD hv
  let B := Metric.closedBall x 1
  let A := (fun g : G => g • x) ⁻¹' D
  let C := (fun g : G => g • x) ⁻¹' B
  have hB : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hC : μ C < ⊤ := (hp B (isCompact_closedBall x 1)).measure_lt_top
  let S : Set (G × X) := {p | p.2 ∈ B ∧ p.1 • p.2 ∈ D}
  let T : Set (G × X) := {p | p.1⁻¹ • p.2 ∈ B ∧ p.2 ∈ D}
  have hS : MeasurableSet S := (hB.preimage measurable_snd).inter (hD.measurableSet.preimage (continuous_fst.smul continuous_snd).measurable)
  have hT : MeasurableSet T := (hB.preimage (continuous_fst.inv.smul continuous_snd).measurable).inter (hD.measurableSet.preimage measurable_snd)
  have eqv : (μ.prod v) S = (μ.prod v) T := by
    rw [Measure.prod_apply hS, Measure.prod_apply hT]
    apply lintegral_congr
    intro g
    rw [← measure_preimage_smul v g (Prod.mk g ⁻¹' T)]
    congr 1
    ext y
    simp [S,T]
  have eS (y : X) : μ ((fun g : G => (g,y)) ⁻¹' S) = B.indicator (fun _ => μ A) y := by
    classical
    by_cases hy : y ∈ B
    · obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq G x y
      rw [indicator_of_mem hy, ← measure_preimage_mul_right μ k A]
      congr 1
      ext g
      simp [S,A,hy,mul_smul]
    · simp [S,hy]
  have eT (y : X) : μ ((fun g : G => (g,y)) ⁻¹' T) = D.indicator (fun _ => μ C) y := by
    classical
    by_cases hy : y ∈ D
    · obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq G x y
      rw [indicator_of_mem hy, ← measure_preimage_smul μ k⁻¹ C]
      congr 1
      ext g
      change (g⁻¹ • (k • x) ∈ B ∧ k • x ∈ D) ↔ (k⁻¹ * g) • x ∈ B
      simp only [hy,and_true,B,Metric.mem_closedBall,mul_smul]
      rw [← dist_smul g (g⁻¹ • (k • x)) x, ← dist_smul k (k⁻¹ • (g • x)) x]
      simp [dist_comm]
    · simp [T,hy]
  rw [Measure.prod_apply_symm hS, Measure.prod_apply_symm hT] at eqv
  simp_rw [eS,eT] at eqv
  rw [lintegral_indicator hB, lintegral_indicator hD.measurableSet] at eqv
  simp only [lintegral_const,Measure.restrict_apply_univ] at eqv
  have pos : v B ≠ 0 := (lt_of_lt_of_le (Metric.isOpen_ball.measure_pos v (Metric.nonempty_ball.mpr (by norm_num : (0:ℝ)<1))) (measure_mono (Metric.ball_subset_closedBall : Metric.ball x 1 ⊆ B))).ne'
  change μ A < ⊤
  by_contra! hh
  rw [top_le_iff.mp hh, ENNReal.top_mul pos] at eqv
  exact (ENNReal.mul_lt_top hC hv).ne eqv.symm
