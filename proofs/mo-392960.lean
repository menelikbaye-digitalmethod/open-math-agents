import OMAStatements.S_mo_392960
import Mathlib
open MeasureTheory Set Filter Topology OMA.S_mo_392960
open scoped ENNReal
private theorem dens : DensityClaim := by
  intro d hd s F hF hfin ε hε
  let E := EuclideanSpace ℝ (Fin d)
  let w := fun (t : ℝ) (x : E) => ENNReal.ofReal ((1+‖x‖^2)^t)
  let μ := volume.withDensity (fun x => w s x * ‖F x‖ₑ^2)
  have ht : μ univ < ⊤ := by simpa [μ, withDensity_apply, mass, w] using hfin
  let _ : IsFiniteMeasure μ := ⟨ht⟩
  let B := fun n : ℕ => Metric.closedBall (0 : E) (n:ℝ)
  have hb (n : ℕ) : MeasurableSet (B n) := measurableSet_closedBall
  have hl := tendsto_measure_iInter_atTop (μ := μ) (s := fun n => (B n)ᶜ) (fun n => (hb n).compl.nullMeasurableSet) (fun _ _ hij => compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by exact_mod_cast hij))) ⟨0, measure_ne_top _ _⟩
  have he : (⋂ n, (B n)ᶜ) = ∅ := by rw [← compl_iUnion, show (⋃ n, B n) = univ from Metric.iUnion_closedBall_nat _, compl_univ]
  rw [he, measure_empty] at hl
  obtain ⟨n, hn⟩ := (hl.eventually_lt_const hε).exists
  refine ⟨(B n).indicator F, hF.indicator (hb n), ?_, ?_⟩
  · intro t
    let C := (1+(n:ℝ)^2)^|t-s|
    have hC : 0 ≤ C := by dsimp [C]; positivity
    apply lt_of_le_of_lt _ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := C)) hfin)
    unfold mass
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro x
    dsimp only
    by_cases hx : x ∈ B n
    · rw [indicator_of_mem hx, ← mul_assoc]
      apply mul_le_mul_left
      rw [← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      have hx' : ‖x‖ ≤ (n:ℝ) := by simpa [B, Metric.mem_closedBall] using hx
      have ha : 1 ≤ 1+‖x‖^2 := by nlinarith [sq_nonneg ‖x‖]
      have h1 := Real.rpow_le_rpow_of_exponent_le ha (le_abs_self (t-s))
      have h2 : (1+‖x‖^2)^|t-s| ≤ C := Real.rpow_le_rpow (by linarith) (by nlinarith [mul_self_le_mul_self (norm_nonneg x) hx']) (abs_nonneg _)
      conv_lhs => rw [show t = (t-s)+s by ring, Real.rpow_add (by linarith)]
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
    · simp [indicator_of_notMem hx]
  · apply lt_of_eq_of_lt _ hn
    change _ = μ (B n)ᶜ
    rw [show μ (B n)ᶜ = _ from withDensity_apply _ (hb n).compl, ← lintegral_indicator (hb n).compl]
    unfold mass
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ B n <;> simp [hx, w]
private theorem bad : ¬ Estimate := by
  intro H
  let φ : ContDiffBump (0 : ℝ) := ⟨1,3/2,by norm_num,by norm_num⟩
  obtain ⟨c,hc,h⟩ := H φ rfl (by norm_num [φ]) 0
  let A := Icc (3/4 : ℝ) 1
  let F := A.indicator (fun _ => (1:ℂ))
  have hm : mass 0 F = volume A := by
    unfold mass
    have he : (fun x => ENNReal.ofReal ((1+‖x‖^2)^(0:ℝ)) * ‖F x‖ₑ^2) = A.indicator (fun _ => (1:ENNReal)) := by funext x; by_cases hx : x ∈ A <;> simp [F,hx]
    rw [he, lintegral_indicator measurableSet_Icc]; simp [A]
  have hlow (x : ℝ) (hx : x ∈ A) : low φ 0 x = 1 := by
    simp only [low,zpow_zero,div_one]; apply φ.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)]; exact hx.2
  have hprev (x : ℝ) (hx : x ∈ A) : low φ (-1) x = 0 := by
    apply φ.zero_of_le_dist
    change 3/2 ≤ dist (x/(2:ℝ)^(-1:ℤ)) 0
    rw [Real.dist_eq, sub_zero]; norm_num; exact le_abs_self _ |>.trans' (by linarith [hx.1])
  have hr : mass 0 (fun x => (1 - (low φ 0 x : ℂ)) * F x) = 0 := by
    unfold mass; convert lintegral_zero using 1; congr 1; funext x; by_cases hx : x ∈ A <;> simp [F,hx,hlow]
  have hb : band φ 0 F = F := by funext x; by_cases hx : x ∈ A <;> simp [band,F,hx,hlow,hprev]
  have hh := (h 0 F (aestronglyMeasurable_const.indicator measurableSet_Icc) (by rw [hm,Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).2
  simp only [mul_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul, hr] at hh
  have hh' := (ENNReal.le_tsum (f := fun n : ℕ => mass 0 (band φ (0+n) F)) 0).trans hh
  norm_num [hb,hm,A,Real.volume_Icc] at hh'
theorem OMA.solution : type_of% @OMA.S_mo_392960.main := ⟨dens,bad⟩
