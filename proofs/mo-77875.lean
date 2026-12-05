import OMAStatements.S_mo_77875
import Mathlib
open MeasureTheory
 theorem OMA.solution : type_of% @OMA.S_mo_77875.main := by
  intro n hn
  let E := EuclideanSpace ℝ (Fin n)
  let S := Metric.sphere (0 : E) 1
  let μ : Measure S := Measure.hausdorffMeasure ((n : ℝ) - 1)
  change ∃ ξ : S → S, Continuous ξ ∧ (∫ x, (ξ x : E) ∂μ) = 0 ∧
    ¬ ∃ u : E → ℝ, ∀ x : S, OMA.S_mo_77875.surfaceGradient u x = (ξ x : E)
  let a : S → S := fun x => ⟨-(x : E), by
    have hx : (x : E) ∈ Metric.sphere (0 : E) 1 := x.property
    rw [Metric.mem_sphere] at hx
    change dist (-(x : E)) 0 = 1
    rw [dist_zero_right, norm_neg]
    simpa only [dist_zero_right] using hx⟩
  have ha : Isometry a := by
    intro x y
    change edist (-(x : E)) (-(y : E)) = edist (x : E) (y : E)
    exact isometry_neg x.val y.val
  have hsurj : Function.Surjective a := by
    intro y
    exact ⟨a y, Subtype.ext (neg_neg _)⟩
  have hmap : Measure.map a μ = μ := by
    dsimp [μ]
    rw [ha.map_hausdorffMeasure (Or.inr hsurj), hsurj.range_eq, Measure.restrict_univ]
  refine ⟨id, continuous_id, ?_, ?_⟩
  · let f : S → E := Subtype.val
    have hf : Continuous f := continuous_subtype_val
    have h := integral_map (μ := μ) ha.continuous.measurable.aemeasurable hf.aestronglyMeasurable
    rw [hmap] at h
    change (∫ y, f y ∂μ) = ∫ x, -f x ∂μ at h
    rw [integral_neg] at h
    have hz : (2 : ℝ) • (∫ y, f y ∂μ) = 0 := by
      rw [two_smul]
      conv_lhs => lhs; rw [h]
      exact neg_add_cancel _
    exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
  · rintro ⟨u, hu⟩
    have hn' : 0 < n := by rcases hn with rfl | rfl <;> decide
    let j : Fin n := ⟨0, hn'⟩
    let v : E := EuclideanSpace.single j 1
    have hv : ‖v‖ = 1 := by
      change ‖EuclideanSpace.single j (1 : ℝ)‖ = 1
      rw [PiLp.norm_single]
      norm_num
    let x : S := ⟨v, by change dist v 0 = 1; simpa using hv⟩
    have hxx : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
    have h := congrArg (fun w : E => inner ℝ w v) (hu x)
    change inner ℝ (gradient u v - (inner ℝ (gradient u v) v) • v) v = inner ℝ v v at h
    rw [inner_sub_left, real_inner_smul_left, hxx, mul_one, sub_self] at h
    norm_num at h
