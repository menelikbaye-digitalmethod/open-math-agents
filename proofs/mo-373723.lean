import OMAStatements.S_mo_373723
import Mathlib

/-!
# Disproof of mo-373723 (tanh statistics do not determine a distribution)

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/373723

The function `x ↦ tanh ⟪x, z⟫` is odd, so its integral against any probability measure that is
symmetric under `x ↦ -x` vanishes, for every `z`. In dimension one the normalised Lebesgue measures
on the balls of radius 1 and 2 about the origin are both symmetric and absolutely continuous, so
all of these statistics agree (they are all zero), yet the two measures differ: the first gives
the unit ball mass 1 and the second gives it mass 1/2.
-/

namespace OMA.P373723

open MeasureTheory Metric ProbabilityTheory

/-- The integral of the odd function `x ↦ tanh ⟪x, z⟫` over a centred ball vanishes. -/
lemma setIntegral_zero (r : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin 1)) r, Real.tanh (inner ℝ x z) = 0 := by
  have hmp : MeasurePreserving (Neg.neg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      volume volume := Measure.measurePreserving_neg volume
  have key := hmp.setIntegral_preimage_emb
    (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 1))).measurableEmbedding
    (fun x => Real.tanh (inner ℝ x z)) (ball (0 : EuclideanSpace ℝ (Fin 1)) r)
  have hpre : (Neg.neg : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) ⁻¹'
      ball (0 : EuclideanSpace ℝ (Fin 1)) r = ball 0 r := by
    ext x; simp
  rw [hpre] at key
  simp only [inner_neg_left, Real.tanh_neg, integral_neg] at key
  linarith

/-- Every `tanh` statistic of the normalised Lebesgue measure on a centred ball is zero. -/
lemma integral_cond_zero (r : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
    ∫ x, Real.tanh (inner ℝ x z)
      ∂(volume[|ball (0 : EuclideanSpace ℝ (Fin 1)) r]) = 0 := by
  unfold ProbabilityTheory.cond
  rw [integral_smul_measure, setIntegral_zero, smul_zero]

lemma volume_ball_two :
    volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 2)
      = 2 * volume (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
  have h := Measure.addHaar_ball_mul (volume : Measure (EuclideanSpace ℝ (Fin 1)))
    (0 : EuclideanSpace ℝ (Fin 1)) (r := 2) two_pos.le 1
  simpa using h

end OMA.P373723

open MeasureTheory Metric ProbabilityTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373723.main) := by
  intro h
  have hpos : ∀ r : ℝ, 0 < r → volume (ball (0 : EuclideanSpace ℝ (Fin 1)) r) ≠ 0 :=
    fun r hr => (measure_ball_pos volume 0 hr).ne'
  have hfin : ∀ r : ℝ, volume (ball (0 : EuclideanSpace ℝ (Fin 1)) r) ≠ ⊤ :=
    fun r => measure_ball_lt_top.ne
  have key := h 1 (volume[|ball (0 : EuclideanSpace ℝ (Fin 1)) 1])
    (volume[|ball (0 : EuclideanSpace ℝ (Fin 1)) 2])
    (cond_isProbabilityMeasure_of_finite (hpos 1 one_pos) (hfin 1))
    (cond_isProbabilityMeasure_of_finite (hpos 2 two_pos) (hfin 2))
    cond_absolutelyContinuous cond_absolutelyContinuous
    (fun z => by rw [OMA.P373723.integral_cond_zero, OMA.P373723.integral_cond_zero])
  have h1 : (volume[|ball (0 : EuclideanSpace ℝ (Fin 1)) 1]) (ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      = (volume[|ball (0 : EuclideanSpace ℝ (Fin 1)) 2]) (ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [key]
  rw [cond_apply measurableSet_ball, cond_apply measurableSet_ball, Set.inter_self,
    ENNReal.inv_mul_cancel (hpos 1 one_pos) (hfin 1),
    Set.inter_eq_self_of_subset_right (ball_subset_ball one_le_two),
    OMA.P373723.volume_ball_two,
    ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), mul_assoc,
    ENNReal.inv_mul_cancel (hpos 1 one_pos) (hfin 1), mul_one] at h1
  have h2 := ENNReal.inv_eq_one.mp h1.symm
  norm_num at h2
