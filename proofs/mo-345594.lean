import OMAStatements.S_mo_345594
import Mathlib
open Filter MeasureTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_345594.main := by
  constructor
  · intro E _ _ _ T v g hg hlim
    have hd (t : ℝ) : HasDerivAt g (-T (g t)) t := by
      have h := (hasDerivAt_exp_smul_const' (-T) t).clm_apply (hasDerivAt_const t v)
      simpa [g, neg_smul, smul_neg, mul_apply_eq_comp] using h
    have hi : IntegrableOn (fun t => -T (g t)) (Ioi 0) := (T.integrable_comp hg).neg
    have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi hlim
    rw [integral_neg, T.integral_comp_comm hg] at H
    simpa [g] using congrArg Neg.neg H
  · intro a ha v
    rw [integral_mul_const]
    have h : (∫ t in Ioi (0:ℝ), Real.exp (-t * a)) = a⁻¹ := by
      simpa [neg_mul, mul_comm] using integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0
    rw [h]; field_simp [ha.ne']
