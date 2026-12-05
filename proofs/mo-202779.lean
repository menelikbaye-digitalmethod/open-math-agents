import OMAStatements.S_mo_202779
import Mathlib
open MeasureTheory OMA.S_mo_202779
open scoped ENNReal
 theorem OMA.solution : type_of% @OMA.S_mo_202779.main := by
  intro n hn C _ _ _ p _ hp D hD hdiam A B hA hB optA optB
  have bound (T : Fin n → Set Plane) (hT : Feasible C T) : cost p 2 T ≤ D * cost p 1 T ∧ D * cost p 1 T ≤ cost p 2 T + D^2/4 := by
    have cell (i : Fin n) := (hT.1 i)
    have localB (i : Fin n) (x : Plane) (hx : x ∈ T i) : dist x (p i) ≤ D := hdiam x (hT.2.2 ▸ Set.mem_iUnion_of_mem i hx) _ (hp i)
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have cst (i : Fin n) (r : ℝ) : IntegrableOn (fun _ : Plane => r) (T i) := by
      refine integrableOn_const ?_
      rw [(cell i).2]
      simp [one_div, show (n : ℝ≥0∞) ≠ 0 by exact_mod_cast hn.ne']
    have intg (i : Fin n) (k : ℕ) : IntegrableOn (fun x => dist x (p i)^k) (T i) := by
      apply (cst i (D^k)).mono'
      · exact (by fun_prop : Continuous (fun x : Plane => dist x (p i)^k)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem (cell i).1] with x hx
        simp only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg dist_nonneg k)]
        exact pow_le_pow_left₀ dist_nonneg (localB i x hx) k
    have aux (i : Fin n) : (∫ x in T i, dist x (p i)^2) ≤ D * (∫ x in T i, dist x (p i)^1) ∧ D * (∫ x in T i, dist x (p i)^1) ≤ (∫ x in T i, dist x (p i)^2) + (D^2/4)/(n:ℝ) := by
      have hh := Integrable.const_mul (intg i 1) D
      constructor
      · rw [← integral_const_mul]; apply setIntegral_mono_on (intg i 2) hh (cell i).1
        intro x hx; simp only [pow_one]; nlinarith [mul_nonneg (dist_nonneg (x:=x) (y:=p i)) (sub_nonneg.mpr (localB i x hx))]
      · have h := setIntegral_mono_on hh (Integrable.add (intg i 2) (cst i (D^2/4))) (cell i).1 (fun x _ => by simp only [Pi.add_apply, pow_one]; nlinarith [sq_nonneg (dist x (p i)-D/2)])
        simp only [Pi.add_apply] at h
        rw [integral_const_mul, integral_add (intg i 2) (cst i (D^2/4)), setIntegral_const, Measure.real, (cell i).2] at h
        simpa [div_eq_mul_inv, mul_comm, ENNReal.toReal_inv] using h
    unfold cost
    simp only [Finset.mul_sum]
    constructor
    · exact Finset.sum_le_sum fun i _ => (aux i).1
    · calc
        _ ≤ ∑ i : Fin n, ((∫ x in T i, dist x (p i)^2) + (D^2/4)/(n:ℝ)) := Finset.sum_le_sum fun i _ => (aux i).2
        _ = _ := by rw [Finset.sum_add_distrib]; simp; field_simp
  obtain ⟨a,b⟩ := bound A hA
  obtain ⟨c,d⟩ := bound B hB
  constructor
  · linarith [mul_le_mul_of_nonneg_left (optA B hB) hD.le]
  · apply le_of_mul_le_mul_left (a := D) _ hD
    nlinarith [optB A hA]
