import OMAStatements.S_mo_313839
import Mathlib
open MeasureTheory Set OMA.S_mo_313839
 theorem OMA.solution : type_of% @OMA.S_mo_313839.main := by
  intro n F T C a hT hC ha hp hc hb
  refine ⟨fun t h i j => ∫ r in Ioi 0, gram F t h r i j, ?_, by intros; rfl, ?_, ?_⟩
  · intro t h
    funext i j
    simp only [gram, show t + T + h = t + h + T by ring, hp]
  · intro t h i j ht hh
    let f := fun r => gram F t h r i j
    let g := fun r : ℝ => (n : ℝ)*C^2 * Real.exp (-a*r)
    have bound (r : ℝ) (hr : 0 ≤ r) : |f r| ≤ g r := by
      calc
        _ ≤ ∑ k, |F t r i k * F (t+h) (r+h) j k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin n, C * Real.exp (-a*r) * C := by
          apply Finset.sum_le_sum; intro k _
          rw [abs_mul]; apply mul_le_mul (hb _ _ hr _ _) _ (abs_nonneg _) (by positivity)
          exact (hb _ _ (by linarith : 0 ≤ r+h) _ _).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith)))
        _ = _ := by simp [g]; ring
    have gi (s : ℝ) : IntegrableOn g (Ioi s) := (integrableOn_exp_mul_Ioi (a := -a) (by linarith) s).const_mul _
    have fi : IntegrableOn f (Ioi 0) := (gi 0).mono' (by apply Continuous.aestronglyMeasurable; dsimp [f,gram]; fun_prop (disch := assumption)) (ae_restrict_mem measurableSet_Ioi |>.mono fun r hr => by simpa [Real.norm_eq_abs] using bound r (le_of_lt hr))
    have split := setIntegral_union (Ioc_disjoint_Ioi (a := (0:ℝ)) (le_refl t)) measurableSet_Ioi (fi.mono_set Ioc_subset_Ioi_self) (fi.mono_set (Ioi_subset_Ioi ht))
    change |(∫ r in Ioi 0, f r) - ∫ r in Ioc 0 t, f r| ≤ _
    rw [Ioc_union_Ioi_eq_Ioi ht] at split
    rw [split, add_sub_cancel_left]
    calc
      _ ≤ ∫ r in Ioi t, |f r| := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := volume.restrict (Ioi t)) f
      _ ≤ ∫ r in Ioi t, g r := integral_mono_ae (fi.mono_set (Ioi_subset_Ioi ht)).abs (gi t) ((ae_restrict_mem measurableSet_Ioi).mono fun r hr => bound r (ht.trans (le_of_lt hr)))
      _ = _ := by dsimp [g]; rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -a < 0)]; field_simp; <;> ring
  · intro x t i ht
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => by rw [abs_mul, mul_right_comm]; exact mul_le_mul_of_nonneg_right (hb t t ht i k) (abs_nonneg _))
