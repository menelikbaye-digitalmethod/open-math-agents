import OMAStatements.S_mo_284966
import Mathlib
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
theorem OMA.solution : type_of% @OMA.S_mo_284966.main := by
  constructor
  · intro d N h hh Q x η hx i j
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [hx k (Finset.mem_range.mp hk)]
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    <;> ring
  · intro σ hσ
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral aemeasurable_id] at hv
    simp [integral_id_gaussianReal] at hv
    have ht := Tendsto.const_mul_atTop (sq_pos_of_pos hσ) (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    change 0 < h at hh
    have he : (fun z : ℝ => (σ * Real.sqrt h * z / h)^2) = fun z => (σ^2 * h⁻¹) * z^2 := by
      funext z
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hh.le]
      field_simp
    change σ^2 * h⁻¹ = _
    rw [he, integral_const_mul, hv, mul_one]
