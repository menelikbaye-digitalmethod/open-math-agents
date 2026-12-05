import OMAStatements.S_mo_251276
import Mathlib

/-!
# MO 251276: `∑ 1/n^2 = π^2/6` and `∑ 1/(n^2 + n) = 1`

The first sum is Mathlib's `hasSum_zeta_two`, shifted to start at `n = 1` (the `n = 0` term is
`1/0 = 0`). For the second, the partial sums telescope:
`∑_{k < N} 1/((k+1)^2 + (k+1)) = 1 - 1/(N+1)`, which tends to `1`; the terms are nonnegative.
-/

namespace OMA.P251276

open Filter Topology

lemma partial_sum (N : ℕ) :
    ∑ i ∈ Finset.range N, 1 / (((i : ℝ) + 1) ^ 2 + ((i : ℝ) + 1)) = 1 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    field_simp
    ring

theorem main' : HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) ^ 2)) (Real.pi ^ 2 / 6) ∧
    HasSum (fun k : ℕ => 1 / (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1))) 1 := by
  refine ⟨?_, ?_⟩
  · have h := (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
    simpa using h
  · rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
    simp_rw [partial_sum]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat

end OMA.P251276

theorem OMA.solution : type_of% @OMA.S_mo_251276.main := OMA.P251276.main'
