import OMAStatements.S_mo_253840
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_253840.main := by
  intro k alpha y ha hy
  have hS : (k:ℝ) ≤ ∑ i : Fin k, y i := by
    have := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hy i)
    simpa using this
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hp : 0 < 1 + ∑ i : Fin k, y i := by linarith
  have ht : 0 < 1 / (1 + ∑ i : Fin k, y i) := by positivity
  have hle : 1 / (1 + ∑ i : Fin k, y i) ≤ 1 / (1 + (k:ℝ)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hb : (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) ≤ (1 / (1 + (k:ℝ))) ^ (alpha / 2) :=
    Real.rpow_le_rpow ht.le hle (by linarith)
  have hb0 : 0 ≤ (1 / (1 + ∑ i : Fin k, y i)) ^ (alpha / 2) := Real.rpow_nonneg ht.le _
  unfold OMA.S_mo_253840.f OMA.S_mo_253840.lower
  constructor
  · apply one_div_le_one_div_of_le
    · positivity
    · exact pow_le_pow_left₀ (by linarith) (by linarith) _
  · rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith)
