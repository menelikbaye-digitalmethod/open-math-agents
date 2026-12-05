import OMAStatements.S_mo_496987
import Mathlib

open OMA.S_mo_496987 MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_496987.main := by
  intro K δ hK hδ
  let r := min (δ / 2) (1 / (2*K))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hδ' : r < δ := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have hb : r ≤ 1/(2*K) := min_le_right ..
  have hk : K*r < 1 := by
    have := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hb
    linarith
  let u := fun x : ℝ => x*(x-r)
  refine ⟨r, hr, hδ', u, by dsimp [u]; fun_prop, by simp [u], by simp [u], ?_⟩
  have hd : deriv u = fun x => (x-r)+x := by
    funext x
    simpa [u] using (((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const r)).deriv)
  have hdd : deriv (deriv u) = fun _ => (2:ℝ) := by
    rw [hd]; funext x
    have hh := (((hasDerivAt_id x).sub_const r).add (hasDerivAt_id x)).deriv
    convert hh using 1 <;> norm_num
  have hp : 0 < secondNorm r u := by
    unfold secondNorm
    rw [hdd]
    simp [Real.volume_Ioo, hr.le, measureReal_def]
    <;> positivity
  simpa using mul_lt_mul_of_pos_right hk hp
