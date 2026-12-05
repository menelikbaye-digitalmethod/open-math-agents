import OMAStatements.S_mo_278925
import Mathlib
open OMA.S_mo_278925
theorem OMA.solution : type_of% @OMA.S_mo_278925.main := by
  intro B
  let t := 10*(|B|+1)
  have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg B]
  have hp : 0 < t := by linarith
  have hq : 1/t ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
  have hqi : t⁻¹ ≤ 1 := by simpa using hq
  have hid : t*(1/t) = 1 := by field_simp
  refine ⟨t, ht, ?_, ?_, ?_, ?_, ?_⟩
  · intro s; constructor <;> dsimp [inv,coarse,R,A,J] <;> field_simp <;> ring
  · intro x
    dsimp [dot,A]
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg x.1), mul_nonneg (sub_nonneg.mpr hq) (sq_nonneg x.2), sq_nonneg (x.1+x.2), sq_nonneg x.1, sq_nonneg x.2]
  · refine ⟨(0,1),(1,0), ?_⟩; norm_num [dot,A]
  · refine ⟨(1,0),(0,1), ?_, ?_⟩ <;> norm_num [dot,A] <;> first | positivity | linarith
  · refine ⟨(3/5,4/5),(3/5,-4/5),by norm_num [dot],by norm_num [dot], ?_, ?_⟩ <;> dsimp [Q,dot,J,R,inv,A] <;> nlinarith [hid, le_abs_self B, show t = 10*(|B|+1) from rfl]
