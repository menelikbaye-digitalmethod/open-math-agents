import OMAStatements.S_mo_90729
import Mathlib
open OMA.S_mo_90729

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_90729.main) := by
  intro h
  let e : D := DualNumber.eps
  have he : e ^ 2 = 0 := by rw [pow_two]; exact DualNumber.eps_mul_eps
  have hp : OnCurve (0,e) := by simpa [OnCurve] using he
  have hq : OnCurve (1,0) := by simp [OnCurve]
  have hb : FiberBasis (0,e) (1,0) := by
    intro K _ _ f
    refine ⟨IsNilpotent.eq_zero ⟨2, ?_⟩, f.map_zero, ?_⟩
    · change f e ^ 2 = 0
      rw [← map_pow, he, map_zero]
    · simp
  have hn := congrArg TrivSqZeroExt.snd (h _ _ hp hq hb).1
  change (1 : ℂ) = -1 at hn
  norm_num at hn
