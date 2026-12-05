import OMAStatements.S_arxiv_1908_08481
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_08481.main := by
  intro S _ rev s π ω _ _ hs _ _ _ _ _ _ _ hbalance hunbiased a b hab
  induction hab with
  | rel x y h =>
    by_cases hxy : x = y
    · subst hxy; rfl
    have hb := hbalance x y hxy
    rw [hunbiased x y] at hb
    have hw : 0 < ω y (rev x) := by
      rcases h with h | h
      · rwa [hunbiased x y] at h
      · exact h
    have hsx : 0 < s (rev x) := (hs _).1
    have hsy : 0 < s (rev y) := (hs _).1
    rw [div_eq_div_iff hsx.ne' hsy.ne']
    exact mul_left_cancel₀ hw.ne' (by linear_combination hb)
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
