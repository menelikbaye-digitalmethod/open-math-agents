import OMAStatements.S_mo_294162
import Mathlib

open OMA.S_mo_294162

theorem OMA.solution : type_of% @OMA.S_mo_294162.main := by
  intro n H hp r hr
  have h00 : 0 < H 0 0 := hp.diag_pos
  have minor (i : Fin (n+2)) (hi : i ≠ 0) : H i 0 * H i 0 < H 0 0 * H i i := by
    let v : Fin (n+2) → ℝ := Pi.single i (H 0 0) - Pi.single 0 (H i 0)
    have hv : v ≠ 0 := by
      intro he
      have hv' := congrFun he i
      simp [v, Pi.single_eq_of_ne hi] at hv'
      linarith
    have hh := hp.dotProduct_mulVec_pos hv
    have hs : H 0 i = H i 0 := by
      have ht := congrFun (congrFun hp.isHermitian i) 0
      simpa using ht
    simp [v, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Matrix.mulVec_single, single_dotProduct, hs] at hh
    nlinarith
  unfold scalSym
  have row (i : Fin (n+2)) : (∑ j, r^2 * (H i 0 * H j 0 - H 0 0 * H i j) * adjSym r i j) = (if i = 0 then 0 else r^4 * (H 0 0 * H i i - H i 0 * H i 0)) := by
    rw [Finset.sum_eq_single i]
    · by_cases hi : i = 0 <;> simp [adjSym, hi] <;> ring
    · intro j hj hji
      simp [adjSym, Ne.symm hji]
    · simp
  simp_rw [row]
  apply Finset.sum_pos'
  · intro i hi
    split_ifs with h
    · rfl
    · exact mul_nonneg (by positivity) (sub_nonneg.mpr (minor i h).le)
  · let i : Fin (n+2) := ⟨1, by omega⟩
    have h : i ≠ 0 := by intro he; have he' := congrArg Fin.val he; change 1 = 0 at he'; omega
    refine ⟨i, Finset.mem_univ _, ?_⟩
    simp only [if_neg h]
    have hr4 : 0 < r^4 := by nlinarith [sq_pos_of_ne_zero (pow_ne_zero 2 hr)]
    exact mul_pos hr4 (sub_pos.mpr (minor i h))
