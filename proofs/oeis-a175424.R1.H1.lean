import OMAReductions.R_oeis_a175424_R1
import Mathlib

/-!
The value `4` is attained at `n = 33`: the steps are `33 -> 3^3 = 27 -> 7^2 = 49 -> 9^4 = 6561 -> 1`,
and `33, 27, 49, 6561` all have two or more digits.
-/

namespace A175424Value

theorem s33 : OMA.S_oeis_a175424.step 33 = 27 := by
  have hd : Nat.digits 10 33 = [3, 3] := by norm_num
  unfold OMA.S_oeis_a175424.step; rw [hd]; norm_num
theorem s27 : OMA.S_oeis_a175424.step 27 = 49 := by
  have hd : Nat.digits 10 27 = [7, 2] := by norm_num
  unfold OMA.S_oeis_a175424.step; rw [hd]; norm_num
theorem s49 : OMA.S_oeis_a175424.step 49 = 6561 := by
  have hd : Nat.digits 10 49 = [9, 4] := by norm_num
  unfold OMA.S_oeis_a175424.step; rw [hd]; norm_num
theorem s6561 : OMA.S_oeis_a175424.step 6561 = 1 := by
  have hd : Nat.digits 10 6561 = [1, 6, 5, 6] := by norm_num
  unfold OMA.S_oeis_a175424.step; rw [hd]; norm_num

end A175424Value

open A175424Value in
theorem OMA.solution : OMA.R_oeis_a175424_R1.H1 := by
  change (4 : ℤ) ∈ Set.range OMA.S_oeis_a175424.a
  refine ⟨33, ?_⟩
  have h : ∃ k : ℕ, OMA.S_oeis_a175424.step^[k] 33 < 10 :=
    ⟨4, by simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      s33, s27, s49, s6561]; norm_num⟩
  unfold OMA.S_oeis_a175424.a
  rw [dif_pos h]
  have hf : Nat.find h = 4 := by
    rw [Nat.find_eq_iff]
    refine ⟨by simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply,
      id_eq, s33, s27, s49, s6561]; norm_num, ?_⟩
    intro k hk
    interval_cases k <;>
      simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
        s33, s27, s49] <;> norm_num
  rw [hf]; rfl
