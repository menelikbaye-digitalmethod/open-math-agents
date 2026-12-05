import OMAStatements.S_mo_27738
import Mathlib

open OMA.S_mo_27738

theorem OMA.solution : type_of% @OMA.S_mo_27738.main := by
  intro n x₀ x
  rw [solve, Finset.mem_filter]
  constructor
  · exact And.right
  · intro heq
    refine ⟨?_, heq⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi : (x i)^2 ≤ ∑ j, (x j)^2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
    have hb := abs_le.mp (sq_le_sq.mp (by linarith : (x i)^2 ≤ x₀^2))
    rw [← Int.natCast_natAbs] at hb
    apply Finset.mem_image.mpr
    refine ⟨(x i + (x₀.natAbs : ℤ)).toNat, Finset.mem_range.mpr ?_, ?_⟩ <;> omega
