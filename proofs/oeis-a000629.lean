import OMAStatements.S_oeis_a000629

/-! The binomial transform of a Stirling column is the next column, shifted one row.
Following @iakovnv and @MMexicann, use this identity to sum the triangle.
Mathlib's binomial sum rule performs Pascal's reindexing directly. -/

open Nat Finset OMA.S_oeis_a000629

private theorem column (n k : ℕ) :
    ∑ j ∈ range (n + 1), n.choose j * stirlingSecond j k = stirlingSecond (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero => simp [stirlingSecond_succ_succ]
  | succ n ih =>
    have split := sum_choose_succ_mul (fun j _ => stirlingSecond j k) n
    simp only [Nat.cast_id] at split
    rw [split, ih]
    cases k with
    | zero => simp [stirlingSecond_succ_succ]
    | succ k =>
      have shifted : (∑ j ∈ range (n + 1), n.choose j * stirlingSecond (j + 1) (k + 1)) =
          (k + 1) * stirlingSecond (n + 1) (k + 2) + stirlingSecond (n + 1) (k + 1) := by
        rw [← ih (k + 1), ← ih k, mul_sum, ← sum_add_distrib]
        apply sum_congr rfl
        intro j _
        rw [stirlingSecond_succ_succ]
        ring
      rw [shifted, stirlingSecond_succ_succ (n + 1) (k + 1)]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a000629.main := by
  intro n
  unfold necklaceCount triangleEntry orderedPartitionCount
  simp_rw [← column n, sum_mul, mul_assoc]
  rw [sum_comm, ← sum_range_reflect _ (n + 1)]
  apply sum_congr rfl
  intro i hi
  have h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, ← mul_sum, choose_symm h]
  congr 1
  symm
  apply sum_subset (range_mono (by omega))
  intro j _ hj
  rw [stirlingSecond_eq_zero_of_lt (by simp only [mem_range] at hj; omega), zero_mul]
