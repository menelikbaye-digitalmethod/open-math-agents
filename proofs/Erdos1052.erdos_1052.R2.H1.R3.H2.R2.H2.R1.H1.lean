import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R1.H1:
-- hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R2.H2.R1.
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1.H1 := by
  classical
  intro S T hT
  have row (q : ℕ) (hq : q ∈ S.filter (fun q => ∃ r ∈ T, r ∣ q + 1)) :
      1 ≤ ∑ r ∈ T, (q + 1).factorization r := by
    obtain ⟨r, hr, hd⟩ := (Finset.mem_filter.mp hq).2
    have hpos : 0 < (q + 1).factorization r :=
      (hT r hr).factorization_pos_of_dvd (by omega) hd
    exact (Nat.succ_le_iff.mpr hpos).trans
      (Finset.single_le_sum (fun r _ => Nat.zero_le ((q + 1).factorization r)) hr)
  calc
    (S.filter (fun q => ∃ r ∈ T, r ∣ q + 1)).card =
        ∑ q ∈ S.filter (fun q => ∃ r ∈ T, r ∣ q + 1), 1 := by simp
    _ ≤ ∑ q ∈ S.filter (fun q => ∃ r ∈ T, r ∣ q + 1),
        ∑ r ∈ T, (q + 1).factorization r := Finset.sum_le_sum row
    _ ≤ ∑ q ∈ S, ∑ r ∈ T, (q + 1).factorization r :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (by intros; exact Nat.zero_le _)
    _ = ∑ r ∈ T, ∑ q ∈ S, (q + 1).factorization r := Finset.sum_comm
