import OMAReductions.R_oeis_a185023_R1_H2_R1
import Mathlib

open OMA.S_oeis_a185023 (f)

theorem OMA.solution : OMA.R_oeis_a185023_R1_H2_R1.H1 := by
  intro n hn _ hn₃ _ hr
  -- The two classes give f(9q + 2) = 12q + 3 and f(9q + 7) = 12q + 9.
  have hfn : f n % 3 = 0 := by
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with h | h
    · have hmod : n % 3 = 2 := by omega
      have hf : f n = 12 * (n / 9) + 3 := by
        unfold f
        rw [if_neg hn₃, if_neg (by omega : n % 3 ≠ 1)]
        omega
      rw [hf]
      omega
    · have hmod : n % 3 = 1 := by omega
      have hf : f n = 12 * (n / 9) + 9 := by
        unfold f
        rw [if_neg hn₃, if_pos hmod]
        omega
      rw [hf]
      omega
  refine ⟨2, by decide, ?_⟩
  have hbound : 4 * n + 1 < 9 * n := by omega
  simpa [Finset.sum_range_succ, hn₃, hfn] using hbound
