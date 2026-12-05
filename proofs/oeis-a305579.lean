import OMAStatements.S_oeis_a305579
import Mathlib

/-!
Original solution: @MattGaiser (PRs 91110, 91134). Shorter version: 4 is even but not good, since
row 4 1 is at most 5 (5 is allowed after 4, as 5 + 4 = 9 is not prime) while goodness forces 6.
-/

open OMA.S_oeis_a305579 in
theorem OMA.solution : type_of% @OMA.S_oeis_a305579.main := by
  refine ⟨fun k hk => by simpa [good, row, rows] using (hk.2 0).1, fun h => ?_⟩
  have : row 4 1 = 6 := by simpa using ((h (by norm_num) : good 4).2 1).2
  have h5 : allowed [4] 5 := ⟨by simp, fun s hs hn => by
    rw [List.length_singleton, Finset.range_one, hn.subset_singleton_iff] at hs
    subst hs; norm_num⟩
  have : row 4 1 ≤ 5 := Nat.sInf_le (s := {m | allowed [4] m}) h5
  omega
