import OMAStatements.S_oeis_a377117

open OMA.S_oeis_a377117 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a377117.main) := by
  intro h
  have t (n k) (e : Nat.count (fun n => 3 ∣ a n) n = k) (p : 3 ∣ a n) :
      Nat.nth (fun n => 3 ∣ a n) k = n := e ▸ Nat.nth_count p
  have e := h.2 3 [1,2,8,9,4] (by simp [reportedPeriods]) 2
  simpa [gap, t 5 2 (by decide) (by decide), t 6 3 (by decide) (by decide)] using e
