import OMAStatements.S_mo_433462

-- Counterexample: `u = 0` and `v = x²` on `[-1, 1]`. Both have nonnegative second
-- derivative and `0 ≤ x²`; they touch at `0` and differ at `1`.
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433462.main) := by
  intro h
  rcases h (fun _ => 0) (fun x => x ^ 2) (by fun_prop) (by fun_prop) (by simp) (by simp)
      (fun x _ => sq_nonneg x) with h | h
  · simpa using h 0
  · simpa using h 1
