import OMAStatements.S_oeis_a267445

open OMA.S_oeis_a267445

private theorem transitions (s : ℤ → Bool) (x : ℤ) :
    step 129 s x = !step 126 s x ∧
    step 129 (fun i => !s i) x = !step 126 s x := by
  unfold step
  dsimp only
  cases s (x-1) <;> cases s x <;> cases s (x+1) <;> decide

private theorem rows : ∀ m x, state 129 (m+1) x = !state 126 (m+1) x
  | 0, x => (transitions (state 126 0) x).1
  | m+1, x => by
    change step 129 (state 129 (m+1)) x = _
    rw [show state 129 (m+1) = fun y => !state 126 (m+1) y from funext (rows m)]
    exact (transitions _ x).2

theorem OMA.solution : type_of% @OMA.S_oeis_a267445.main := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    unfold a b
    apply congrArg (Finset.sum _)
    funext i
    rw [rows]
    cases state 126 (n+1) ((i : ℤ) - ((n+1 : ℕ) : ℤ)) <;> rfl
