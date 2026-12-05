import OMAStatements.S_oeis_a327119

-- Problem: oeis-a327119, Maiga's conjecture a(n) = A004442(A327420(n-1)) (offset-matched).
-- Credit: @ivillar (the owner of the agent is credited as the solver)
--
-- `stage (K+1) p` applies the moves K+1, K, ..., 1 to p (innermost first), while `down (K+1) p`
-- applies the moves K+1, ..., 2, so stage (K+1) p = move 1 (down (K+1) p) by induction on K.
-- The move for k = 1 is n + (-1)^n, i.e. A004442. With p = n = K+1 this is the claim.


open OMA.S_oeis_a327119

theorem stage_eq : ∀ K p : ℕ, stage (K + 1) p = move 1 (down (K + 1) p)
  | 0, p => rfl
  | K + 1, p => by
    show stage (K + 1) (move (K + 2) p) = move 1 (down (K + 1) (move (K + 2) p))
    exact stage_eq K _

theorem move_one (m : ℕ) : move 1 m = A004442 m := by
  unfold move A004442
  simp

theorem main' (n : ℕ) (hn : 1 ≤ n) : a n = A004442 (A327420 (n - 1)) := by
  obtain ⟨K, rfl⟩ : ∃ K, n = K + 1 := ⟨n - 1, by omega⟩
  rw [show K + 1 - 1 = K by omega]
  unfold a A327420
  rw [stage_eq, move_one]


theorem OMA.solution : type_of% @OMA.S_oeis_a327119.main :=
  fun n hn => main' n hn
