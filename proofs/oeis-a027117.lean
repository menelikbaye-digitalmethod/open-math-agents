import OMAStatements.S_oeis_a027117

open OMA.S_oeis_a027117

theorem S (h : k + 2 ≤ 2 * n) :
    T (n + 1) (k + 3) = T n k + T n (k + 1) + T n (k + 2) := by
  rw [T, if_pos]; omega

theorem L (h : k ≤ n + 2) : T (n + 2) k = T (n + 1) k := by
  induction n generalizing k <;> rcases k with _ | _ | _ | j <;> first | rfl | omega | simp (disch := omega) [S, *]

theorem OMA.solution : type_of% @OMA.S_oeis_a027117.main := fun n hn => by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp (disch := omega) [a, S, L]
  ring
