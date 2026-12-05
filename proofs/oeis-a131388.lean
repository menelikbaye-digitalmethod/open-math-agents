import OMAStatements.S_oeis_a131388

open OMA.S_oeis_a131388

private theorem one_lt_target (s : State) (hs : 1 < s.current) : 1 < target s := by
  classical
  unfold target
  split
  · rename_i h
    have hm := Finset.max'_mem (down s) h
    unfold down at hm
    exact (Finset.mem_filter.mp hm).2.1
  · exact lt_of_lt_of_le hs (Nat.le_add_right _ _)

private theorem one_lt_current (k : Nat) : 1 < (trajectory 2 0 k).current := by
  induction k with
  | zero => decide
  | succ k ih => exact one_lt_target (trajectory 2 0 k) ih

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131388.main) := by
  intro h
  obtain ⟨k, hk⟩ := ((h 2 0).1.2 1).2 (Or.inr (by decide))
  change (trajectory 2 0 k).current = 1 at hk
  have hlt := one_lt_current k
  rw [hk] at hlt
  exact (Nat.lt_irrefl 1) hlt
