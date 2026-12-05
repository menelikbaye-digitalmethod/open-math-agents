import OMAStatements.S_oeis_a274121

open OMA.S_oeis_a274121

theorem OMA.solution : type_of% @OMA.S_oeis_a274121.main := by
  intro hp k hk
  let d (j : ℕ) := 2*(j+1)
  have hd (j : ℕ) : (Set.ofPred (fun i => gap i = d j)).Infinite :=
    hp (d j) (by dsimp [d]; omega) ⟨j+1, by dsimp [d]; omega⟩
  let pos (j : ℕ) := Nat.nth (fun i => gap i = d j) (k-1)
  have hgap (j : ℕ) : gap (pos j) = d j := Nat.nth_mem_of_infinite (hd j) _
  have inj : Function.Injective pos := by
    intro i j e
    have h : d i = d j := (hgap i).symm.trans ((congrArg gap e).trans (hgap j))
    dsimp [d] at h
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro i ⟨j, rfl⟩
  change Nat.count (fun t => gap t = gap (pos j)) (pos j+1) = k
  rw [hgap]
  exact (Nat.count_nth_succ_of_infinite (hd j) (k-1)).trans (by omega)
