import OMAStatements.S_mo_435850

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_435850.main) := by
  intro h
  obtain ⟨M, r, _, ⟨i, hi⟩, hf⟩ :=
    h 2 ![1, 0] (fun i => (i % 2 : ℕ)) (by decide) (Or.inl rfl)
      (fun i => by simp [Fin.sum_univ_two, Nat.add_mod]) 3 (by decide)
  have hj : Int.ModEq (M : ℤ) ((i + 2) % 2 : ℕ) r := by simpa [Nat.add_mod] using hi
  have e := hf i (i + 2) hi hj
  unfold Nat.ModEq at e
  omega
