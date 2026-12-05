import OMAStatements.S_oeis_a348032

/-!
# Disproof of oeis-a348032

We refute `OMA.S_oeis_a348032.main` at `m = 1`: `sigma 1 = 1`, so `multiperfect 1` and
`inA323653 1` hold, whereas `d = 1` witnesses `d ∣ 1 ∧ sigma d * d = 1`, contradicting
`inA348032 1`.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348032.main) := by
  intro h
  have h1 : OMA.S_oeis_a348032.inA323653 1 :=
    ⟨⟨Nat.one_pos, ⟨1, rfl⟩⟩, ⟨Nat.one_pos, ⟨1, rfl⟩⟩⟩
  exact (h 1 h1).2 ⟨1, ⟨1, rfl⟩, rfl⟩
