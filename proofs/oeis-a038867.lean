import OMAStatements.S_oeis_a038867

/-! Modulo 3, cubes equal their bases and squares have residue 0 or 1.
The original project proof was merged in PR 7403 and first shortened in PR 7840. -/

theorem OMA.solution : type_of% @OMA.S_oeis_a038867.main := by
  intro n ⟨m, hm⟩
  have residues : ∀ x y : ZMod 3, (x + 5) ^ 3 ≠ y * y + x ^ 3 := by decide
  apply residues n m
  simpa using congrArg (Nat.cast : ℕ → ZMod 3) ((Nat.sub_eq_iff_eq_add (by gcongr; omega)).1 hm)
