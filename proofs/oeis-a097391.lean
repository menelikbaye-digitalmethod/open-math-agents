import OMAStatements.S_oeis_a097391

open OMA.S_oeis_a097391

private def firstH : { h : Multiset (ℕ × ℕ) // admissible 4 h } :=
  ⟨{(1, 3)}, by simp [admissible]⟩

private def secondH : { h : Multiset (ℕ × ℕ) // admissible 4 h } :=
  ⟨{(3, 1)}, by simp [admissible]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a097391.main) := by
  intro h
  obtain ⟨e⟩ := h 4 (by decide)
  have hcount : solidCount 4 / 3 = 1 := by decide
  have he : e.symm firstH = e.symm secondH := by
    apply Fin.ext
    have ha := (e.symm firstH).isLt
    have hb := (e.symm secondH).isLt
    omega
  have bad := congrArg Subtype.val (e.symm.injective he)
  change ({(1, 3)} : Multiset (ℕ × ℕ)) = {(3, 1)} at bad
  simpa using bad
