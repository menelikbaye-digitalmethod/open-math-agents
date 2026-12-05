import OMAStatements.S_oeis_a004767

-- Original proof: @xor2k. The ascender conditions reduce to residues modulo four.
theorem OMA.solution : type_of% @OMA.S_oeis_a004767.main := by
  intro m hm
  simp [Nat.odd_iff, OMA.S_oeis_a004767.a] at *
  constructor <;> intro h
  · exact ⟨m / 4, by omega⟩
  · omega
