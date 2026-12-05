import OMAStatements.S_oeis_a338800

-- Uniqueness k: LPS on [x, y] and [u, v] forces a shared base, then injectivity of n-th powers finishes.
-- Nonexistence follows from k applied to the two prime representations.
theorem OMA.solution : type_of% @OMA.S_oeis_a338800.main := fun lps n _ =>
  (fun k => ⟨k, fun ⟨_, _, ⟨_, _, _, _, _⟩, _⟩ => by grind [Nat.Prime.pos]⟩)
  fun x y u v => by
    have l := lps n [x, y] [u, v]
    simp at l
    grind [Nat.pow_left_inj]
