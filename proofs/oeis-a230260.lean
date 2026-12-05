import OMAStatements.S_oeis_a230260

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a230260.main) := by
  intro h
  obtain ⟨p,q,P,Q,e,O⟩ := h 151 (by simp)
  obtain rfl : q = 302-p := by omega
  let f n := (Nat.digits 2 n).sum
  exact (by decide +kernel : ∀ j<303, j.Prime → (302-j).Prime →
    ¬ Odd (f j + f (302-j))) p (by omega) P Q O
