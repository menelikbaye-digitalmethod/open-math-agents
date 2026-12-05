import OMAStatements.S_oeis_a375786

theorem OMA.solution : type_of% @OMA.S_oeis_a375786.main := by
  intro n hn
  classical
  constructor
  · have h : ∃ a b c, OMA.S_oeis_a375786.admissible n a b c := ⟨n, n, n, hn, le_rfl, le_rfl, by ring⟩
    obtain ⟨c, hc⟩ := Nat.find_spec (Nat.find_spec h)
    exact ⟨_, _, c, hc, fun x y z H => (Nat.find_min' h ⟨y, z, H⟩).lt_or_eq.imp id fun e => ⟨e, Nat.find_min' _ ⟨z, e ▸ H⟩⟩⟩
  rintro a b c ⟨p, q, r, s⟩ l x y z H
  have ⟨_, u, v, w⟩ := H
  obtain h | ⟨rfl, h⟩ := l x y z H
  · obtain ⟨d, rfl⟩ := Nat.le.dest h
    obtain ⟨e, rfl⟩ := Nat.le.dest u
    obtain ⟨f, rfl⟩ := Nat.le.dest v
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2*k+2 ∨ n = 2*k+1 := ⟨(n-1)/2, by omega⟩ <;>
      [have := l 2 2 (3*k^2+6*k+2); have := l 1 1 (6*k^2+6*k+1)] <;>
      have := this ⟨by omega, le_rfl, by omega, by ring⟩ <;>
      obtain _|_|_|a := a <;> obtain _|_|_|b := b <;> ring_nf at * <;> omega
  · obtain h | h := le_or_gt (y+z) (b+c) <;> nlinarith [Nat.mul_le_mul_left a h]
