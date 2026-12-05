import OMAStatements.S_oeis_a113250

open OMA.S_oeis_a113250 in
theorem OMA.solution : type_of% @OMA.S_oeis_a113250.main := by
  intro m n
  suffices h : ∃ x y : ℤ, a m (2*n) = y*x + m^(2*n) ∧ a m (2*n+1) = y*y ∧
      a m (2*n+2) = (-4*y - m^2*x)*y + m^(2*n+2) ∧ a m (2*n+3) = (-4*y - m^2*x)^2 from
    let ⟨_, y, _, h, _⟩ := h; ⟨y, h⟩
  induction n with
  | zero => exact ⟨-1, 2, by norm_num [a], by norm_num [a], by norm_num [a] <;> ring,
      by norm_num [a] <;> ring⟩
  | succ n ih =>
    obtain ⟨x, y, h0, h1, h2, h3⟩ := ih
    refine ⟨y, -4*y - m^2*x, h2, h3.trans (sq _), ?_, ?_⟩
    · show a m (2*n+4) = _
      rw [a, h0, h1, h3]
      ring
    · show a m (2*n+5) = _
      rw [a, a, h0, h1, h2, h3]
      ring
