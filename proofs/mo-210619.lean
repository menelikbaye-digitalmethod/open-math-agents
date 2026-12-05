import OMAStatements.S_mo_210619

/-!
Proof of `mo-210619`: affine parametrization of the feasible line segment
`{(3/10 + t, 7/10 - 2t, t) | 0 ≤ t ≤ 7/20}`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_210619.main := by
  intro x y z
  constructor
  · rintro ⟨hx, hy, hz, h1, h2⟩
    exact ⟨z, hz, by linarith, by linarith, by linarith, rfl⟩
  · rintro ⟨t, ht0, ht1, rfl, rfl, rfl⟩
    exact ⟨by linarith, by linarith, ht0, by ring, by ring⟩
