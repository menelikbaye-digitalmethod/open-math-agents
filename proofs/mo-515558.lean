import OMAStatements.S_mo_515558

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_515558

theorem OMA.solution : type_of% @OMA.S_mo_515558.main := by
  intro S V a A p
  induction p with
  | refl t => simp [reverse, first, last, Valid]
  | step l r σ c b => cases b <;> simp [reverse, first, last, Valid]
  | chain p q hp hq =>
    obtain ⟨pf, pl, pp, pv⟩ := hp
    obtain ⟨qf, ql, qq, qv⟩ := hq
    refine ⟨qf, pl, ?_, ?_⟩
    · simp [reverse, pp, qq]
    · rintro ⟨vp, vq, join⟩
      exact ⟨qv vq, pv vp, ql.trans (join.symm.trans pf.symm)⟩
