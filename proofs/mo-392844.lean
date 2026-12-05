import OMAStatements.S_mo_392844

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_392844

theorem OMA.solution : type_of% @OMA.S_mo_392844.main := by
  intro R _ _ _ _ _ _ p _ d hd H _ topPD
  constructor
  · intro X _ _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ _ q hq f
    obtain ⟨x, hx⟩ := hq (f 1)
    let g : R →L[R] X :=
      { toFun := fun r => r • x
        map_add' := fun a b => add_smul a b x
        map_smul' := fun a b => mul_smul a b x
        cont := continuous_id.smul continuous_const }
    refine ⟨g, fun r => ?_⟩
    change q (r • x) = f r
    rw [map_smul, hx, ← map_smul]
    simp
  · intro h
    haveI := h d hd.ne'
    have eq := Subsingleton.elim (topPD.symm 0) (topPD.symm 1)
    exact zero_ne_one (topPD.symm.injective eq)
