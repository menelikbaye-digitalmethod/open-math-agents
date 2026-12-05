import OMAStatements.S_mo_253725

open OMA.S_mo_253725

theorem OMA.solution : type_of% @OMA.S_mo_253725.main := by
  intro G _
  constructor
  · intro hn
    exact ⟨commutator G,inferInstance,hn,Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr le_rfl⟩
  · rintro ⟨N,hN,hn,hq⟩
    haveI := hN
    obtain ⟨n,he⟩ := (Subgroup.isNilpotent_iff_lowerCentralSeries N).mp hn
    apply Subgroup.isNilpotent_of_lowerCentralSeries_eq_bot (n:=n)
    exact eq_bot_iff.mpr ((Subgroup.lowerCentralSeries_mono n
      (Subgroup.Normal.quotient_commutative_iff_commutator_le.mp hq)).trans he.le)
