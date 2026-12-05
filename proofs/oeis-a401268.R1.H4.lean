import OMAReductions.R_oeis_a401268_R1

-- Step oeis-a401268.R1.H4: hypothesis H4 of reduction oeis-a401268.R1

/-! (<-) an infinite set has elements above any bound; (->) 5 is a lesser twin, and a finite set's maximum p would need a lesser twin q >= (7p+4)/3 > p. -/

theorem OMA.solution : OMA.R_oeis_a401268_R1.H4 := by
  constructor
  · intro h
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have h5 : OMA.S_oeis_a401268.LesserTwin 5 := ⟨by norm_num, by norm_num⟩
    obtain ⟨p, hp, hmax⟩ := Set.exists_max_image _ id hfin ⟨5, h5⟩
    have hp5 : 5 ≤ p := hmax 5 h5
    obtain ⟨q, hq, hle⟩ := h p hp (by omega)
    have hqp : q ≤ p := hmax q hq
    omega
  · intro hinf p _ _
    obtain ⟨q, hq, hgt⟩ := hinf.exists_gt ((7 * p + 4) / 3)
    exact ⟨q, hq, hgt.le⟩
