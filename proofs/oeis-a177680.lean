import OMAStatements.S_oeis_a177680

-- Shorter proof: @midnitefox.
theorem OMA.solution : type_of% @OMA.S_oeis_a177680.main := by
  rintro n ⟨⟨p, hp, hp2, hpe⟩, q, hq, hq2, hqe⟩ hn
  have := hp.eq_one_or_self_of_dvd 5
  have := hp2.eq_one_or_self_of_dvd 5
  have := hq.eq_one_or_self_of_dvd 5
  have := hq2.eq_one_or_self_of_dvd 5
  grind
