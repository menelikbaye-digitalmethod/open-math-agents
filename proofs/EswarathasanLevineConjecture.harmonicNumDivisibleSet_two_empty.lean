import FormalConjectures.Wikipedia.EswarathasanLevineConjecture

-- Builds on @joshuadc11's merged valuation argument, commit d0f0dc6be6e33086756607e1ff60cc65544f8651.
theorem OMA.solution : type_of% @EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty := by
  refine Set.eq_empty_of_forall_notMem fun n ⟨hn, hd⟩ => ?_
  obtain rfl | hn := hn.eq_or_lt
  · simp at hd
  have := Nat.log_pos one_lt_two hn
  have h := padicValRat_two_harmonic n
  change Int.ofNat _ - _ = _ at h
  exact Nat.not_coprime_of_dvd_of_dvd one_lt_two (Int.natCast_dvd.1 hd)
    (dvd_of_one_le_padicValNat (by lia)) (Rat.reduced _)
