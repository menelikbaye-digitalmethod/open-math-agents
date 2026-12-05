import OMAStatements.S_oeis_a262231

open OMA.S_oeis_a262231

theorem sp (hq : Nat.Prime q) : selected (q - 1) ∨ selected q :=
  (em _).imp_right fun h => (selected.eq_1 q).mpr ⟨hq.two_le, fun k _ hs hd => by
    obtain _ | rfl := hq.eq_one_or_self_of_dvd _ hd
    · have := ((selected.eq_1 k).mp hs).1; omega
    · exact h hs⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a262231.main := fun hT N => by
  obtain ⟨p, hp, hpp, hp2⟩ := hT (N + 4)
  rcases sp hpp with hs | hs <;> exact ⟨_, _, by omega, by omega, by omega, hs, (sp hp2).resolve_left fun h => ((selected.eq_1 _).mp h).2 2 (by omega) ((sp Nat.prime_two).resolve_left fun h => Nat.lt_irrefl 1 ((selected.eq_1 1).mp h).1) (by
    have := hpp.eq_one_or_self_of_dvd 3; have := hp2.eq_one_or_self_of_dvd 3; omega)⟩
