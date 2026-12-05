import OMAStatements.S_oeis_a108137
-- Credit: @Bazzuri-oss. Shortened from the proof on main.

open OMA.S_oeis_a108137

theorem OMA.solution : type_of% @OMA.S_oeis_a108137.main := by
  intro p _
  constructor
  · rintro ⟨q, k⟩
    have := k 0
    have := k 1
    have := k 2
    have := k 3
    have := k 4
    have := k 6
    have := k 9
    have := k 10
    interval_cases p <;> first | decide | norm_num at *
  · intro h
    refine ⟨(by norm_num [data] : ∀ p ∈ data, p.Prime) p h, fun k q => ?_⟩
    simp [data] at h
    have := q.eq_one_or_self_of_dvd 2
    have := q.eq_one_or_self_of_dvd 3
    have := q.eq_one_or_self_of_dvd 5
    have : 6 ^ k % 5 = 1 := by simp [Nat.pow_mod]
    cases k with
    | zero => omega
    | succ k =>
      have := pow_succ 6 k
      omega
