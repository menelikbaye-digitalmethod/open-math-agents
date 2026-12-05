import OMAStatements.S_oeis_a288307

namespace OMA_A288307_Proof

open OMA.S_oeis_a288307 Filter

theorem step_pref (r : List Bool) :
    step (false :: false :: true :: r) = false :: false :: true :: false :: step (true :: r) := by
  simp [step]

theorem word_pref (t : ℕ) (ht : 1 ≤ t) : ∃ r, word t = false :: false :: true :: r := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨[false], rfl⟩
  | succ n _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨false :: step (true :: r), by rw [word, hr, step_pref]⟩

theorem places_pref (r : List Bool) :
    (places false 1 (false :: false :: true :: r))[0]? = some 1 := by
  simp [places]

theorem refute : ¬ (type_of% @main) := by
  rintro ⟨a, h1, h3⟩
  have hp : isPosition 1 1 := by
    unfold isPosition
    rw [eventually_atTop]
    refine ⟨1, fun t ht => ?_⟩
    obtain ⟨r, hr⟩ := word_pref t ht
    rw [hr]
    exact places_pref r
  obtain ⟨t, ht1, ht2⟩ := ((h1 1 le_rfl).and hp).exists
  have ha : a 1 = 1 := by
    have := ht1.symm.trans ht2
    simpa using this
  have := (h3 1 le_rfl).2
  rw [ha] at this
  norm_num at this

end OMA_A288307_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288307.main) := OMA_A288307_Proof.refute
