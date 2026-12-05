import OMAStatements.S_oeis_a288602

namespace OMA_A288602_Proof

open OMA.S_oeis_a288602 Filter

theorem step_pref (r : List Bool) :
    step (false :: true :: false :: false :: true :: r) =
      false :: true :: false :: false :: true :: false :: step (true :: r) := by
  simp [step]

theorem word_pref (t : ℕ) (ht : 2 ≤ t) :
    ∃ r, word t = false :: true :: false :: false :: true :: r := by
  induction t, ht using Nat.le_induction with
  | base => exact ⟨[true], rfl⟩
  | succ n _ ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨false :: step (true :: r), by rw [word, hr, step_pref]⟩

theorem places_pref (r : List Bool) :
    (places true 1 (false :: true :: false :: false :: true :: r))[1]? = some 5 := by
  simp [places]

theorem refute : ¬ (type_of% @main) := by
  rintro ⟨a, h1, -, h3⟩
  have hp : isPosition 2 5 := by
    unfold isPosition
    rw [eventually_atTop]
    refine ⟨2, fun t ht => ?_⟩
    obtain ⟨r, hr⟩ := word_pref t ht
    rw [hr]
    exact places_pref r
  obtain ⟨t, ht1, ht2⟩ := ((h1 2 (by norm_num)).and hp).exists
  have ha : a 2 = 5 := by
    have := ht1.symm.trans ht2
    simpa using this
  have := (h3 2 (by norm_num)).1
  rw [ha] at this
  norm_num at this

end OMA_A288602_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288602.main) := OMA_A288602_Proof.refute
