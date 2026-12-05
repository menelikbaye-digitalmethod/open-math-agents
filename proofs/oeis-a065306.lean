import OMAStatements.S_oeis_a065306

open OMA.S_oeis_a065306

theorem OMA.solution : type_of% @OMA.S_oeis_a065306.main := by
  classical
  intro goldbach
  have occurs (v : ℕ) : ∃ k, valid k ∧ value k = v := by
    obtain ⟨p, q, hp, hq, hsum⟩ := goldbach (2 * (v + 3)) (by omega) ⟨v + 3, by omega⟩
    have hp2 := hp.two_le
    have hq2 := hq.two_le
    have hpodd := hp.eq_two_or_odd
    have hqodd := hq.eq_two_or_odd
    rcases le_total q p with h | h
    · exact ⟨Nat.pair p q, by simpa [valid] using
        (show p.Prime ∧ q.Prime ∧ 2 < q ∧ q ≤ p from ⟨hp, hq, by omega, h⟩),
        by simp [value]; omega⟩
    · exact ⟨Nat.pair q p, by simpa [valid] using
        (show q.Prime ∧ p.Prime ∧ 2 < p ∧ p ≤ q from ⟨hq, hp, by omega, h⟩),
        by simp [value]; omega⟩
  let pos (v : ℕ) := Nat.find (occurs v)
  have spec (v : ℕ) : valid (pos v) ∧ value (pos v) = v := Nat.find_spec (occurs v)
  have first (v : ℕ) : firstOccurrence (pos v) := by
    refine ⟨(spec v).1, fun j hj hv he => Nat.find_min (occurs v) hj ?_⟩
    exact ⟨hv, he.trans (spec v).2⟩
  have hinf : (Set.ofPred firstOccurrence).Infinite := by
    have inj : Function.Injective pos := fun x y h =>
      (spec x).2.symm.trans ((congrArg value h).trans (spec y).2)
    exact (Set.infinite_range_of_injective inj).mono (by rintro _ ⟨v, rfl⟩; exact first v)
  have bi : Function.Bijective (fun n => value (Nat.nth firstOccurrence n)) := by
    constructor
    · intro x y h
      apply Nat.nth_injective hinf
      have hx := Nat.nth_mem_of_infinite hinf x
      have hy := Nat.nth_mem_of_infinite hinf y
      apply le_antisymm
      · exact le_of_not_gt fun hlt => hx.2 _ hlt hy.1 h.symm
      · exact le_of_not_gt fun hlt => hy.2 _ hlt hx.1 h
    · intro v
      obtain ⟨n, _, hn⟩ := Nat.exists_lt_card_nth_eq (p := firstOccurrence) (x := pos v) (first v)
      exact ⟨n, (congrArg value hn).trans (spec v).2⟩
  have perm : Function.Bijective a065306 :=
    Equiv.pnatEquivNat.symm.bijective.comp (bi.comp Equiv.pnatEquivNat.bijective)
  exact ⟨perm, Function.leftInverse_invFun perm.1, Function.rightInverse_invFun perm.2⟩
