import OMAStatements.S_oeis_a095116

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a095116 Nat Nat.Prime in
theorem OMA.solution : type_of% @OMA.S_oeis_a095116.main := by
  have H : ∀ x, π (x + 1) = π x + if (x + 1).Prime then 1 else 0 := fun _ => count_succ _ _
  have L : ∀ x y, x ≤ y → π y ≤ π x + (y - x) := fun x => Nat.le_induction (by simp) fun y _ _ => by
    have := H y
    grind
  have P : π 0 = 0 ∧ π 1 = 0 ∧ π 3 = 2 ∧ π 4 = 2 := by decide
  intro n _
  have A := (antitone_const_tsub (c := n)).comp_monotone monotone_primeCounting
  have Q : ∀ i, b n (2 * i + 2) ≤ b n (2 * i) := Nat.rec (Nat.sub_le _ _) fun _ h => A (A h)
  obtain ⟨M, h⟩ := WellFounded.not_rel_apply_succ (r := (· < ·)) fun i => b n (2 * i)
  have h := (Q M).antisymm (not_lt.1 h)
  have T : ∀ k j, b n (j + k) = b n j → ∀ i, j ≤ i → b n (i + k) = b n i := fun k j h =>
    Nat.le_induction h fun i _ t => by
      rw [add_right_comm]
      exact congrArg (n - π ·) t
  have K : ∀ x y, y = n - π x → x = n - π y → x ≠ y → n = 3 ∨ ∃ m, 1 ≤ m ∧ n = a m := by
    intro x y u v g
    wlog h : x < y generalizing x y
    · exact this y x v u g.symm (by omega)
    have c := H x
    by_cases h' : x + 2 ≤ y
    · obtain ⟨rfl, rfl⟩ : x = 1 ∧ y = 3 := by
        have d := H (x + 1)
        have := L (x + 1 + 1) y h'
        have := (le_or_gt 4 y).imp_left (L 4 y)
        split_ifs at c d with p q <;> try omega
        have := p.two_le
        rcases p.eq_two_or_odd with h | h <;> rcases q.eq_two_or_odd with h | h <;> omega
      exact .inl (by omega)
    · obtain rfl : y = x + 1 := by omega
      have : nth Nat.Prime (π x) = x + 1 :=
        nth_count (count_lt_count_succ_iff.1 (by omega : π x < π (x + 1)))
      exact .inr ⟨π x + 1, by omega, by rw [a, Nat.add_sub_cancel, this]; omega⟩
  refine ⟨⟨_, T 2 _ h⟩, fun c => K _ _ rfl h.symm fun g => c ⟨_, T 1 _ g.symm⟩, ?_⟩
  rintro h ⟨J, j⟩
  have e : n - π (b n J) = b n J := j J le_rfl
  rcases h with rfl | ⟨m, s, r⟩
  · have O : ∀ i, b 3 i = 3 ∨ b 3 i = 1 :=
      Nat.rec (.inl rfl) fun _ h => by rcases h with h | h <;> simp [b, h, P]
    rcases O J with h | h <;> simp [h, P] at e
  · have : m - 1 < π (b n J) ↔ nth Nat.Prime (m - 1) < _ + 1 :=
      lt_nth_iff_count_lt infinite_setOfPred_prime
    have := L 0 _ (zero_le (b n J))
    rw [a] at r
    omega
