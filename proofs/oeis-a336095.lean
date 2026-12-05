import OMAStatements.S_oeis_a336095
/-! Legendre gives unit steps of f, hence unit steps of a and a n ≥ n/2; a discrete IVT finishes. -/
open OMA.S_oeis_a336095 in
theorem OMA.solution : type_of% @OMA.S_oeis_a336095.main := by
  intro L m hm
  have p n : 0 < f n := Nat.sqrt_pos.2 (Nat.prime_nth_prime _).pos
  have s n : f (n + 1) = f n ∨ f (n + 1) = f n + 1 := by
    obtain _ | n := n
    · exact .inl rfl
    suffices f (n + 1) ≤ f (n + 1 + 1) ∧ f (n + 1 + 1) ≤ f (n + 1) + 1 by omega
    refine ⟨Nat.sqrt_le_sqrt (Nat.nth_monotone Nat.infinite_setOfPred_prime n.le_succ), not_lt.1 fun k => ?_⟩
    obtain ⟨q, hq, u, v⟩ := L _ (f (n + 1)).succ_pos
    exact ((Nat.lt_succ_sqrt' _).trans u).not_ge (Nat.le_nth_of_lt_nth_succ (v.trans_le (Nat.le_sqrt'.1 k)) hq)
  have t n (h : 2 ≤ n) : f n < n :=
    Nat.le_induction (Nat.sqrt_lt'.2 (by simp [prime, Nat.nth_prime_one_eq_three])) (fun n _ i => by have := s n; omega) n h
  have r n (h : 3 ≤ n) : a n = a (f n) + a (n - f n) := by
    rw [a]; grind
  have R n : a (n + 1) ≤ a n + 1 ∧ n ≤ 2 * a n :=
    n.strong_induction_on fun n ih => by
    by_cases k : n < 3
    · interval_cases n
      · simp [a]
      · simp [a]
      · have := p 3; have := t 3 (by omega)
        rw [r 3 le_rfl]; interval_cases f 3 <;> simp [a]
    · have := p n; have T := t n (by omega); have := ih _ T; have := ih (n - f n) (by omega)
      rw [r n (by omega), r (n+1) (by omega)]
      obtain h | h := s n
      · rw [h, Nat.sub_add_comm T.le]; omega
      · simp [h]; omega
  by_contra! c
  have k n : a n < m := n.recAux (by rw [a]; exact hm) fun n i => by have := c (n+1); have := R n; omega
  have := k (2*m); have := R (2*m); omega
