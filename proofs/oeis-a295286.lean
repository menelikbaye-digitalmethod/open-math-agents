import OMAStatements.S_oeis_a295286

/-! Colin Barker's recurrence for Wesley Ivan Hurt's sequence, verified by
Robert Israel (OEIS A295286). First Lean proof in #13855, with earlier
shortenings in #41653 and #106474.
When n increases by one, each old odd part i contributes i more, and
a new equal-parts partition contributes a square exactly at n ≡ 1 mod 4.
The resulting increment is quadratic along each residue class. -/

open OMA.S_oeis_a295286 Finset

private lemma oddSum (m : ℕ) :
    ∑ i ∈ Icc 1 m, i * (i % 2) = ((m + 1) / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_Icc_succ_top (by omega), ih]
    rcases Nat.mod_two_eq_zero_or_one (m + 1) with h | h
    · rw [h, show (m + 1 + 1) / 2 = (m + 1) / 2 by omega]; simp
    · rw [h, show (m + 1 + 1) / 2 = (m + 1) / 2 + 1 by omega]
      nlinarith [show m + 1 = 2 * ((m + 1) / 2) + 1 by omega]

private lemma increment (n : ℕ) : a (n+1) = a n + ((n+2)/4)^2 +
    (if n % 4 = 1 then (n/2+1)^2 else 0) := by
  have base : ∑ i ∈ Icc 1 (n/2), i * (n+1-i) * (i%2) = a n + ((n+2)/4)^2 := by
    rw [show (n+2)/4 = (n/2+1)/2 by omega, ← oddSum, a, ← sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := (mem_Icc.mp hi).2
    rw [show n+1-i = n-i+1 by omega]
    ring
  conv_lhs => unfold a
  by_cases h : (n+1)/2 = n/2
  · rw [h, base, if_neg (by omega)]; simp
  · rw [show (n+1)/2 = n/2+1 by omega, sum_Icc_succ_top (by omega), base]
    by_cases r : n%4 = 1
    · rw [if_pos r, show (n/2+1)%2 = 1 by omega, show n+1-(n/2+1) = n/2+1 by omega]
      simp [pow_two]
    · rw [if_neg r, show (n/2+1)%2 = 0 by omega]; simp

theorem OMA.solution : type_of% @OMA.S_oeis_a295286.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 13 := ⟨n-13, by omega⟩
  simp only [Nat.reduceSubDiff]
  have eqn (j : ℕ) : (a (m+4*j+1) : ℤ) = a (m+4*j) +
      (((m+2)/4 : ℕ) + (j : ℤ))^2 + (if m%4=1 then ((m/2+1 + 2*j : ℕ) : ℤ)^2 else 0) := by
    have diff := increment (m + 4*j)
    rw [show (m+4*j+2)/4 = (m+2)/4+j by omega,
        show (m+4*j)%4 = m%4 by omega,
        show (m+4*j)/2+1 = m/2+1+2*j by omega] at diff
    split_ifs at * <;> exact_mod_cast diff
  have d0 := eqn 0
  have d1 := eqn 1
  have d2 := eqn 2
  have d3 := eqn 3
  split_ifs at * <;> push_cast at * <;> norm_num [Nat.add_assoc] at * <;> linarith
