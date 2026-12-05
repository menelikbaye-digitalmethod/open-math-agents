import OMAStatements.S_oeis_a347285

open OMA.S_oeis_a347285 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347285.main := by
  intro n hn
  let variation (l : List ℕ) := ((l.zip l.tail).map fun q => |(q.1 : ℤ) - q.2|).sum
  have prim := Nat.prime_nth_prime
  have dec (i : ℕ) (hi : 0 < e n i) : e n (i + 1) < e n i :=
    Nat.log_lt_of_lt_pow' hi.ne'
      (Nat.pow_lt_pow_left (Nat.nth_strictMono Nat.infinite_setOfPred_prime i.lt_succ_self) hi.ne')
  -- Bertrand's postulate ensures that a positive row cannot skip exponent one.
  have pos (i : ℕ) (hi : 2 ≤ e n i) : 0 < e n (i + 1) := by
    obtain ⟨q, hq, hlt, hle⟩ := Nat.bertrand (p i) (prim i).ne_zero
    have next : p (i + 1) ≤ q :=
      le_of_not_gt fun h => hlt.not_ge (Nat.le_nth_of_lt_nth_succ h hq)
    apply Nat.log_pos (prim (i + 1)).one_lt
    exact next.trans (hle.trans ((Nat.mul_le_mul_right _ (prim i).two_le).trans
      (by simpa only [pow_two] using Nat.pow_le_pow_right (prim i).pos hi)))
  have telescope (m i : ℕ) (hi : 0 < e n i) (hm : e n i ≤ m) : ∃ tail,
      ((List.range' i m).map (e n)).takeWhile (fun x => 0 < x) = e n i :: tail ∧
      variation (e n i :: tail) = (e n i : ℤ) - 1 := by
    induction m generalizing i with
    | zero => omega
    | succ m ih =>
      rw [List.range'_succ, List.map_cons, List.takeWhile_cons_of_pos (by simpa using hi)]
      by_cases h : 0 < e n (i + 1)
      · have hd := dec i hi
        obtain ⟨tail, hr, ht⟩ := ih (i + 1) h (by omega)
        refine ⟨_, by rw [hr], ?_⟩
        simp [variation] at ht ⊢
        rw [abs_of_nonneg (by omega)]
        omega
      · have he : e n i = 1 := by
          by_contra hne
          exact h (pos i (by omega))
        exact ⟨[], by cases m <;> simp [List.range'_succ, h], by simp [variation, he]⟩
  obtain ⟨tail, hr, ht⟩ := telescope (n + 1) 0 hn (Nat.le_succ n)
  have hsum : S n = (n : ℤ) - 1 := by
    simpa [S, row, hn.ne', List.range_eq_range', hr, variation, e] using ht
  omega
