import OMAStatements.S_oeis_a266447

open OMA.S_oeis_a266447 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266447.main := by
  have pat : ∀ s, 2 ≤ s → (∀ i, state (2 * s) i = decide (i = s - 4 ∨ i = s - 3 ∨ i = s - 2 ∨ i = s)) ∧
      ∀ i, state (2 * s + 1) i = !decide (i = s - 5 ∨ i = s - 3 ∨ i = s - 2 ∨ i = s - 1 ∨ i = s) := by
    have eo : ∀ s : ℕ, (∀ i, state (2 * s) i = decide (i = s - 4 ∨ i = s - 3 ∨ i = s - 2 ∨ i = s)) →
        ∀ i, state (2 * s + 1) i = !decide (i = s - 5 ∨ i = s - 3 ∨ i = s - 2 ∨ i = s - 1 ∨ i = s) := by
      intro s h i; show rule _ _ _ = _; simp only [h]
      rcases (by omega : i < s - 5 ∨ i = s - 5 ∨ i = s - 4 ∨ i = s - 3 ∨ i = s - 2 ∨ i = s - 1 ∨ i = s ∨ i = s + 1 ∨ s + 1 < i) with h|h|h|h|h|h|h|h|h <;>
        simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
    intro s hs; induction s, hs using Nat.le_induction with
    | base =>
      have : ∀ i, state (2 * 2) i = decide (i = (2:ℕ) - 4 ∨ i = (2:ℕ) - 3 ∨ i = (2:ℕ) - 2 ∨ i = (2:ℕ)) := fun i => by
        rcases (by omega : i < -6 ∨ (-6 ≤ i ∧ i ≤ 6) ∨ 6 < i) with h|⟨_, _⟩|h
        · simp (disch := omega) only [state, decide_eq_false]; decide
        · interval_cases i <;> decide
        · simp (disch := omega) only [state, decide_eq_false]; decide
      exact ⟨this, eo 2 this⟩
    | succ s _ ih =>
      have : ∀ i, state (2 * (s + 1)) i = decide (i = ↑(s + 1) - 4 ∨ i = ↑(s + 1) - 3 ∨ i = ↑(s + 1) - 2 ∨ i = ↑(s + 1)) := by
        intro i; show rule (state (2 * s + 1) (i - 1)) (state (2 * s + 1) i) (state (2 * s + 1) (i + 1)) = _; simp only [ih.2]; push_cast
        rcases (by omega : i < s - 6 ∨ i = s - 6 ∨ i = s - 5 ∨ i = s - 4 ∨ i = s - 3 ∨ i = s - 2 ∨ i = s - 1 ∨ i = s ∨ i = s + 1 ∨ i = s + 2 ∨ s + 2 < i) with h|h|h|h|h|h|h|h|h|h|h <;>
          simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
      exact ⟨this, eo _ this⟩
  have cf : ∀ n, 3 < n → (a n : ℤ) = n - (-1) ^ n * (n - 4) := fun n hn => by
    obtain ⟨s, rfl | rfl⟩ : ∃ s, n = 2 * s ∨ n = 2 * s + 1 := ⟨n / 2, by omega⟩
    · rw [a, show (Finset.Icc _ _).filter _ = ({(s:ℤ) - 4, (s:ℤ) - 3, (s:ℤ) - 2, (s:ℤ)} : Finset ℤ) by ext i; simp [(pat s (by omega)).1]; omega]
      simp [Finset.card_insert_of_notMem, pow_mul]
    · have h := Finset.card_filter_add_card_filter_not (s := Finset.Icc (-((2 * s + 1 : ℕ) : ℤ)) (2 * s + 1 : ℕ)) (fun i => state (2 * s + 1) i = true)
      rw [show (Finset.Icc _ _).filter (fun i => ¬ state (2 * s + 1) i) = ({(s:ℤ) - 5, (s:ℤ) - 3, (s:ℤ) - 2, (s:ℤ) - 1, (s:ℤ)} : Finset ℤ) by ext i; simp [(pat s (by omega)).2]; omega] at h
      simp [Finset.card_insert_of_notMem] at h
      rw [a]; simp [pow_succ, pow_mul]; omega
  have v : a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 := by decide
  refine ⟨cf, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    rw [show m + 8 - 2 = m + 6 by omega, show m + 8 - 4 = m + 4 by omega, cf _ (by omega), cf _ (by omega), cf _ (by omega)]
    push_cast; ring
  · rw [PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    generalize hg : (fun n => (a n : ℚ)) = g
    have hz : ∀ n, 3 < n → g n = n - (-1) ^ n * (n - 4) := fun n h => by
      rw [← hg]; have := congrArg (Int.cast : ℤ → ℚ) (cf n h); push_cast at this; exact this
    obtain ⟨h0, h1, h2, h3⟩ : g 0 = 1 ∧ g 1 = 1 ∧ g 2 = 2 ∧ g 3 = 3 := by simp [← hg, v]
    have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
      fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
    ext k
    rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) ^ 2 * (1 + X) ^ 2) = g - 2 * (g * X ^ 2) + g * X ^ 4 by intro; ring]
    rcases k with _|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, h1, h2, h3, hz, -coeff_zero_eq_constantCoeff] <;> ring
