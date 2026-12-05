import OMAStatements.S_oeis_a266724

open OMA.S_oeis_a266724 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266724.main := by
  have so : ∀ k : ℕ, state 59 (2 * k + 1) = (fun x : ℤ => decide (x ≠ k)) ∧
      state 59 (2 * k + 2) = fun x : ℤ => decide (x = k ∨ x = k + 1) := by
    have s1 : ∀ k : ℤ, step 59 (fun x => decide (x ≠ k)) = fun x => decide (x = k ∨ x = k + 1) := fun k => by
      funext x; rcases (by omega : x < k - 1 ∨ x = k - 1 ∨ x = k ∨ x = k + 1 ∨ k + 1 < x) with h|h|h|h|h <;>
        simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide
    intro k; induction k with
    | zero =>
      have : state 59 1 = fun x => decide (x ≠ 0) := by
        funext x; rcases (by omega : x < -1 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ 1 < x) with h|h|h|h|h <;>
          simp (disch := omega) only [state, step, decide_eq_true, decide_eq_false] <;> decide
      exact ⟨this, by rw [show state 59 2 = step 59 (state 59 1) from rfl, this, s1]; simp⟩
    | succ k ih =>
      have : state 59 (2 * (k + 1) + 1) = fun x => decide (x ≠ ↑(k + 1)) := by
        funext x; show step 59 (state 59 (2 * k + 2)) x = _; rw [ih.2]
        push_cast
        rcases (by omega : x < k - 1 ∨ x = k - 1 ∨ x = k ∨ x = k + 1 ∨ x = k + 2 ∨ k + 2 < x) with h|h|h|h|h|h <;>
          simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide
      exact ⟨this, (congrArg (step 59) this).trans (by rw [s1])⟩
  have v : ∀ k, a (2 * k + 1) = 1 ∧ a (2 * k + 2) = 4 * k + 3 := fun k => by
    simp only [a, offCount, (so k).1, (so k).2]
    constructor
    · rw [Finset.card_eq_one]; exact ⟨k + 1, by ext i; simp; omega⟩
    · rw [show (Finset.range (2 * (2 * k + 2) + 1)).filter _ = ((Finset.range (4 * k + 5)).erase (k + 1)).erase (k + 2) by ext i; simp; omega]
      rw [Finset.card_erase_of_mem (by simp; omega), Finset.card_erase_of_mem (by simp; omega)]; simp
  have cf : ∀ n, 0 < n → (a n : ℤ) = (-1) ^ n * ((n : ℤ) - 1) + n := fun n hn => by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k + 1 ∨ n = 2 * k + 2 := ⟨(n - 1) / 2, by omega⟩ <;>
      simp [v, pow_succ, pow_mul] <;> ring
  refine ⟨cf, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    rw [show m + 5 - 2 = m + 3 by omega, show m + 5 - 4 = m + 1 by omega, cf _ (by omega), cf _ (by omega), cf _ (by omega)]
    push_cast; ring
  · rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    generalize hg : (fun n => (a n : ℚ)) = g
    have hz : ∀ n, 0 < n → g n = (-1) ^ n * ((n : ℚ) - 1) + n := fun n h => by rw [← hg]; have := congrArg (Int.cast : ℤ → ℚ) (cf n h); push_cast at this; exact this
    have h0 : g 0 = 0 := by simp [← hg, a, offCount, state]
    have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
      fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
    ext k
    rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) ^ 2 * (1 + X) ^ 2) = g - 2 * (g * X ^ 2) + g * X ^ 4 by intro; ring,
      show (X * (1 + 3 * X - X ^ 2 + X ^ 3) : ℚ⟦X⟧) = X + 3 * X ^ 2 - X ^ 3 + X ^ 4 by ring]
    rcases k with _|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, hz, -coeff_zero_eq_constantCoeff] <;> ring
