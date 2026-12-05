import OMAStatements.S_oeis_a266723

open OMA.S_oeis_a266723 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266723.main := by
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
  have v : ∀ k, (onCount (state 59 (2 * k + 1)) (2 * k + 1) : ℤ) = 4 * k + 2 ∧ onCount (state 59 (2 * k + 2)) (2 * k + 2) = 2 := fun k => by
    constructor
    · have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * (2 * k + 1) + 1)) (fun i : ℕ => state 59 (2 * k + 1) (((2 * k + 1 : ℕ) : ℤ) - i) = true)
      rw [show (Finset.range _).filter (fun i : ℕ => ¬ state 59 (2 * k + 1) (((2 * k + 1 : ℕ) : ℤ) - i) = true) = {k + 1} by
        ext i; simp [(so k).1]; omega, Finset.card_singleton, Finset.card_range] at h
      rw [onCount]; omega
    · rw [onCount, (so k).2, Finset.card_eq_two]; exact ⟨k + 1, k + 2, by omega, by ext i; simp; omega⟩
  have cf : ∀ n, 4 * (a n : ℤ) = 3 + (-1) ^ n - 2 * (-3 + (-1) ^ n) * n + 2 * n ^ 2 := by
    intro n; induction n with
    | zero => simp [a, onCount, state]
    | succ n ih =>
      rw [a, Finset.sum_range_succ, ← a]
      obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
      · have := (v k).1; push_cast at ih this ⊢; simp [pow_succ, pow_mul] at ih ⊢; linarith
      · rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring, (v k).2]; push_cast at ih ⊢; simp [pow_succ, pow_mul] at ih ⊢; linarith
  have rc : ∀ n, 4 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    simp only [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega, show m + 5 - 3 = m + 2 by omega,
      show m + 5 - 4 = m + 1 by omega, show m + 5 - 5 = m by omega]
    have := cf (m + 5); have := cf (m + 4); have := cf (m + 3); have := cf (m + 2); have := cf (m + 1); have := cf m
    push_cast at *; ring_nf at *; linarith
  refine ⟨cf, rc, ?_⟩
  have hv : ∀ n, (a n : ℤ) = (3 + (-1) ^ n - 2 * (-3 + (-1) ^ n) * n + 2 * n ^ 2) / 4 := fun n => by rw [← cf]; omega
  generalize hg : (fun n => (a n : ℤ)) = g
  have hr : ∀ k, g (k + 5) = g (k + 4) + 2 * g (k + 3) - 2 * g (k + 2) - g (k + 1) + g k := fun k => by
    subst hg; exact rc (k + 5) (by omega)
  obtain ⟨h0, h1, h2, h3, h4⟩ : g 0 = 1 ∧ g 1 = 3 ∧ g 2 = 5 ∧ g 3 = 11 ∧ g 4 = 13 := by subst hg; simp [hv]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 2) = g - g * X - 2 * (g * X ^ 2) + 2 * (g * X ^ 3) + g * X ^ 4 - g * X ^ 5 by intro; ring,
    show ((1 + 2 * X - X ^ 2) * (1 + X ^ 2) : ℤ⟦X⟧) = 1 + 2 * X + 2 * X ^ 3 - X ^ 4 by ring]
  rcases k with _|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h0, h1, h2, h3, h4, hr, -coeff_zero_eq_constantCoeff]
  ring
