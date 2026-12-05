import OMAStatements.S_oeis_a266450

open OMA.S_oeis_a266450 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266450.main := by
  have pat : ∀ m : ℕ, 2 ≤ m → (∀ i, row 25 (2 * m) i = decide (i = m - 4 ∨ i = m - 3 ∨ i = m - 2 ∨ i = m)) ∧
      ∀ i, row 25 (2 * m + 1) i = decide (i ≤ m - 6 ∨ i = m - 4 ∨ m + 1 ≤ i) := by
    have eo : ∀ m : ℕ, (∀ i, row 25 (2 * m) i = decide (i = m - 4 ∨ i = m - 3 ∨ i = m - 2 ∨ i = m)) →
        ∀ i, row 25 (2 * m + 1) i = decide (i ≤ m - 6 ∨ i = m - 4 ∨ m + 1 ≤ i) := by
      intro m h i; show rule 25 _ _ _ = _; simp only [h]
      rcases (by omega : i < m - 5 ∨ i = m - 5 ∨ i = m - 4 ∨ i = m - 3 ∨ i = m - 2 ∨ i = m - 1 ∨ i = m ∨ i = m + 1 ∨ m + 1 < i) with h|h|h|h|h|h|h|h|h <;>
        simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
    intro m hm; induction m, hm using Nat.le_induction with
    | base =>
      have : ∀ i, row 25 (2 * 2) i = decide (i = (2:ℕ) - 4 ∨ i = (2:ℕ) - 3 ∨ i = (2:ℕ) - 2 ∨ i = (2:ℕ)) := fun i => by
        rcases (by omega : i < -6 ∨ (-6 ≤ i ∧ i ≤ 6) ∨ 6 < i) with h|⟨_, _⟩|h
        · simp (disch := omega) only [row, decide_eq_false]; decide
        · interval_cases i <;> decide
        · simp (disch := omega) only [row, decide_eq_false]; decide
      exact ⟨this, eo 2 this⟩
    | succ m _ ih =>
      have : ∀ i, row 25 (2 * (m + 1)) i = decide (i = ↑(m + 1) - 4 ∨ i = ↑(m + 1) - 3 ∨ i = ↑(m + 1) - 2 ∨ i = ↑(m + 1)) := by
        intro i; show rule 25 (row 25 (2 * m + 1) (i - 1)) (row 25 (2 * m + 1) i) (row 25 (2 * m + 1) (i + 1)) = _
        simp only [ih.2]; push_cast
        rcases (by omega : i < m - 6 ∨ i = m - 6 ∨ i = m - 5 ∨ i = m - 4 ∨ i = m - 3 ∨ i = m - 2 ∨ i = m - 1 ∨ i = m ∨ i = m + 1 ∨ i = m + 2 ∨ m + 2 < i) with h|h|h|h|h|h|h|h|h|h|h <;>
          simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
      exact ⟨this, eo _ this⟩
  have ov : ∀ m, 2 ≤ m → (off (2 * m) : ℤ) = 4 * m - 3 ∧ off (2 * m + 1) = 5 := fun m hm => by
    constructor
    · have h := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * (2 * m) + 1)) (fun k : ℕ => row 25 (2 * m) ((k : ℤ) - (2 * m : ℕ)) = false)
      rw [show (Finset.range _).filter (fun k : ℕ => ¬ row 25 (2 * m) ((k : ℤ) - (2 * m : ℕ)) = false) = {3 * m - 4, 3 * m - 3, 3 * m - 2, 3 * m} by
        ext k; simp [(pat m hm).1]; omega] at h
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton, Finset.card_range] at h
      rw [off]; omega
    · rw [off, show (Finset.range _).filter _ = {3 * m - 4, 3 * m - 2, 3 * m - 1, 3 * m, 3 * m + 1} by
        ext k; simp [(pat m hm).2]; omega]
      rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_insert_of_notMem (by simp <;> omega), Finset.card_singleton]
  have cf : ∀ n, 2 < n → 4 * (a n : ℤ) = 2 * n ^ 2 + 2 * ((-1) ^ n + 3) * n - 7 * (-1) ^ n - 1 := by
    intro n hn; induction n, hn using Nat.le_induction with
    | base => rw [show a 3 = 9 by decide +kernel]; norm_num
    | succ n hn ih =>
      rw [show a (n + 1) = a n + off (n + 1) from Finset.sum_range_succ _ _]
      obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have := (ov m (by omega)).2; push_cast at ih ⊢; simp [pow_succ, pow_mul, this] at ih ⊢; linarith
      · have := (ov (m + 1) (by omega)).1; rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
        push_cast at ih this ⊢; simp [pow_succ, pow_mul] at ih ⊢; linarith
  have rc : ∀ n, 7 < n → (a n : ℤ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := fun n hn => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega,
      show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega]
    have := cf (m + 8) (by omega); have := cf (m + 7) (by omega); have := cf (m + 6) (by omega)
    have := cf (m + 5) (by omega); have := cf (m + 4) (by omega); have := cf (m + 3) (by omega)
    push_cast at *; ring_nf at *; linarith
  refine ⟨fun n hn => cf n hn, rc, ?_⟩
  generalize hg : (fun n => (a n : ℤ)) = g
  have hr : ∀ k, g (k + 8) = g (k + 7) + 2 * g (k + 6) - 2 * g (k + 5) - g (k + 4) + g (k + 3) := fun k => by
    subst hg; exact rc (k + 8) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 5 ∧ g 3 = 9 ∧ g 4 = 14 ∧ g 5 = 19 ∧ g 6 = 28 ∧ g 7 = 33 := by
    subst hg; decide +kernel
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℤ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 2) = g - g * X - 2 * (g * X ^ 2) + 2 * (g * X ^ 3) + g * X ^ 4 - g * X ^ 5 by intro; ring,
    show (X * (1 + X - X ^ 2) * (2 + X + X ^ 2 - X ^ 3 + X ^ 4) : ℤ⟦X⟧) = 2 * X + 3 * X ^ 2 - X ^ 4 - X ^ 5 + 2 * X ^ 6 - X ^ 7 by ring]
  rcases k with _|_|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h0, h1, h2, h3, h4, h5, h6, h7, hr, -coeff_zero_eq_constantCoeff]
  ring
