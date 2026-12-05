import OMAStatements.S_oeis_a267872

open OMA.S_oeis_a267872 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a267872.main := by
  have s1 : ∀ x, state 1 x = !(x = 1 ∨ x = -1) := fun x => by
    show rule (decide (x - 1 = 0)) (decide (x = 0)) (decide (x + 1 = 0)) = _
    rcases (by omega : x = 0 ∨ x = 1 ∨ x = -1 ∨ (x - 1 ≠ 0 ∧ x ≠ 0 ∧ x + 1 ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1)) with rfl|rfl|rfl|h <;> simp_all <;> decide
  have rt : ∀ l r, rule l true r = true := by decide
  have sa : ∀ n x, state (n + 2) x = true := by
    intro n; induction n with
    | zero =>
      intro x; show rule (state 1 _) (state 1 _) (state 1 _) = _; simp only [s1]
      rcases (by omega : x = 1 ∨ x = -1 ∨ (x ≠ 1 ∧ x ≠ -1)) with rfl|rfl|h <;> simp [*] <;> decide
    | succ n ih => intro x; show rule _ _ _ = _; simp [ih, rt]
  have ge : ∀ n, 2 ≤ n → (a n : ℤ) = 2 * n + 1 := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp [a, Finset.filter_true_of_mem fun x _ => sa m x]; omega
  have h0 : a 0 = 1 ∧ a 1 = 1 := by decide
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp [ge, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega]
    ring
  · generalize hg : (fun n => (a n : ℤ)) = g
    have hz : ∀ n, 2 ≤ n → g n = 2 * n + 1 := fun n h => hg ▸ ge n h
    obtain ⟨h1, h2⟩ : g 0 = 1 ∧ g 1 = 1 := by simp [← hg, h0]
    ext k
    rw [show ∀ g : ℤ⟦X⟧, g * (1 - X) ^ 2 = g - 2 * (g * X) + g * X ^ 2 by intro; ring]
    rcases k with _|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h1, h2, hz, -coeff_zero_eq_constantCoeff]
    ring
