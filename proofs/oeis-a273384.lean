import OMAStatements.S_oeis_a273384

open OMA.S_oeis_a273384 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a273384.main := by
  have far : ∀ k : ℕ, ∀ x y : ℤ, (k < x ∨ k < -x ∨ k < y ∨ k < -y) → state k x y = (k != 0) := by
    intro k; induction k with
    | zero => rintro x y h; simp [state, initial]; omega
    | succ k ih =>
      intro x y h; push_cast at h
      show rule _ (neighbors _ x y) = _
      simp only [neighbors, ih x y (by omega), ih (x+1) y (by omega), ih (x-1) y (by omega),
        ih x (y+1) (by omega), ih x (y-1) (by omega)]
      cases k <;> simp [rule, bit]
  have ge : ∀ n, 3 ≤ n → (a n : ℤ) = (2 * n + 1) ^ 2 := by
    intro n hn
    have : state n = fun _ _ => true := by
      induction n, hn using Nat.le_induction with
      | base =>
        funext x y
        by_cases h : (3:ℤ) < x ∨ 3 < -x ∨ 3 < y ∨ 3 < -y
        · exact far 3 x y (by exact_mod_cast h)
        · obtain ⟨_, _⟩ : -3 ≤ x ∧ x ≤ 3 := by omega
          obtain ⟨_, _⟩ : -3 ≤ y ∧ y ≤ 3 := by omega
          interval_cases x <;> interval_cases y <;> decide
      | succ m _ ih => funext x y; show rule _ (neighbors _ x y) = _; simp [ih, neighbors, bit, rule]
    simp [a, this, bit]; ring
  have h0 : a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 17 := by decide
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℤ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  refine ⟨fun n hn => by zify; rw [ge n (by omega)]; ring, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp [ge, show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega]
    ring
  · generalize hg : (fun n => (a n : ℤ)) = g
    have hz : ∀ n, 3 ≤ n → g n = (2 * n + 1) ^ 2 := fun n h => hg ▸ ge n h
    obtain ⟨h1, h2, h3⟩ : g 0 = 1 ∧ g 1 = 5 ∧ g 2 = 17 := by simp [← hg, h0]
    ext k
    rw [show ∀ g : ℤ⟦X⟧, g * (1 - X) ^ 3 = g - 3 * (g * X) + 3 * (g * X ^ 2) - g * X ^ 3 by intro; ring]
    rcases k with _|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h1, h2, h3, hz, -coeff_zero_eq_constantCoeff]
    ring
