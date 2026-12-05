import OMAStatements.S_oeis_a266287

open OMA.S_oeis_a266287 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266287.main := by
  have pa : ∀ m : ℕ, cell 13 (2 * m) = (fun i => decide (0 ≤ i ∧ i ≤ 2 * (m : ℤ) ∧ i % 2 = 0)) ∧
      cell 13 (2 * m + 1) = fun i => decide (i < -1 ∨ 2 * (m : ℤ) + 1 < i ∨ i % 2 = 0) := by
    have sp : ∀ (m : ℕ) (i : ℤ), i < -2 ∨ i = -2 ∨ i = -1 ∨ (0 ≤ i ∧ i ≤ 2 * m ∧ i % 2 = 0) ∨
        (0 ≤ i ∧ i ≤ 2 * m ∧ i % 2 = 1) ∨ i = 2 * m + 1 ∨ i = 2 * m + 2 ∨ i = 2 * m + 3 ∨ 2 * m + 3 < i := by omega
    have s1 : ∀ m : ℕ, (fun i : ℤ => ruleOut 13 (decide (0 ≤ i - 1 ∧ i - 1 ≤ 2 * (m : ℤ) ∧ (i - 1) % 2 = 0))
        (decide (0 ≤ i ∧ i ≤ 2 * (m : ℤ) ∧ i % 2 = 0)) (decide (0 ≤ i + 1 ∧ i + 1 ≤ 2 * (m : ℤ) ∧ (i + 1) % 2 = 0))) =
        fun i => decide (i < -1 ∨ 2 * (m : ℤ) + 1 < i ∨ i % 2 = 0) := fun m => by
      funext i; rcases sp m i with h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
    have s2 : ∀ m : ℕ, (fun i : ℤ => ruleOut 13 (decide (i - 1 < -1 ∨ 2 * (m : ℤ) + 1 < i - 1 ∨ (i - 1) % 2 = 0))
        (decide (i < -1 ∨ 2 * (m : ℤ) + 1 < i ∨ i % 2 = 0)) (decide (i + 1 < -1 ∨ 2 * (m : ℤ) + 1 < i + 1 ∨ (i + 1) % 2 = 0))) =
        fun i => decide (0 ≤ i ∧ i ≤ 2 * ((m + 1 : ℕ) : ℤ) ∧ i % 2 = 0) := fun m => by
      funext i; push_cast; rcases sp m i with h|h|h|h|h|h|h|h|h <;> simp (disch := omega) only [decide_eq_true, decide_eq_false] <;> decide
    have b : cell 13 (2 * 0) = fun i => decide (0 ≤ i ∧ i ≤ 2 * ((0 : ℕ) : ℤ) ∧ i % 2 = 0) := by
      funext i; show decide (i = 0) = _; congr 1; simp; omega
    have u : ∀ t f, cell 13 t = f → cell 13 (t + 1) = fun i => ruleOut 13 (f (i - 1)) (f i) (f (i + 1)) := fun _ _ h => by subst h; rfl
    intro m; induction m with
    | zero => exact ⟨b, (u _ _ b).trans (s1 0)⟩
    | succ m ih =>
      have e := (u _ _ ih.2).trans (s2 m)
      exact ⟨e, (u _ _ e).trans (s1 (m + 1))⟩
  have ev : ∀ m (f : ℕ → ℕ), (∀ x < 2 * m + 1, f x = if x % 2 = 0 then 1 else 0) →
      ∑ x ∈ Finset.range (2 * m + 1), f x = m + 1 := fun m f h => by
    rw [Finset.sum_congr rfl (fun x hx => h x (Finset.mem_range.1 hx))]
    induction m with
    | zero => decide
    | succ m ih => rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        ih (fun x hx => h x (by omega)), if_neg (by omega), if_pos (by omega)]
  have hD : ∀ m : ℕ, ((2 * (2 * m : ℕ) + 1 : ℤ) - onCount 13 (2 * m)) = 3 * m ∧
      ((2 * (2 * m + 1 : ℕ) + 1 : ℤ) - onCount 13 (2 * m + 1)) = m + 2 := fun m => by
    have c0 : onCount 13 (2 * m) = m + 1 := by
      rw [onCount, (pa m).1, show 2 * (2 * m) + 1 = 2 * m + (2 * m + 1) by ring, Finset.sum_range_add,
        Finset.sum_eq_zero (fun j hj => by simp only [Finset.mem_range] at hj; simp only [decide_eq_true_eq]; split_ifs <;> omega),
        ev m _ (fun x hx => by simp only [decide_eq_true_eq]; split_ifs <;> omega)]; simp
    have c1 : onCount 13 (2 * m + 1) = 3 * m + 1 := by
      rw [onCount, (pa m).2, show 2 * (2 * m + 1) + 1 = 2 * m + 1 + (2 * m + 1 + 1) by ring, Finset.sum_range_add,
        Finset.sum_range_succ, Finset.sum_range_succ (n := 2 * m + 1),
        Finset.sum_congr rfl (g := fun _ => 1) (fun j hj => by simp only [Finset.mem_range] at hj; simp only [decide_eq_true_eq]; split_ifs <;> omega),
        ev m _ (fun x hx => by simp only [decide_eq_true_eq]; split_ifs <;> omega)]
      simp only [decide_eq_true_eq]; rw [if_neg (by omega), if_neg (by omega)]; simp; ring
    rw [c0, c1]; push_cast; constructor <;> ring
  have cf : ∀ n, (a n : ℚ) = (2 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + (-1 : ℚ) ^ n * ((n : ℚ) - 1) + 1) / 4 := fun n => by
    induction n with
    | zero => simp [a, onCount, cell]
    | succ n ih =>
      rw [a, Finset.sum_range_succ, ← a]; push_cast; rw [ih]
      obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
      · have := (hD m).2; push_cast at this; rw [show 2 * m + 1 = 2 * m + 1 from rfl]; push_cast at *
        rw [show (2 * (2 * (m:ℚ) + 1) + 1 - (onCount 13 (2 * m + 1) : ℚ)) = m + 2 by exact_mod_cast this]
        simp [pow_succ, pow_mul]; ring
      · have := (hD (m + 1)).1; push_cast at *
        rw [show (2 * (2 * (m:ℚ) + 1 + 1) + 1 - (onCount 13 (2 * m + 1 + 1) : ℚ)) = 3 * (m + 1) by
          rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]; exact_mod_cast this]
        simp [pow_succ, pow_mul]; ring
  have rq : ∀ n, 5 ≤ n → (a n : ℚ) = a (n - 1) + 2 * a (n - 2) - 2 * a (n - 3) - a (n - 4) + a (n - 5) := fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 5 := ⟨n - 5, by omega⟩
    simp only [show k + 5 - 1 = k + 4 by omega, show k + 5 - 2 = k + 3 by omega, show k + 5 - 3 = k + 2 by omega,
      show k + 5 - 4 = k + 1 by omega, show k + 5 - 5 = k by omega, cf]; push_cast; ring
  refine ⟨cf, rq, ?_⟩
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 5) = g (k + 4) + 2 * g (k + 3) - 2 * g (k + 2) - g (k + 1) + g k := fun k => by
    subst hg; exact rq (k + 5) (by omega)
  obtain ⟨h0, h1, h2, h3, h4⟩ : g 0 = 0 ∧ g 1 = 2 ∧ g 2 = 5 ∧ g 3 = 8 ∧ g 4 = 14 := by subst hg; norm_num [cf]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) ^ 3 * (1 + X) ^ 2) = g - g * X - 2 * (g * X ^ 2) + 2 * (g * X ^ 3) + g * X ^ 4 - g * X ^ 5 by intro; ring,
    show (X * (2 + 3 * X - X ^ 2) : ℚ⟦X⟧) = 2 * X + 3 * X ^ 2 - X ^ 3 by ring]
  rcases k with _|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, coeff_zero_mul_X, h0, h1, h2, h3, h4, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
