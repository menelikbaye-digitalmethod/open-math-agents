import OMAStatements.S_oeis_a266718

open OMA.S_oeis_a266718 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266718.main := by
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
  have v : ∀ k, (a (2 * k + 1) : ℚ) = 2 ^ (4 * k + 3) - 1 - 2 ^ (k + 1) ∧ (a (2 * k + 2) : ℚ) = 3 * 2 ^ (k + 1) := fun k => by
    simp only [a, rowValue, (so k).1, (so k).2]; push_cast
    constructor
    · rw [Finset.sum_congr rfl (g := fun i => (2:ℚ) ^ i - if i = k + 1 then 2 ^ i else 0) (fun i _ => by
        by_cases h : i = k + 1 <;> simp [h] <;> omega), Finset.sum_sub_distrib, Finset.sum_ite_eq', geom_sum_eq (by norm_num)]
      simp [show k + 1 < 2 * (2 * k + 1) + 1 by omega]; ring
    · rw [Finset.sum_congr rfl (g := fun i => ((if i = k + 1 then 2 ^ i else 0) + if i = k + 2 then 2 ^ i else 0 : ℚ)) (fun i _ => by
        by_cases h : i = k + 1 <;> by_cases h' : i = k + 2 <;> simp [h, h'] <;> omega), Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [show k + 1 < 2 * (2 * k + 2) + 1 by omega, show k + 2 < 2 * (2 * k + 2) + 1 by omega]; ring
  have rq : ∀ n, 6 < n → (a n : ℚ) = 19 * a (n - 2) - 50 * a (n - 4) + 32 * a (n - 6) := fun n hn => by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * (k + 3) + 1 ∨ n = 2 * (k + 3) + 2 := ⟨(n - 7) / 2, by omega⟩
    · rw [show 2 * (k + 3) + 1 - 2 = 2 * (k + 2) + 1 by omega, show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 by omega,
        show 2 * (k + 3) + 1 - 6 = 2 * k + 1 by omega, (v _).1, (v _).1, (v _).1, (v _).1]; ring
    · rw [show 2 * (k + 3) + 2 - 2 = 2 * (k + 2) + 2 by omega, show 2 * (k + 3) + 2 - 4 = 2 * (k + 1) + 2 by omega,
        show 2 * (k + 3) + 2 - 6 = 2 * k + 2 by omega, (v _).2, (v _).2, (v _).2, (v _).2]; ring
  refine ⟨fun n hn => by exact_mod_cast rq n hn, ?_⟩
  rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
  generalize hg : (fun n => (a n : ℚ)) = g
  have hr : ∀ k, g (k + 7) = 19 * g (k + 5) - 50 * g (k + 3) + 32 * g (k + 1) := fun k => by subst hg; exact rq (k + 7) (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ : g 0 = 1 ∧ g 1 = 5 ∧ g 2 = 6 ∧ g 3 = 123 ∧ g 4 = 12 ∧ g 5 = 2039 ∧ g 6 = 24 := by
    subst hg; norm_num [show a 0 = 1 ∧ a 1 = 5 ∧ a 2 = 6 ∧ a 3 = 123 ∧ a 4 = 12 ∧ a 5 = 2039 ∧ a 6 = 24 by decide +kernel]
  have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
    fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
  ext k
  rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 4 * X) * (1 + 4 * X) * (1 - 2 * X ^ 2)) = g - 19 * (g * X ^ 2) + 50 * (g * X ^ 4) - 32 * (g * X ^ 6) by intro; ring,
    show ((1 - 2 * X) * (1 + 7 * X + X ^ 2 + 30 * X ^ 3 + 8 * X ^ 4 - 32 * X ^ 5) : ℚ⟦X⟧) = 1 + 5 * X - 13 * X ^ 2 + 28 * X ^ 3 - 52 * X ^ 4 - 48 * X ^ 5 + 64 * X ^ 6 by ring]
  rcases k with _|_|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, h1, h2, h3, h4, h5, h6, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
  ring
