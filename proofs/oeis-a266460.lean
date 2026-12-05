import OMAStatements.S_oeis_a266460

open OMA.S_oeis_a266460 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a266460.main := by
  have so : ∀ k : ℕ, state 27 (2 * k) = (fun x : ℤ => decide (x = k)) ∧
      state 27 (2 * k + 1) = fun x : ℤ => decide (x ≠ k) := by
    have s1 : ∀ k : ℤ, step 27 (fun x => decide (x = k)) = fun x => decide (x ≠ k) := fun k => by
      funext x; rcases (by omega : x < k - 1 ∨ x = k - 1 ∨ x = k ∨ x = k + 1 ∨ k + 1 < x) with h|h|h|h|h <;>
        simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide
    have s2 : ∀ k : ℤ, step 27 (fun x => decide (x ≠ k)) = fun x => decide (x = k + 1) := fun k => by
      funext x; rcases (by omega : x < k - 1 ∨ x = k - 1 ∨ x = k ∨ x = k + 1 ∨ k + 1 < x) with h|h|h|h|h <;>
        simp (disch := omega) only [step, decide_eq_true, decide_eq_false] <;> decide
    intro k; induction k with
    | zero => exact ⟨rfl, s1 0⟩
    | succ k ih =>
      have : state 27 (2 * (k + 1)) = fun x => decide (x = ↑(k + 1)) :=
        (congrArg (step 27) ih.2).trans (by rw [s2]; push_cast; rfl)
      exact ⟨this, (congrArg (step 27) this).trans (by rw [s1])⟩
  have v : ∀ k, (a (2 * k + 1) : ℚ) = (10 ^ (4 * k + 3) - 1) / 9 - 10 ^ (k + 1) ∧ (a (2 * k) : ℚ) = 10 ^ k := fun k => by
    simp only [a, rowDigits, (so k).1, (so k).2]; push_cast
    constructor
    · rw [Finset.sum_congr rfl (g := fun i => (10:ℚ) ^ i - if i = k + 1 then 10 ^ i else 0) (fun i _ => by
        by_cases h : i = k + 1 <;> simp [h] <;> omega), Finset.sum_sub_distrib, Finset.sum_ite_eq', geom_sum_eq (by norm_num)]
      simp [show k + 1 < 2 * (2 * k + 1) + 1 by omega]; ring
    · rw [Finset.sum_congr rfl (g := fun i => (if i = k then 10 ^ i else 0 : ℚ)) (fun i _ => by
        by_cases h : i = k <;> simp [h] <;> omega), Finset.sum_ite_eq']
      simp [show k < 2 * (2 * k) + 1 by omega]
  have rq : ∀ n, 5 < n → (a n : ℚ) = 10011 * a (n - 2) - 110010 * a (n - 4) + 100000 * a (n - 6) := fun n hn => by
    obtain ⟨k, rfl | rfl⟩ : ∃ k, n = 2 * (k + 3) + 1 ∨ n = 2 * (k + 3) := ⟨(n - 6) / 2, by omega⟩
    · rw [show 2 * (k + 3) + 1 - 2 = 2 * (k + 2) + 1 by omega, show 2 * (k + 3) + 1 - 4 = 2 * (k + 1) + 1 by omega,
        show 2 * (k + 3) + 1 - 6 = 2 * k + 1 by omega, (v _).1, (v _).1, (v _).1, (v _).1]; ring
    · rw [show 2 * (k + 3) - 2 = 2 * (k + 2) by omega, show 2 * (k + 3) - 4 = 2 * (k + 1) by omega,
        show 2 * (k + 3) - 6 = 2 * k by omega, (v _).2, (v _).2, (v _).2, (v _).2]; ring
  refine ⟨fun n hn => by exact_mod_cast rq n hn, ?_, fun n ⟨k, hk⟩ => ?_, fun n ⟨k, hk⟩ => ?_⟩
  · rw [A, PowerSeries.eq_mul_inv_iff_mul_eq (by simp)]
    generalize hg : (fun n => (a n : ℚ)) = g
    have hr : ∀ k, g (k + 6) = 10011 * g (k + 4) - 110010 * g (k + 2) + 100000 * g k := fun k => by
      subst hg; exact rq (k + 6) (by omega)
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ : g 0 = 1 ∧ g 1 = 101 ∧ g 2 = 10 ∧ g 3 = 1111011 ∧ g 4 = 100 ∧ g 5 = 11111110111 := by
      subst hg; norm_num [show a 0 = 1 ∧ a 1 = 101 ∧ a 2 = 10 ∧ a 3 = 1111011 ∧ a 4 = 100 ∧ a 5 = 11111110111 by decide +kernel]
    have e : ∀ (c:ℕ) [c.AtLeastTwo] k (p : ℚ⟦X⟧), coeff k (OfNat.ofNat c * p) = OfNat.ofNat c * coeff k p :=
      fun c _ k p => by rw [← map_ofNat C, coeff_C_mul]
    ext k
    rw [show ∀ g : ℚ⟦X⟧, g * ((1 - X) * (1 + X) * (1 - 100 * X) * (1 + 100 * X) * (1 - 10 * X ^ 2)) = g - 10011 * (g * X ^ 2) + 110010 * (g * X ^ 4) - 100000 * (g * X ^ 6) by intro; ring]
    rcases k with _|_|_|_|_|_|k <;> simp [e, coeff_mul_X_pow', coeff_X_pow, coeff_X, h0, h1, h2, h3, h4, h5, hr, -coeff_zero_eq_constantCoeff] <;> norm_num
    ring
  · subst hk; rw [(v k).1, show (2 * k + 1) / 2 = k by omega, show (100:ℚ) = 10 ^ 2 by norm_num, ← pow_mul]; ring
  · subst hk; rw [show k + k = 2 * k by ring, show 2 * k / 2 = k by omega]; exact_mod_cast (v k).2
