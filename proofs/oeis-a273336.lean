import OMAStatements.S_oeis_a273336

open OMA.S_oeis_a273336 PowerSeries

theorem B (n) (x y : ℤ) (h : n < x.natAbs ∨ n < y.natAbs) : state n x y = decide (0 < n) := by
  induction n generalizing x y with
  | zero => simp [state]; omega
  | succ n ih => simp (disch := omega) only [state, ih]; cases n <;> simp; decide

theorem S (t) (ht : 3 ≤ t) (x y : ℤ) : state t x y = decide ¬(x = 0 ∧ y = 0) := by
  induction t, ht using Nat.le_induction generalizing x y with
  | base =>
    by_cases h : 3 < x.natAbs ∨ 3 < y.natAbs
    · simp [B 3 x y h]; omega
    · exact (by decide : ∀ x ∈ Finset.Icc (-3 : ℤ) 3, ∀ y ∈ Finset.Icc (-3 : ℤ) 3,
        state 3 x y = decide ¬(x = 0 ∧ y = 0)) x (by simp; omega) y (by simp; omega)
  | succ n _ ih =>
    simp only [state, ih, Bool.toNat, Bool.cond_decide]
    split_ifs <;> simp_all <;> first | decide | omega

theorem K (t) (ht : 3 ≤ t) : count t = 4 * t * (t + 1) := by
  rw [count, Finset.filter_congr (q := (· ≠ 0)) (by simp [S t ht, Prod.ext_iff, or_iff_not_imp_left]),
    Finset.filter_ne', Finset.card_erase_of_mem (by simp), Finset.card_product, Int.card_Icc,
    show (t + 1 - -t : ℤ).toNat = 2 * t + 1 by omega]
  ring_nf; omega

theorem L (n) (hn : 1 < n) : (a n : ℚ) = 2 / 3 * (2 * n ^ 3 + 6 * n ^ 2 + 4 * n - 15) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [show a 2 = 22 by decide]
  | succ n hn ih =>
    rw [show a (n + 1) = a n + count (n + 1) from Finset.sum_range_succ _ _, K _ (by omega)]
    push_cast [ih]; ring

theorem OMA.solution : type_of% @OMA.S_oeis_a273336.main := by
  refine ⟨L, fun n _ => by qify; simp (disch := omega) [L, Nat.cast_sub]; ring, ?_⟩
  rw [show ∀ A : ℤ⟦X⟧, A * (1 - X) ^ 4 = A - C 4 * (X ^ 1 * A) + C 6 * (X ^ 2 * A) - C 4 * (X ^ 3 * A) + X ^ 4 * A by simp only [map_ofNat]; intro; ring, ← map_ofNat C 8, ← map_ofNat C 17, ← map_ofNat C 7]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X, coeff_one, coeff_mk]
  have := L
  have : a 0 = 1 ∧ a 1 = 5 := by decide
  generalize a = f at *
  rcases n with _|_|_|_|_|_|n <;> simp <;> qify <;> norm_num [*] <;> ring
