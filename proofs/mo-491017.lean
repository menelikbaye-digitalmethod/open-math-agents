import OMAStatements.S_mo_491017

open PowerSeries OMA.S_mo_491017 in
theorem OMA.solution : type_of% @OMA.S_mo_491017.main := fun m j N hj hN => by
  let os : R⟦X⟧ := mk fun _ => 1
  have oc : os * (1 - X) = 1 := by
    ext k; rw [mul_sub, mul_one, map_sub]
    cases k with
    | zero => norm_num [os, coeff_zero_eq_constantCoeff_apply]
    | succ k => simp [os, coeff_succ_mul_X, coeff_one]
  have cpre (P : R⟦X⟧) (n : ℕ) : coeff n (P * os) = ∑ k ∈ Finset.range (n + 1), coeff k P := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; simp [os]
  have cp (P : R⟦X⟧) (d j : ℕ) : coeff j (P * factor (d + 1)) = coeff j P +
      if d + 1 ≤ j then Polynomial.X * ∑ k ∈ Finset.range (j - (d + 1) + 1), coeff k (P * factor (d + 1)) else 0 := by
    have pe : P * factor (d + 1) = P + X ^ (d + 1) * (C Polynomial.X * (P * factor (d + 1) * os)) := by
      let dn : R⟦X⟧ := 1 - X - C Polynomial.X * X ^ (d + 1)
      have h1 : P * factor (d + 1) * dn = P * (1 - X) := by
        change P * ((1 - X) * invOfUnit dn 1) * dn = P * (1 - X)
        calc _ = P * (1 - X) * (dn * invOfUnit dn 1) := by ring
          _ = _ := by rw [mul_invOfUnit dn 1 (by simp [dn]), mul_one]
      have h2 := congrArg (os * ·) h1; dsimp only [dn] at h2
      linear_combination (norm := ring_nf) h2 + (P - P * factor (d + 1)) * oc
    conv_lhs => rw [pe]
    simp only [map_add, coeff_X_pow_mul', coeff_C_mul, cpre]
  let iP (d : ℕ) : R⟦X⟧ := ∏ i ∈ Finset.range d, factor (i + 1)
  have vc (d : ℕ) : ∀ k < m, vector m d k = coeff k (iP d) := by
    induction d with
    | zero => intro k _; simp [vector, iP, coeff_one]
    | succ d ih =>
      have sw (t : ℕ) (ht : t ≤ m) (k : ℕ) : sweep (d + 1) (vector m d) t k = if k < t then coeff k (iP d * factor (d + 1)) else vector m d k := by
        induction t generalizing k with
        | zero => simp [sweep]
        | succ t iht =>
          have ht' : t ≤ m := by omega
          by_cases hk : k = t
          · rw [hk, sweep, Function.update_self, iht ht', if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self t), ih _ (by omega)]
            conv_rhs => rw [cp]
            by_cases hd : d + 1 ≤ t
            · simp only [if_pos hd, add_right_inj]; congr 1
              exact Finset.sum_congr rfl fun r hr => by rw [iht ht', if_pos (by have := Finset.mem_range.1 hr; omega)]
            · simp [hd]
          · rw [sweep, Function.update_of_ne hk, iht ht']; by_cases h : k < t <;> simp [h, show k < t + 1 ↔ k < t by omega]
      intro k hk; rw [vector, sw m le_rfl k, if_pos hk]; simp [iP, Finset.prod_range_succ]
  have ps (M : ℕ) (h : j ≤ M) : coeff j (iP M) = coeff j (iP j) := by
    induction M, h using Nat.le_induction with
    | base => rfl
    | succ M _ ih => rw [show iP (M + 1) = iP M * factor (M + 1) from Finset.prod_range_succ _ _, cp, if_neg (by omega), add_zero, ih]
  exact (vc _ j hj).trans ((ps _ (by omega)).trans (ps N hN).symm)
