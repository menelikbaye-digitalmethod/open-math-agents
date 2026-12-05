import OMAStatements.S_oeis_a267234

open OMA.S_oeis_a267234 Finset PowerSeries

def W (m n : ℕ) : ℕ := ∑ v : Fin m → Fin (n+1), (ok (List.ofFn fun i => (v i : ℕ))).toNat

lemma R (m n : ℕ) : W (m+2) n = n * W (m+1) n + ∑ b : Fin (n+1), (b:ℕ)^m := by
  simp only [W, ← (Fin.consEquiv fun _ => Fin (n+1)).sum_comp, Fintype.sum_prod_type]
  rw [sum_comm]
  simp [List.ofFn_succ, ok, Fin.val_inj, apply_ite Bool.toNat, sum_ite_irrel, sum_ite, filter_ne, filter_eq, sum_add_distrib, mul_sum, add_comm]
  congr! with b
  simp [Bool.toNat, Bool.cond_eq_ite, List.all_eq_true]
  rw [← Fin.card_Iio, ← Fintype.card_piFinset_const]
  congr; ext; simp

theorem OMA.solution : type_of% @OMA.S_oeis_a267234.main := by
  have P (n : ℕ) : ∑ b : Fin (n+1), ((b:ℕ):ℚ) = n*(n+1)/2 ∧ ∑ b : Fin (n+1), ((b:ℕ):ℚ)^2 = n*(n+1)*(2*n+1)/6 ∧ ∑ b : Fin (n+1), ((b:ℕ):ℚ)^3 = (n*(n+1)/2)^2 := by
    induction n <;> simp_all [Fin.sum_univ_castSucc]
    exact ⟨by ring, by ring, by ring⟩
  have hp (n : ℕ) : (a n : ℚ) = n^2 * (12*n^3 + 37*n^2 + 30*n + 5) / 12 := by
    rw [show a n = W 5 n by
      rw [a, card_filter]
      exact sum_nbij' (fun f k => Fin.ofNat _ (f k)) (fun f k => f k) (by simp) (by simp [Fin.is_le]) (by simp +contextual [Nat.mod_eq_of_lt]) (by simp) (by simp +contextual [Nat.mod_eq_of_lt, Bool.toNat, Bool.cond_eq_ite])]
    simp [R, P, show W 1 n = n+1 by simp [W, ok]]
    ring
  rw [show (1 - X : ℚ⟦X⟧)^6 = 1 - 6 • X^1 + 15 • X^2 - 20 • X^3 + 15 • X^4 - 6 • X^5 + X^6 by simp only [nsmul_eq_mul]; ring,
    show (X : ℚ⟦X⟧) * (7 + 61*X + 51*X^2 + X^3) = 7 • X^1 + 61 • X^2 + 51 • X^3 + X^4 by simp only [nsmul_eq_mul]; ring]
  ext n
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one, map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_X_pow, coeff_mk]
  obtain h | h := lt_or_ge n 6
  · interval_cases n <;> norm_num [hp]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    simp [hp]
    ring
