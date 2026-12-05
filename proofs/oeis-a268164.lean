import OMAStatements.S_oeis_a268164

open OMA.S_oeis_a268164 PowerSeries

theorem S (m) (f : _ → ℕ) :
    ∑ x : Fin (m + 1) → Fin 4, f (List.ofFn x) = ∑ c, ∑ y : Fin m → Fin 4, f (c :: List.ofFn y) := by
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  simp [List.ofFn_succ]

def T : ℕ → Fin 4 → ℕ
  | 0 => 1
  | m + 1 => ![3 * T m 0 + T m 1, T m 2 + 2 * T m 3, 2 * T m 1 + 2 * T m 3, T m 1 + T m 2 + T m 3]

theorem E (m) : ∀ r p, ∑ y : Fin m → Fin 4, (if ok r p (List.ofFn y) then 1 else 0) =
    r.elim (T m 0) fun v => T m (if p = v then 1 else if p = v + 1 then 2 else 3) := by
  induction m <;> intro r p <;> (try rw [S _ (if ok r p · then 1 else 0)]) <;> fin_cases r <;> fin_cases p <;> simp [ok, Fin.sum_univ_four, T, *, -Finset.sum_boole] <;> omega

theorem A (n) : a (n + 1) = T n 0 := by
  rw [a, Finset.card_filter, S _ (if valid · then 1 else 0)]; simpa [valid, Fin.sum_univ_four] using E n none 0

theorem G : gf = X * (1 - X - 3 * X ^ 2) * ((1 - 3 * X) * (1 - 2 * X - 4 * X ^ 2))⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq (by simp)]; ring_nf
  ext (_|_|_|_|n) <;> simp [coeff_X_pow, coeff_X, gf, A, T, coeff_mul_X_pow', ← map_ofNat C, coeff_mul_C] <;> ring

theorem H : √5 * √5 = 5 := by simp

noncomputable def R (n : ℕ) : ℝ := -3 ^ n + (5 / 8 - 11 * √5 / 40) * (1 - √5) ^ n + 1 / 40 * (1 + √5) ^ n * (25 + 11 * √5)

theorem Q : ∀ m, (T m 0 : ℝ) = R (m + 1)
  | 0 | 1 | 2 => by norm_num [T, R]; nlinarith [H]
  | m + 3 => by
    linear_combination (norm := (push_cast [T, R]; ring)) 5 * Q (m + 2) - 2 * Q (m + 1) - 12 * Q m - (R (m + 2) - 3 * R (m + 1)) * H

theorem OMA.solution : type_of% @OMA.S_oeis_a268164.main :=
  ⟨G, fun n _ => by
    cases n; omega
    rw [A, show 11 / (8 * √5) = 11 * √5 / 40 by field_simp; norm_num]
    exact Q _⟩
