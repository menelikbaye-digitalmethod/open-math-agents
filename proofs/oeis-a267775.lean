import OMAStatements.S_oeis_a267775

namespace OMA.A267775Proof
open OMA.S_oeis_a267775 PowerSeries

theorem S (t : ℕ) : ∀ x, state t x = decide (if t = 0 then x = 0 else x ≠ 1) := by
  have k : ∀ l c r, eca 207 l c r = (!l || c) := by decide
  induction t with
  | zero => simp [state]
  | succ t ih => intro x; simp only [state, k, ih]; rcases t with _|t <;> by_cases h : x = 1 <;> simp [h, sub_eq_zero]

theorem F (n : ℕ) (hn : 1 ≤ n) : (a n : ℚ) = (10 ^ (2 * n + 1) - 1) / 9 - 10 ^ (n - 1) := by
  rw [show (a n : ℚ) = ∑ k ∈ Finset.range (2 * n + 1), (10 : ℚ) ^ (2 * n - k) - ∑ k ∈ Finset.range (2 * n + 1), if k = n + 1 then (10 : ℚ) ^ (2 * n - k) else 0 by
    push_cast [a, S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp_all <;> omega, Finset.sum_ite_eq']
  have := Finset.sum_range_reflect (fun k => (10 : ℚ) ^ k) (2 * n + 1)
  simp at this
  simp [this, geom_sum_eq, show n + 1 < 2 * n + 1 by omega, show 2 * n - (n + 1) = n - 1 by omega]
  ring

theorem R (n : ℕ) (hn : 3 < n) : (a n : ℤ) = 111 * a (n - 1) - 1110 * a (n - 2) + 1000 * a (n - 3) := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 4 := ⟨n - 4, by omega⟩
  show (a (p + 4) : ℤ) = 111 * a (p + 3) - 1110 * a (p + 2) + 1000 * a (p + 1)
  qify
  rw [F _ (by omega), F _ (by omega), F _ (by omega), F _ (by omega)]
  simp only [Nat.reduceSubDiff, Nat.add_sub_cancel]
  ring

theorem G : (mk (fun n => (a n : ℤ))) * ((1 - X) * (1 - 10 * X) * (1 - 100 * X)) = 1 - X + X ^ 2 - 100 * X ^ 3 := by
  ext n
  rw [show (mk (fun n => (a n : ℤ))) * ((1 - X) * (1 - 10 * X) * (1 - 100 * X)) = mk (fun n => (a n : ℤ)) - 111 • (mk (fun n => (a n : ℤ)) * X) + 1110 • (mk (fun n => (a n : ℤ)) * X ^ 2) - 1000 • (mk (fun n => (a n : ℤ)) * X ^ 3) by simp; ring,
    show (1 - X + X ^ 2 - 100 * X ^ 3 : ℤ⟦X⟧) = 1 - X + X ^ 2 - 100 • X ^ 3 by simp]
  simp only [map_add, map_sub, map_nsmul, coeff_mul_X_pow', coeff_mk]
  rcases n with _|_|_|_|n <;> simp [coeff_X, coeff_X_pow]
  all_goals try decide
  have := R (n + 4) (by omega)
  simp at this
  linarith

end OMA.A267775Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a267775.main := ⟨OMA.A267775Proof.R, OMA.A267775Proof.G⟩
