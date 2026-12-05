import OMAStatements.S_oeis_a002660

open OMA.S_oeis_a002660 PowerSeries Finset in
theorem OMA.solution : type_of% @OMA.S_oeis_a002660.main := by
  intro n _
  let b (d : ℕ) : ℚ := if d ≤ 3 then (d : ℚ)^2 else 3*d
  have h : mk b * (1-X)^2 = (X+2*X^2+2*X^3-2*X^4 : PowerSeries ℚ) := by
    ring_nf
    ext j
    rcases j with _ | _ | _ | _ | _ | _ | j <;>
      simp +arith [coeff_mul_X_pow', coeff_X_pow, coeff_X, ← map_ofNat C, coeff_mul_C, b] <;> ring
  rw [G, ← h, mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]
  simp only [a, coeff_mk, sum_filter]
  push_cast
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  dsimp [b]
  split_ifs <;> first | omega | ring
