import OMAStatements.S_oeis_a162972
open OMA.S_oeis_a162972 PowerSeries

namespace OMA_A162972_Proof

noncomputable def E (n : ℕ) : ℚ := coeff n expNeg
noncomputable def L (n : ℕ) : ℚ := coeff n logOneSub
noncomputable def P (n : ℕ) : ℚ := coeff n (expNeg * logOneSub)
noncomputable def Q (n : ℕ) : ℚ := coeff n (expNeg * geom)
noncomputable def F (n : ℕ) : ℚ := coeff n egf

noncomputable def d (n : ℕ) : ℚ := (n.factorial : ℚ) * E n
noncomputable def l (n : ℕ) : ℚ := (n.factorial : ℚ) * L n
noncomputable def p (n : ℕ) : ℚ := (n.factorial : ℚ) * P n
noncomputable def q (n : ℕ) : ℚ := (n.factorial : ℚ) * Q n

theorem geom_eq : geom = 1 + X * geom := by
  ext n
  cases n <;> simp [geom, coeff_succ_X_mul]

theorem d_eq (n : ℕ) : d n = (-1) ^ n := by
  unfold d E expNeg
  rw [coeff_mk]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  field_simp

theorem dexp : d⁄dX ℚ expNeg = -expNeg := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [expNeg, coeff_mk]
  rw [Nat.factorial_succ]
  have : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem dlog : d⁄dX ℚ logOneSub = -geom := by
  ext n
  rw [coeff_derivative, map_neg]
  simp only [logOneSub, geom, coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast
  field_simp

theorem P_rel (n : ℕ) : ((n : ℚ) + 1) * P (n + 1) = -P n - Q n := by
  have h := congrArg (coeff n) ((d⁄dX ℚ).leibniz expNeg logOneSub)
  rw [coeff_derivative, dlog, dexp] at h
  simp only [smul_eq_mul, map_add, mul_neg, map_neg] at h
  unfold P Q
  linarith [h, show coeff n (logOneSub * expNeg) = coeff n (expNeg * logOneSub) by rw [mul_comm]]

theorem Q_rel (n : ℕ) : Q (n + 1) = Q n + E (n + 1) := by
  unfold Q E
  conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
  ring

theorem F_rel (n : ℕ) : F (n + 1) = F n + E n + P (n + 1) - L (n + 1) := by
  unfold F E P L egf
  conv_lhs => rw [geom_eq, mul_add, mul_one, map_add, mul_left_comm, coeff_succ_X_mul]
  simp only [map_add, map_sub, sub_mul, one_mul, coeff_succ_X_mul]
  ring

theorem L_succ (n : ℕ) : L (n + 1) = -1 / ((n : ℚ) + 1) := by
  unfold L logOneSub
  rw [coeff_mk, if_neg (Nat.succ_ne_zero n)]
  push_cast; ring

theorem ra (j : ℕ) : a (j + 1) = ((j : ℚ) + 1) * a j + ((j : ℚ) + 1) * d j + p (j + 1) - l (j + 1) := by
  have h := F_rel j
  unfold F at h
  unfold a d p l
  rw [h, Nat.factorial_succ]
  push_cast
  ring

theorem rp (j : ℕ) : p (j + 1) = -p j - q j := by
  have h := P_rel j
  unfold p q
  rw [Nat.factorial_succ]
  push_cast
  linear_combination (j.factorial : ℚ) * h

theorem rq (j : ℕ) : q (j + 1) = ((j : ℚ) + 1) * q j + d (j + 1) := by
  have h := Q_rel j
  unfold q d
  rw [h, Nat.factorial_succ]
  push_cast
  ring

theorem rd (j : ℕ) : d (j + 1) = -d j := by
  rw [d_eq, d_eq]; ring

theorem rl (j : ℕ) : l (j + 2) = ((j : ℚ) + 1) * l (j + 1) := by
  unfold l
  rw [L_succ, L_succ, Nat.factorial_succ (j + 1)]
  push_cast
  field_simp

theorem sol : type_of% @main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  simp only [Nat.reduceSubDiff, ra, rp, rq, rd, rl]
  push_cast
  ring

end OMA_A162972_Proof


theorem OMA.solution : type_of% @OMA.S_oeis_a162972.main := OMA_A162972_Proof.sol
