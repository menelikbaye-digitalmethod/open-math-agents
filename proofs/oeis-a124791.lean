import OMAStatements.S_oeis_a124791

-- Problem: A124791: Row sums of number triangle A124790.
-- Credit: @ceejcake

/-! Summing the columns gives the g.f. G of the row sums: (1 - x^2 M) G = 1 + x S. With the closed
forms of M and S this becomes x(1+x) G = 1 - Q. Differentiating this and Q^2 = 1-2x-3x^2 gives the
first order equation x(1+x)^2(1-3x) G' + (1+x-3x^2-3x^3) G = 1 + 3x, and the recurrence is its
coefficient of x^n for n ≥ 3. -/

namespace A124791Aux

open PowerSeries

noncomputable def col (M S : ℚ⟦X⟧) (k : ℕ) : ℚ⟦X⟧ := X ^ k * S ^ (k % 2) * M ^ (k / 2)

theorem col_coeff (M S : ℚ⟦X⟧) {m k : ℕ} (h : m < k) : coeff m (col M S k) = 0 := by
  unfold col
  rw [mul_assoc, coeff_X_pow_mul', if_neg (by omega)]

theorem sum_col (M S : ℚ⟦X⟧) (N : ℕ) :
    ∑ k ∈ Finset.range (2 * N), col M S k = (1 + X * S) * ∑ j ∈ Finset.range N, (X ^ 2 * M) ^ j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have h1 : (2 * N) % 2 = 0 := by omega
    have h2 : (2 * N) / 2 = N := by omega
    have h3 : (2 * N + 1) % 2 = 1 := by omega
    have h4 : (2 * N + 1) / 2 = N := by omega
    simp only [col, h1, h2, h3, h4]
    ring

theorem gf_rel (M S : ℚ⟦X⟧) :
    (1 - X ^ 2 * M) * PowerSeries.mk (OMA.S_oeis_a124791.a M S) = 1 + X * S := by
  ext n
  set G := PowerSeries.mk (OMA.S_oeis_a124791.a M S) with hG
  set F := ∑ k ∈ Finset.range (2 * (n + 1)), col M S k with hF
  have hdiff : X ^ (n + 1) ∣ G - F := by
    rw [X_pow_dvd_iff]
    intro m hm
    rw [map_sub, hG, hF, coeff_mk, map_sum, sub_eq_zero]
    unfold OMA.S_oeis_a124791.a OMA.S_oeis_a124791.T
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [Finset.mem_range] at hk
      exact col_coeff M S (by omega)
  have hF2 : (1 - X ^ 2 * M) * F = (1 + X * S) - (1 + X * S) * (X ^ 2 * M) ^ (n + 1) := by
    rw [hF, sum_col]
    have := mul_neg_geom_sum (X ^ 2 * M) (n + 1)
    linear_combination (1 + X * S) * this
  obtain ⟨c, hc⟩ := hdiff
  have hG2 : G = F + X ^ (n + 1) * c := by rw [← hc]; ring
  have e : (1 - X ^ 2 * M) * G = (1 + X * S) +
      X ^ (n + 1) * ((1 - X ^ 2 * M) * c - (1 + X * S) * X ^ (n + 1) * M ^ (n + 1)) := by
    rw [hG2, mul_add, hF2]
    ring
  rw [e, map_add, coeff_X_pow_mul', if_neg (by omega), add_zero]

theorem cnum (n : ℕ) [n.AtLeastTwo] :
    constantCoeff (OfNat.ofNat n : ℚ⟦X⟧) = (OfNat.ofNat n : ℚ) := map_ofNat constantCoeff n

theorem gq (Q M S G : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hM : (1 - X + Q) * M = 2)
    (hS : 2 * X * (1 + X) * S = 1 + X - Q) (hG : (1 - X ^ 2 * M) * G = 1 + X * S) :
    X * (1 + X) * G = 1 - Q := by
  have h : ((4 : ℚ⟦X⟧) * (1 - X ^ 2 * M)) * (X * (1 + X) * G - (1 - Q)) = 0 := by
    linear_combination 4 * X * (1 + X) * hG + 2 * X * hS + (1 - Q) * (1 - X - Q) * hM +
      ((1 - Q) * M + 2) * hQ
  have h4 : (4 : ℚ⟦X⟧) * (1 - X ^ 2 * M) ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, cnum 4] at this
    simp at this
  have := (mul_eq_zero.mp h).resolve_left h4
  linear_combination this

theorem dnum (n : ℕ) [n.AtLeastTwo] : derivative ℚ (OfNat.ofNat n : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

theorem ode (Q G : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hQ0 : coeff 0 Q = 1)
    (hG : X * (1 + X) * G = 1 - Q) :
    (X - X ^ 2 - 5 * X ^ 3 - 3 * X ^ 4) * derivative ℚ G + (1 + X - 3 * X ^ 2 - 3 * X ^ 3) * G =
      1 + 3 * X := by
  have d2 : derivative ℚ (2 : ℚ⟦X⟧) = 0 := dnum 2
  have d3 : derivative ℚ (3 : ℚ⟦X⟧) = 0 := dnum 3
  have hd : (1 + 2 * X) * G + X * (1 + X) * derivative ℚ G = - derivative ℚ Q := by
    have h0 := congrArg (derivative ℚ) hG
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, Derivation.map_one_eq_zero,
      derivative_X] at h0
    linear_combination h0
  have hQd : 2 * Q * derivative ℚ Q = -2 - 6 * X := by
    have hQQ : Q * Q = 1 - 2 * X - 3 * (X * X) := by linear_combination hQ
    have h0 := congrArg (derivative ℚ) hQQ
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, Derivation.map_one_eq_zero,
      derivative_X, d2, d3] at h0
    linear_combination h0
  have h : (2 * Q) * ((X - X ^ 2 - 5 * X ^ 3 - 3 * X ^ 4) * derivative ℚ G +
      (1 + X - 3 * X ^ 2 - 3 * X ^ 3) * G - (1 + 3 * X)) = 0 := by
    linear_combination 2 * Q * (1 - 3 * X) * (1 + X) * hd + 2 * Q * (1 + 3 * X) * hG -
      2 * (1 + 3 * X) * hQ - (1 - 2 * X - 3 * X ^ 2) * hQd
  have h2 : (2 : ℚ⟦X⟧) * Q ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, cnum 2, ← coeff_zero_eq_constantCoeff_apply,
      hQ0] at this
    norm_num at this
  have := (mul_eq_zero.mp h).resolve_left h2
  linear_combination this

theorem coeffXd (G : ℚ⟦X⟧) (k : ℕ) : coeff k (X * derivative ℚ G) = (k : ℚ) * coeff k G := by
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem rec (Q G : ℚ⟦X⟧) (hQ : Q ^ 2 = 1 - 2 * X - 3 * X ^ 2) (hQ0 : coeff 0 Q = 1)
    (hG : X * (1 + X) * G = 1 - Q) (m : ℕ) :
    ((m : ℚ) + 4) * coeff (m + 3) G + (-(m : ℚ) - 1) * coeff (m + 2) G +
      (-5 * (m : ℚ) - 8) * coeff (m + 1) G + (-3 * (m : ℚ) - 3) * coeff m G = 0 := by
  have h := ode Q G hQ hQ0 hG
  set H := X * derivative ℚ G with hH
  have hC : H - X ^ 1 * H - C 5 * (X ^ 2 * H) - C 3 * (X ^ 3 * H) + G + X ^ 1 * G -
      C 3 * (X ^ 2 * G) - C 3 * (X ^ 3 * G) = 1 + C 3 * X := by
    simp only [map_ofNat]
    linear_combination h
  have hc := congrArg (coeff (m + 3)) hC
  have e1 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 1 * F) = coeff (m + 2) F := fun F =>
    coeff_X_pow_mul F 1 (m + 2)
  have e2 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 2 * F) = coeff (m + 1) F := fun F =>
    coeff_X_pow_mul F 2 (m + 1)
  have e3 : ∀ F : ℚ⟦X⟧, coeff (m + 3) (X ^ 3 * F) = coeff m F := fun F =>
    coeff_X_pow_mul F 3 m
  have r1 : coeff (m + 3) (1 + C 3 * X : ℚ⟦X⟧) = 0 := by
    rw [map_add, coeff_C_mul, coeff_X, coeff_one]
    simp
  simp only [map_add, map_sub, coeff_C_mul, e1, e2, e3, r1, hH, coeffXd] at hc
  push_cast at hc
  linear_combination hc

end A124791Aux

theorem OMA.solution : type_of% @OMA.S_oeis_a124791.main := by
  intro Q M S hQ hQ0 hM hS n hn
  have h1 := A124791Aux.gf_rel M S
  have h2 := A124791Aux.gq Q M S _ hQ hM hS h1
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have r := A124791Aux.rec Q _ hQ hQ0 h2 m
  simp only [PowerSeries.coeff_mk] at r
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega,
    show m + 3 - 3 = m by omega]
  push_cast
  linear_combination r
