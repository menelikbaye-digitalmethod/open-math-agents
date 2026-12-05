import OMAStatements.S_oeis_a294115

open PowerSeries OMA.S_oeis_a294115

private noncomputable abbrev seriesD : Derivation ℚ ℚ⟦X⟧ ℚ⟦X⟧ := PowerSeries.derivative ℚ

private theorem geometric : (1 + X : ℚ⟦X⟧) * seriesD (PowerSeries.log ℚ) = 1 := by
  rw [PowerSeries.deriv_log]
  ext n
  cases n with
  | zero => simp [add_mul]
  | succ n =>
    simp [add_mul, coeff_succ_X_mul, pow_succ]

private theorem substCC {R : ℚ⟦X⟧} (hR : constantCoeff R = 0) (F : ℚ⟦X⟧) :
    constantCoeff (F.subst R) = constantCoeff F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (HasSubst.of_constantCoeff_zero' hR)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, hR, zero_pow hd]
    simp

private theorem seriesOneSub {F : ℚ⟦X⟧} (hF : HasSubst F) :
    (1 : ℚ⟦X⟧).subst F = 1 := by
  rw [← coe_substAlgHom hF, map_one]

private theorem seriesLogRule (F : ℚ⟦X⟧) (hF : constantCoeff F = 1) :
    F * seriesD (logOf F) = seriesD F := by
  have hsub : HasSubst (F - 1) := HasSubst.of_constantCoeff_zero' (by simp [hF])
  have he := congrArg (fun H : ℚ⟦X⟧ => H.subst (F - 1)) geometric
  rw [subst_mul hsub, subst_add hsub] at he
  simp [subst_X hsub, seriesOneSub hsub] at he
  rw [logOf_eq, derivative_subst hsub, map_sub, derivative_one, sub_zero, ← mul_assoc, he, one_mul]

private theorem expDeriv (F : ℚ⟦X⟧) (hF : constantCoeff F = 0) :
    seriesD ((PowerSeries.exp ℚ).subst F) = (PowerSeries.exp ℚ).subst F * seriesD F := by
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' hF), derivative_exp]

private theorem odeUnique {A B P : ℚ⟦X⟧}
    (hA : seriesD A = A * P) (hB : seriesD B = B * P) (hc : constantCoeff A = constantCoeff B) : A = B := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simpa [coeff_zero_eq_constantCoeff] using hc
    | succ n =>
      have hprod : coeff n (A * P) = coeff n (B * P) := by
        rw [coeff_mul, coeff_mul]
        apply Finset.sum_congr rfl
        intro ij hij
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        rw [ih ij.1 (by omega)]
      have ha := congrArg (coeff n) hA
      have hb := congrArg (coeff n) hB
      rw [coeff_derivative, hprod] at ha
      rw [coeff_derivative] at hb
      have hpos : (0 : ℚ) < n + 1 := by positivity
      exact mul_right_cancel₀ hpos.ne' (ha.trans hb.symm)

private theorem weightedRescale (a b : ℚ) :
    weighted (rescale (-b) (PowerSeries.exp ℚ) - rescale (-a) (PowerSeries.exp ℚ)) =
      logOf (linear a) - logOf (linear b) := by
  have hlog (c : ℚ) : logOf (linear c) = rescale c (PowerSeries.log ℚ) := by
    rw [logOf_eq, linear, add_sub_cancel_left]
    rw [rescale_eq_subst, smul_eq_C_mul]
  rw [hlog a, hlog b]
  ext n
  cases n with
  | zero => simp only [weighted, map_sub, coeff_rescale, coeff_log, coeff_mk, if_true, mul_zero, sub_self]
  | succ n =>
    simp only [weighted, coeff_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, map_sub,
      coeff_rescale, coeff_exp, coeff_log, Algebra.algebraMap_self, RingHom.id_apply]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, neg_pow, neg_pow, pow_succ (-1)]
    have hf : (n.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a294115.main := by
  intro m G R hG hR hinv
  have hGs : constantCoeff G = 1 := by
    rw [hG]
    simp
  have hs : HasSubst R := HasSubst.of_constantCoeff_zero' hR
  let F : ℚ⟦X⟧ := G.subst R
  have hF : constantCoeff F = 1 := (substCC hR G).trans hGs
  have hlg : logOf F = X := by
    unfold logOf at hinv ⊢
    unfold F
    rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' (by simp [hGs])) hs,
      subst_sub hs, seriesOneSub hs] at hinv
    exact hinv
  have hFexp : F = PowerSeries.exp ℚ := by
    apply exp_unique_of_derivative_eq_self _ hF
    have h := seriesLogRule F hF
    simpa [hlg] using h.symm
  have hEq : F = 1 + R * F^m := by
    have h := congrArg (fun S : ℚ⟦X⟧ => S.subst R) hG
    change G.subst R = (1 + X * G^m : ℚ⟦X⟧).subst R at h
    rw [subst_add hs, subst_mul hs, subst_pow hs, subst_X hs, seriesOneSub hs] at h
    exact h
  let a : ℚ := m
  let b : ℚ := a - 1
  let Ec := fun c : ℚ => rescale c (PowerSeries.exp ℚ)
  have hm : F^m = Ec a := by rw [hFexp]; exact exp_pow_eq_rescale_exp m
  have hcancel : Ec a * Ec (-a) = 1 := by
    simp [Ec, exp_mul_exp_eq_exp_add]
  have hRval : R = Ec (-b) - Ec (-a) := by
    have hd : F - 1 = R * Ec a := by rw [hEq, add_sub_cancel_left, hm]
    have hpos : PowerSeries.exp ℚ * Ec (-a) = Ec (-b) := by
      change PowerSeries.exp ℚ * rescale (-a) (PowerSeries.exp ℚ) =
        rescale (-b) (PowerSeries.exp ℚ)
      have hb : (1 : ℚ) + -a = -b := by dsimp [b]; ring
      simpa [rescale_one, hb] using
        (exp_mul_exp_eq_exp_add (1 : ℚ) (-a))
    calc
      R = (R * Ec a) * Ec (-a) := by rw [mul_assoc, hcancel, mul_one]
      _ = (F - 1) * Ec (-a) := by rw [hd]
      _ = Ec (-b) - Ec (-a) := by rw [hFexp, sub_mul, one_mul, hpos]
  have hW := weightedRescale a b
  have hWcc : constantCoeff (weighted R) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp only [weighted, coeff_mk, if_true]
  let U := linear a
  let V := linear b
  let E := output R
  have hu : constantCoeff U = 1 := by simp [U, linear]
  have hv : constantCoeff V = 1 := by simp [V, linear]
  have he : constantCoeff E = 1 := (substCC hWcc _).trans constantCoeff_exp
  have hw : weighted R = logOf U - logOf V := hRval ▸ hW
  have hE : seriesD E = E * (seriesD (logOf U) - seriesD (logOf V)) := by
    unfold E output
    rw [expDeriv _ hWcc, hw, map_sub]
  apply odeUnique (P := seriesD (logOf U))
  · change seriesD (E * V) = _
    rw [Derivation.leibniz, hE, ← seriesLogRule V hv, smul_eq_mul, smul_eq_mul]
    ring
  · exact (seriesLogRule U hu).symm
  · change constantCoeff (E * V) = constantCoeff U
    simp [he,hv,hu]
