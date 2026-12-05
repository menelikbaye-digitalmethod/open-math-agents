import OMAStatements.S_oeis_a001498

/- Sergei N. Gladkovskii conjectured this generating function for the
   Bessel-polynomial triangle in November 2013. Philippe Flajolet gives
   the odd double-factorial fraction in Combinatorial aspects of continued
   fractions, Theorem 2(ii)(b), page 140. Alan D. Sokal and Jiang Zeng
   state the same identity in equation 4.1 of their work on permutation
   statistics. We prove its required specialization coefficient by coefficient. -/

namespace BesselCF

/-- Coefficients of the auxiliary series indexed by the tail of the fraction. -/
def weight (k m : ℕ) : ℚ :=
  (k.ascFactorial (2 * m) : ℚ) / ((2 : ℚ) ^ m * (m.factorial : ℚ))

/-- The factor of the substitution that depends only on the row variable. -/
noncomputable def v : PowerSeries ℚ :=
  PowerSeries.X * (PowerSeries.invOneSubPow ℚ 2).val

/-- The auxiliary series after substituting the two board variables. -/
noncomputable def fam (k : ℕ) : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun m => PowerSeries.C (weight k m) * v ^ m

end BesselCF

namespace BesselCF

theorem weight_zero (k : ℕ) : weight k 0 = 1 := by
  simp [weight]

theorem weight_zero_succ (m : ℕ) : weight 0 (m+1) = 0 := by
  simp [weight, show 2*(m+1) = (2*m+1)+1 by omega, Nat.zero_ascFactorial]

private theorem peel_asc (k m : ℕ) :
    k.ascFactorial (m+1) = k * (k+1).ascFactorial m := by
  rw [Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]

theorem weight_step (k m : ℕ) :
    weight (k+1) (m+1) - weight k (m+1) = ((k+1 : ℕ) : ℚ) * weight (k+2) m := by
  have hlen : 2*(m+1) = (2*m+1)+1 := by omega
  have ha : (k+1).ascFactorial (2*(m+1)) =
      ((k+1)+(2*m+1)) * ((k+1) * (k+2).ascFactorial (2*m)) := by
    rw [hlen, Nat.ascFactorial_succ, peel_asc (k+1) (2*m)]
  have hb : k.ascFactorial (2*(m+1)) =
      k * ((k+1) * (k+2).ascFactorial (2*m)) := by
    rw [hlen, peel_asc k (2*m+1), peel_asc (k+1) (2*m)]
  unfold weight
  rw [ha, hb, pow_succ, Nat.factorial_succ]
  push_cast
  have hm : (m.factorial : ℚ) ≠ 0 := by positivity
  have hm' : (m : ℚ) + 1 ≠ 0 := by positivity
  field_simp
  ring

end BesselCF

namespace BesselCF

open PowerSeries

theorem fam_const (k : ℕ) : PowerSeries.constantCoeff (fam k) = 1 := by
  simp [fam, PowerSeries.constantCoeff_mk, weight_zero]

theorem fam_zero : fam 0 = 1 := by
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simp [fam, weight_zero]
  | succ m => simp [fam, weight_zero_succ]

theorem fam_step (k : ℕ) : fam (k+1) - fam k =
    ((k+1 : ℕ) : PowerSeries (PowerSeries ℚ)) * PowerSeries.C v *
      PowerSeries.X * fam (k+2) := by
  have hcast : ((k+1 : ℕ) : PowerSeries (PowerSeries ℚ)) =
      PowerSeries.C ((k+1 : ℕ) : PowerSeries ℚ) := (map_natCast _ _).symm
  have hshift : ((k+1 : ℕ) : PowerSeries (PowerSeries ℚ)) * PowerSeries.C v *
      PowerSeries.X * fam (k+2) =
      PowerSeries.X * (PowerSeries.C (((k+1 : ℕ) : PowerSeries ℚ) * v) * fam (k+2)) := by
    rw [hcast, map_mul]
    ring
  rw [hshift]
  apply PowerSeries.ext
  intro m
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, fam, weight_zero]
  | succ m =>
    simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      fam, PowerSeries.coeff_mk]
    rw [← sub_mul, ← map_sub, weight_step, map_mul, map_natCast, pow_succ]
    ring

end BesselCF

namespace BesselCF

open PowerSeries OMA.S_oeis_a001498

private theorem column_coeff (m : ℕ) :
    (mk fun n => besselCoeff n m : PowerSeries ℚ) =
      C (weight 1 m) * (X ^ m * (invOneSubPow ℚ (2 * m + 1)).val) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_mk, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : m ≤ n
  · rw [if_pos h, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]
    rw [show 2 * m + (n - m) = n + m by omega]
    have hchoose := Nat.choose_mul_factorial_mul_factorial
      (n := n + m) (k := 2 * m) (by omega)
    rw [show n + m - 2 * m = n - m by omega] at hchoose
    have hq : (((n + m).choose (2 * m) : ℕ) : ℚ) *
        ((2 * m).factorial : ℚ) * ((n - m).factorial : ℚ) = ((n + m).factorial : ℚ) := by
      exact_mod_cast hchoose
    rw [besselCoeff, if_pos h, weight, Nat.one_ascFactorial, ← hq]
    field_simp
  · simp [besselCoeff, h]

private theorem inv_square_pow (m : ℕ) :
    (invOneSubPow ℚ 2).val ^ m = (invOneSubPow ℚ (2 * m)).val := by
  induction m with
  | zero => simp [invOneSubPow_zero]
  | succ m ih =>
    rw [pow_succ, ih, Nat.mul_succ, invOneSubPow_add]
    rfl

theorem column_base :
    (1 - C X) * besselGF = fam 1 := by
  rw [show (1 - C X : PowerSeries (PowerSeries ℚ)) = C (1 - X) by
    rw [map_sub, map_one]]
  apply PowerSeries.ext
  intro m
  rw [coeff_C_mul, besselGF, fam, coeff_mk, coeff_mk, column_coeff, v, mul_pow, inv_square_pow]
  have hc : (1 - X) * (invOneSubPow ℚ (2 * m + 1)).val =
      (invOneSubPow ℚ (2 * m)).val := by
    simpa only [pow_one] using
      one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val ℚ (2 * m) 1
  calc
    _ = C (weight 1 m) * (X ^ m * ((1 - X) * (invOneSubPow ℚ (2 * m + 1)).val)) := by ring
    _ = _ := by rw [hc]

end BesselCF

namespace BesselCF

open PowerSeries

/-- In the outer coefficient ring the substitution satisfies (1-x)² v = x. -/
private theorem clear_substitution :
    (1 - C X : PowerSeries (PowerSeries ℚ)) ^ 2 * C v = C X := by
  have hu : (1 - X : PowerSeries ℚ) ^ 2 * (invOneSubPow ℚ 2).val = 1 := by
    rw [← invOneSubPow_inv_eq_one_sub_pow]
    exact (invOneSubPow ℚ 2).inv_val
  have hv : (1 - X : PowerSeries ℚ) ^ 2 * v = X := by
    calc
      _ = X * ((1 - X) ^ 2 * (invOneSubPow ℚ 2).val) := by unfold v; ring
      _ = X := by rw [hu, mul_one]
  simpa only [map_mul, map_pow, map_sub, map_one] using congrArg (C (R := PowerSeries ℚ)) hv

/-- Consecutive auxiliary series give the successive tails by taking their quotient. -/
private noncomputable def tail (k : ℕ) :=
  fam (k + 1) * (fam k).invOfUnit 1

private theorem tail_mul (k : ℕ) : tail k * fam k = fam (k + 1) := by
  rw [tail, mul_assoc, invOfUnit_mul _ 1 (fam_const k), mul_one]

private theorem fraction_step (k : ℕ) :
    tail k * ((1 - C X) ^ 2 - ((k + 1 : ℕ) : PowerSeries (PowerSeries ℚ)) *
      C X * X * tail (k + 1)) = (1 - C X) ^ 2 := by
  let a : PowerSeries (PowerSeries ℚ) := (1 - C X) ^ 2
  let c : PowerSeries (PowerSeries ℚ) := (k + 1 : ℕ)
  have hx : a * C v = C X := clear_substitution
  have hf : fam k ≠ 0 := by
    intro hz
    have h := fam_const k
    rw [hz, map_zero] at h
    exact zero_ne_one h
  have hstep : a * (fam (k + 1) - fam k) = c * C X * X * fam (k + 2) := by
    rw [fam_step, ← hx]
    dsimp only [c]
    ring
  change tail k * (a - c * C X * X * tail (k+1)) = a
  apply mul_right_cancel₀ hf
  calc
    _ = a * (tail k * fam k) -
          c * C X * X * (tail (k+1) * (tail k * fam k)) := by ring
    _ = a * fam (k+1) - c * C X * X * fam (k+2) := by rw [tail_mul k, tail_mul (k+1)]
    _ = a * fam k := by linear_combination hstep

end BesselCF

theorem OMA.solution : type_of% @OMA.S_oeis_a001498.main := by
  refine ⟨BesselCF.tail, BesselCF.fraction_step, ?_⟩
  have ht := BesselCF.tail_mul 0
  rw [BesselCF.fam_zero, mul_one] at ht
  exact BesselCF.column_base.trans ht.symm
