import OMAStatements.S_oeis_a186240

/-! The root equation and the generating-function relation give polynomial
certificates for the Euler derivatives. Taking coefficients yields the recurrence. -/

open PowerSeries
open scoped PowerSeries

namespace SqrtRecurrence_oeis_a186240

private noncomputable abbrev XX : PowerSeries ℚ := X

private noncomputable def euler (f : PowerSeries ℚ) : PowerSeries ℚ :=
  XX * derivative ℚ f

private theorem derivativeMul (f g : PowerSeries ℚ) :
    derivative ℚ (f*g) = f*derivative ℚ g + g*derivative ℚ f := by
  simpa only [smul_eq_mul] using (PowerSeries.derivative ℚ).leibniz f g

private theorem eulerMul (f g : PowerSeries ℚ) :
    euler (f*g) = f*euler g + g*euler f := by
  rw [euler, derivativeMul]
  simp only [euler]
  ring

private theorem eulerAdd (f g : PowerSeries ℚ) :
    euler (f+g) = euler f + euler g := by
  simp [euler, mul_add]

private theorem squareEuler {S P : PowerSeries ℚ} (h : S^2 = P) :
    2*P*euler S = euler P*S := by
  have hd := congrArg euler h
  rw [pow_two, eulerMul S S] at hd
  linear_combination S*hd - 2*euler S*h

private theorem coeffEuler (f : PowerSeries ℚ) (j : ℕ) :
    coeff j (euler f) = (j : ℚ) * coeff j f := by
  cases j with
  | zero => simp [euler]
  | succ j =>
    rw [euler, coeff_succ_X_mul, coeff_derivative]
    simp [mul_comm]

private noncomputable def term (a : ℚ) (j : ℕ) : PowerSeries ℚ := C a * XX^j

private theorem coeffTerm (a : ℚ) (j k : ℕ) :
    coeff k (term a j) = if k = j then a else 0 :=
  coeff_C_mul_X_pow a j k

private theorem coeffTermMul (a : ℚ) (j k : ℕ) (f : PowerSeries ℚ) :
    coeff k (term a j * f) = a * (if j ≤ k then coeff (k-j) f else 0) := by
  rw [term, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

private theorem derivativeNumeral (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (ofNat(n) : PowerSeries ℚ) = 0 :=
  (derivative ℚ).map_natCast n

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 10000 in
theorem checked : type_of% @OMA.S_oeis_a186240.main := by

  intro G hInput0 n hn
  have hF : (-1 + G - XX*G - XX^2*G^2 - 3*XX^3*G^3) = 0 := by
    linear_combination hInput0
  have hEuler1 : euler (-1 + G - XX*G - XX^2*G^2 - 3*XX^3*G^3) = (-XX*G - 2*XX^2*G^2 - 9*XX^3*G^3) + (1 - XX - 2*XX^2*G - 9*XX^3*G^2)*euler G := by
    simp only [euler, derivativeMul, derivative_pow, derivative_X, map_add, map_sub,
      map_neg, derivativeNumeral, Derivation.map_one_eq_zero, map_zero]
    norm_num <;> ring
  have hDifferential := congrArg euler hF
  rw [hEuler1, show euler 0 = 0 by simp [euler]] at hDifferential
  have hOrder0 : (1 : PowerSeries ℚ)*G = G := one_mul G
  have hNonzero2 : ((27*XX^9) : PowerSeries ℚ) ≠ 0 := by
    intro heq
    have hh := congrArg (coeff 9) heq
    rw [show ((27*XX^9) : PowerSeries ℚ) = term (27) 9 by
      simp only [term, map_ofNat, map_neg, map_one, map_zero]
      <;> ring] at hh
    simp only [map_add, map_zero, coeffTerm] at hh
    norm_num at hh
  have hOrder1 : (12 - 35*XX - 20*XX^2 - 204*XX^3)*(euler (G)) = (18 - 18*G - 16*XX + 46*XX*G + 6*XX^2*G - 3*XX^2*G^2 + 204*XX^3*G - 78*XX^3*G^2) := by
    apply mul_left_cancel₀ hNonzero2
    linear_combination (-27*XX^9)*((-12 + 23*XX - 2*XX^2 + 21*XX^2*G + 62*XX^3*G + 54*XX^3*G^2 - 48*XX^4*G^2)*hDifferential + (-45*XX^2 - 202*XX^3 - 162*XX^3*G + 144*XX^4*G)*euler G*hF) + (486*XX^9 - 432*XX^10 + 1215*XX^11*G + 5454*XX^12*G + 4374*XX^12*G^2 - 3888*XX^13*G^2)*hF
  have hEuler3 : euler (12 - 35*XX - 20*XX^2 - 204*XX^3) = (-35*XX - 40*XX^2 - 612*XX^3) := by
    conv_lhs => rw [show (12 - 35*XX - 20*XX^2 - 204*XX^3) = term (12) 0 + term (-35) 1 + term (-20) 2 + term (-204) 3 by
      simp only [term, map_ofNat, map_neg, map_one, map_zero]
      <;> ring]
    simp only [euler, term, map_add, map_zero, derivativeMul, derivative_C,
      derivative_X, derivative_pow]
    norm_num <;> simp only [map_ofNat, map_neg, map_one, map_zero] <;> ring
  have hEuler4 : euler (18 - 18*G - 16*XX + 46*XX*G + 6*XX^2*G - 3*XX^2*G^2 + 204*XX^3*G - 78*XX^3*G^2) = (-16*XX + 46*XX*G + 12*XX^2*G - 6*XX^2*G^2 + 612*XX^3*G - 234*XX^3*G^2) + (-18 + 46*XX + 6*XX^2 - 6*XX^2*G + 204*XX^3 - 156*XX^3*G)*euler G := by
    simp only [euler, derivativeMul, derivative_pow, derivative_X, map_add, map_sub,
      map_neg, derivativeNumeral, Derivation.map_one_eq_zero, map_zero]
    norm_num <;> ring
  have hGradient1 := congrArg euler hOrder1
  rw [eulerMul (12 - 35*XX - 20*XX^2 - 204*XX^3) (euler (G)), hEuler3, hEuler4] at hGradient1
  have hNonzero5 : ((-36*XX^3 + 105*XX^4 + 60*XX^5 + 612*XX^6) : PowerSeries ℚ) ≠ 0 := by
    intro heq
    have hh := congrArg (coeff 3) heq
    rw [show ((-36*XX^3 + 105*XX^4 + 60*XX^5 + 612*XX^6) : PowerSeries ℚ) = term (-36) 3 + term (105) 4 + term (60) 5 + term (612) 6 by
      simp only [term, map_ofNat, map_neg, map_one, map_zero]
      <;> ring] at hh
    simp only [map_add, map_zero, coeffTerm] at hh
    norm_num at hh
  have hOrder2 : (144 - 840*XX + 745*XX^2 - 3496*XX^3 + 14680*XX^4 + 8160*XX^5 + 41616*XX^6)*(euler (euler (G))) = (-324 + 324*G + 1548*XX - 1728*XX*G - 220*XX^2 + 1522*XX^2*G + 90*XX^2*G^2 + 10216*XX^3 - 8722*XX^3*G + 1089*XX^3*G^2 - 9792*XX^4 + 21732*XX^4*G - 5670*XX^4*G^2 - 408*XX^5*G - 6348*XX^5*G^2 + 41616*XX^6*G - 47736*XX^6*G^2) := by
    apply mul_left_cancel₀ hNonzero5
    linear_combination (-3*XX^3)*((144 - 840*XX + 745*XX^2 - 3496*XX^3 + 14680*XX^4 + 8160*XX^5 + 41616*XX^6)*hGradient1 - (-420*XX + 745*XX^2 - 5244*XX^3 + 29360*XX^4 + 20400*XX^5 + 124848*XX^6)*hOrder1 + (-216 + 1182*XX - 1178*XX^2 - 72*XX^2*G + 4990*XX^3 - 1662*XX^3*G - 16644*XX^4 + 5580*XX^4*G - 5304*XX^5 + 4344*XX^5*G - 41616*XX^6 + 31824*XX^6*G)*hOrder1) + (216*XX^4 + 10602*XX^5 + 112896*XX^6 - 448272*XX^7 - 434304*XX^8 - 2482272*XX^9)*hF
  have hNonzero6 : ((144 - 840*XX + 745*XX^2 - 3496*XX^3 + 14680*XX^4 + 8160*XX^5 + 41616*XX^6) : PowerSeries ℚ) ≠ 0 := by
    intro heq
    have hh := congrArg (coeff 0) heq
    rw [show ((144 - 840*XX + 745*XX^2 - 3496*XX^3 + 14680*XX^4 + 8160*XX^5 + 41616*XX^6) : PowerSeries ℚ) = term (144) 0 + term (-840) 1 + term (745) 2 + term (-3496) 3 + term (14680) 4 + term (8160) 5 + term (41616) 6 by
      simp only [term, map_ofNat, map_neg, map_one, map_zero]
      <;> ring] at hh
    simp only [map_add, map_zero, coeffTerm] at hh
    norm_num at hh
  have hFinal : term (18) 0 * (G) + term (-76) 1 * (G) + term (-816) 2 * (G) + term (-1392) 3 * (G) + term (-10608) 4 * (G) + term (30) 0 * (euler (G)) + term (363) 1 * (euler (G)) + term (-1890) 2 * (euler (G)) + term (-2116) 3 * (euler (G)) + term (-15912) 4 * (euler (G)) + term (12) 0 * (euler (euler (G))) + term (277) 1 * (euler (euler (G))) + term (-930) 2 * (euler (euler (G))) + term (-724) 3 * (euler (euler (G))) + term (-5304) 4 * (euler (euler (G))) = term (18) 0 + term (-16) 1 := by
    apply mul_left_cancel₀ hNonzero6
    simp only [term, map_ofNat, map_neg, map_one, map_zero]
    linear_combination (2592 - 26064*XX - 40254*XX^2 + 365444*XX^3 - 436256*XX^4 + 9757616*XX^5 - 14886480*XX^6 + 6829632*XX^7 - 201042816*XX^8 - 144490752*XX^9 - 441462528*XX^10)*hOrder0 + (360 + 3306*XX - 35985*XX^2 + 27378*XX^3 - 153136*XX^4 + 984800*XX^5 + 749904*XX^6 + 3246048*XX^7)*hOrder1 + (12 + 277*XX - 930*XX^2 - 724*XX^3 - 5304*XX^4)*hOrder2
  have hCoefficients := congrArg (coeff n) hFinal
  have hlo0 : 0 ≤ n := by omega
  have hlo1 : 1 ≤ n := by omega
  have hlo2 : 2 ≤ n := by omega
  have hlo3 : 3 ≤ n := by omega
  have hlo4 : 4 ≤ n := by omega
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  simp only [map_add, map_zero, coeffTermMul, coeffTerm, coeffEuler, if_true, if_false, Nat.sub_zero, hlo0, hlo1, hlo2, hlo3, hlo4, hne0, hne1, Nat.cast_sub hlo1, Nat.cast_sub hlo2, Nat.cast_sub hlo3, Nat.cast_sub hlo4, Nat.cast_ofNat] at hCoefficients
  linear_combination ((1 : ℚ))*hCoefficients

end SqrtRecurrence_oeis_a186240

theorem OMA.solution : type_of% @OMA.S_oeis_a186240.main :=
  SqrtRecurrence_oeis_a186240.checked
