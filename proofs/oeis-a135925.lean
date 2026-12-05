import OMAStatements.S_oeis_a135925
import Mathlib
open PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a135925.main := by
  intro S G h1 _ h2 n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have z (k : ℕ) [k.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat k) = 0 := Derivation.map_natCast _ k
  have hD : (1)*G = 16*X - 216*X^2 + 1056*X^3 - 2152*X^4 + 1240*X^5 + 1024*X^6 - 824*X^7 - 160*X^8 + 16*X^9 + (-16*X + 184*X^2 - 720*X^3 + 1016*X^4 - 72*X^5 - 640*X^6 + 72*X^7 + 48*X^8)*S := by
    linear_combination (1)*h2 + (-1 + 24*X - 161*X^2 + 405*X^3 - 306*X^4 - 165*X^5 + 188*X^6 + 32*X^7 + (2 - 24*X + 94*X^2 - 134*X^3 + 20*X^4 + 70*X^5 - 12*X^6)*S + (-1 + 8*X - 21*X^2 + 17*X^3 + 6*X^4 - 9*X^5)*S^2)*h1
  have e1 := congrArg (d⁄dX ℚ) h1
  have e2 := congrArg (d⁄dX ℚ) hD
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at e1 e2
  have h : d⁄dX ℚ G * (-2*X + 31*X^2 - 182*X^3 + 487*X^4 - 517*X^5 - 44*X^6 + 329*X^7 - 30*X^8 - 24*X^9) + G * (2 - 58*X + 500*X^2 - 1768*X^3 + 2331*X^4 + 282*X^5 - 2143*X^6 + 222*X^7 + 204*X^8) = 160*X^6 - 2048*X^7 + 8352*X^8 - 7104*X^9 - 22912*X^10 + 23424*X^11 + 35872*X^12 - 10624*X^13 - 28512*X^14 - 13696*X^15 - 2688*X^16 - 192*X^17 :=
    mul_left_cancel₀ (show (16 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-32*X + 496*X^2 - 2912*X^3 + 7792*X^4 - 8272*X^5 - 704*X^6 + 5264*X^7 - 480*X^8 - 384*X^9)*e2 - (-32 + 928*X - 8000*X^2 + 28288*X^3 - 37296*X^4 - 4512*X^5 + 34288*X^6 - 3552*X^7 - 3264*X^8)*hD + (256*X^2 - 5888*X^3 + 56896*X^4 - 297472*X^5 + 894592*X^6 - 1469056*X^7 + 898112*X^8 + 800256*X^9 - 1381312*X^10 + 169344*X^11 + 496768*X^12 - 99072*X^13 - 56256*X^14 + 6912*X^15 + 2304*X^16)*(S*e1 - 2*d⁄dX ℚ S*h1))
  have d1 := congrArg (d⁄dX ℚ) h
  simp [Derivation.leibniz, Derivation.leibniz_pow, z] at d1
  have h : (d⁄dX ℚ) (d⁄dX ℚ G) * (30715031990396*X^2 - 291262905844111*X^3 + 805570866653979*X^4 - 393057731655406*X^5 - 539125155360312*X^6) + d⁄dX ℚ G * (-402839205741004*X + 3871921961915520*X^2 - 10908349380844896*X^3 + 5543128323534662*X^4 + 7817032085282484*X^5) + G * (402839205741004 - 8480945375678382*X + 34105003812730494*X^2 - 22430197569055514*X^3 - 32075544070681224*X^4) = 17483921103890240*X^6 - 96203187527862528*X^7 + 26860851665524032*X^8 + 267411638401515712*X^9 + 107522236010828544*X^10 - 82029355854002112*X^11 - 56627815207112768*X^12 - 8628263825301312*X^13 :=
    mul_left_cancel₀ (show (-2 + 23*X - 90*X^2 + 127*X^3 - 9*X^4 - 80*X^5 + 9*X^6 + 6*X^7 : ℚ⟦X⟧) ≠ 0 from fun h => by simpa [← map_ofNat (C : ℚ →+* _)] using congrArg constantCoeff h) (by linear_combination (-402839205741004 + 2321995202932296*X - 1957174124880766*X^2 - 2021648665740660*X^3)*h + (30715031990396*X - 168402777882527*X^2 + 131959755123871*X^3 + 134781288840078*X^4)*d1)
  have h := congrArg (coeff (m+14)) h
  simp [pow_succ, mul_sub, mul_add, ← mul_assoc, coeff_succ_mul_X, coeff_X, coeff_derivative, ← map_ofNat (C : ℚ →+* _)] at h ⊢
  linarith
