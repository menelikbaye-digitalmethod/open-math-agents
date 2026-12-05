import OMAStatements.S_oeis_a001518
import Mathlib

-- Peter Bala's generating function identity; alternative square invariants.
-- Differential equations as in incumbent d7347cbc4f4dcc9a4e2aa23e57cfd9f38f377120.
open PowerSeries Finset OMA.S_oeis_a001518

private theorem const (V : PowerSeries ℚ) (h : derivative ℚ V = 0)
    (h0 : coeff 0 V=0) : V=0 := by
  ext (_ | n)
  · simpa using h0
  · have e := congrArg (coeff n) h
    rw [coeff_derivative,map_zero] at e
    exact (mul_eq_zero.mp e).resolve_right (by positivity)

private theorem square (N D G : PowerSeries ℚ)
    (hD : derivative ℚ D=N)
    (hN : derivative ℚ N=3*N+D+6*(X*derivative ℚ N))
    (hG : derivative ℚ G=3*G+6*(X*derivative ℚ G))
    (h0 : constantCoeff N=1) (h1 : constantCoeff D=1) (h2 : constantCoeff G=1) : N=G*D := by
  have d3 : derivative ℚ (3 : PowerSeries ℚ)=0 := by simp [←map_ofNat C 3]
  have d6 : derivative ℚ (6 : PowerSeries ℚ)=0 := by simp [←map_ofNat C 6]
  have a : (1-6*X)*N*N-D*D=0 := by
    apply const
    · simp only [map_sub,Derivation.leibniz,smul_eq_mul,derivative_one,d6,derivative_X,hD]
      linear_combination 2*N*hN
    · rw [coeff_zero_eq_constantCoeff_apply]
      simp [h0,h1]
  have b : (1-6*X)*G*G-1=0 := by
    apply const
    · simp only [map_sub,Derivation.leibniz,smul_eq_mul,derivative_one,d6,derivative_X]
      linear_combination 2*G*hG
    · rw [coeff_zero_eq_constantCoeff_apply]
      simp [h2]
  have c : (N-G*D)*(N+G*D)=0 := by
    linear_combination G^2*a-N^2*b
  rcases mul_eq_zero.mp c with h|h
  · exact sub_eq_zero.mp h
  · have e := congrArg constantCoeff h
    simp [h0,h1,h2] at e

theorem OMA.solution : type_of% @OMA.S_oeis_a001518.main := by
  let N : PowerSeries ℚ := PowerSeries.mk fun n => besselAtThree n/(n.factorial:ℚ)
  let D : PowerSeries ℚ := 1+X*PowerSeries.mk (fun n => besselAtThree n/((n+1).factorial:ℚ))
  let G : PowerSeries ℚ := PowerSeries.mk fun n => sextupleFactorial n/(n.factorial:ℚ)
  have hD : derivative ℚ D=N := by
    ext n
    dsimp only [D,N]
    rw [coeff_derivative,map_add,coeff_succ_X_mul,coeff_mk,coeff_mk,coeff_one]
    simp only [Nat.succ_ne_zero,if_false,zero_add]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  have hN : derivative ℚ N=3*N+D+6*(X*derivative ℚ N) := by
    ext (_ | n)
    · simp [N,D,coeff_derivative,besselAtThree,←map_ofNat C 3,←map_ofNat C 6]
      norm_num
    · simp only [N,D,coeff_derivative,map_add,←map_ofNat C 3,←map_ofNat C 6,
        coeff_C_mul,coeff_succ_X_mul,coeff_mk,coeff_one,Nat.succ_ne_zero,if_false,zero_add]
      rw [besselAtThree,Nat.factorial_succ (n+1)]
      push_cast
      field_simp
      ring
  have hG : derivative ℚ G=3*G+6*(X*derivative ℚ G) := by
    ext (_ | n)
    · simp [G,coeff_derivative,sextupleFactorial,←map_ofNat C 3,←map_ofNat C 6]
    · simp only [G,coeff_derivative,map_add,←map_ofNat C 3,←map_ofNat C 6,
        coeff_C_mul,coeff_succ_X_mul,coeff_mk]
      rw [show sextupleFactorial (n+1+1)=sextupleFactorial (n+1)*(6*((n+1:ℕ):ℚ)+3) by
        unfold sextupleFactorial; rw [prod_range_succ],Nat.factorial_succ (n+1)]
      push_cast
      field_simp
      ring
  have h := square N D G hD hN hG (by simp [N,besselAtThree]) (by simp [D]) (by simp [G,sextupleFactorial])
  change N*D⁻¹=G
  rw [h,mul_assoc,PowerSeries.mul_inv_cancel _ (by simp [D]),mul_one]
