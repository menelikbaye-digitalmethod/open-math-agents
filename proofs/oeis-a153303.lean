import OMAStatements.S_oeis_a153303

/-! Exact power of two in the coefficients of the quartic Dixon function.

Set z = c^4 + s^4 and v = c*s. The differential system gives
v' = z, z' = 8*v^3 and z^2 = 1 + 4*v^4. Four differentiations of f(z)
give 16 times the value of an integer polynomial T(f) at z. The operator
preserves the congruence class of X modulo two.

Source: https://oeis.org/A153303
-/

/-! The fourth-order polynomial operator for A153303 preserves X modulo two. -/
namespace OMA.A153303
open Polynomial

noncomputable def T (f : Polynomial ℤ) : Polynomial ℤ :=
  4 * (X^2-1)^3 * (derivative^[4]) f +
  36 * X * (X^2-1)^2 * (derivative^[3]) f +
  (51 * (X^2-1) * X^2 + 24 * (X^2-1)^2) * (derivative^[2]) f +
  (30 * X^3 - 27 * X) * derivative f

private theorem deriv_translate (k : ℕ) (f g : Polynomial ℤ) :
    (derivative^[k]) (f+2*g) = (derivative^[k]) f + 2 * (derivative^[k]) g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply', map_add, derivative_mul]
    simp

theorem T_translate (f g : Polynomial ℤ) : T (f+2*g) = T f+2*T g := by
  simp only [T, deriv_translate, map_add, derivative_mul, derivative_ofNat, zero_mul,
    zero_add]
  ring

theorem iterate_congr (n : ℕ) : ∃ q : Polynomial ℤ, T^[n] X = X+2*q := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨15*X^3-14*X+T q,?_⟩
    rw [Function.iterate_succ_apply', hq, T_translate]
    simp [T, Function.iterate_succ_apply']
    ring

end OMA.A153303

namespace OMA.A153303

open PowerSeries
abbrev PS := PowerSeries ℚ

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    (PowerSeries.derivative ℚ) (OfNat.ofNat n : PS) = 0 := by
  simpa only [Nat.cast_ofNat] using
    (Derivation.map_natCast (PowerSeries.derivative ℚ) (OfNat.ofNat n : ℕ))

theorem conserved (c s : PS) (hc : constantCoeff c=1) (hs : constantCoeff s=0)
    (dc : (PowerSeries.derivative ℚ) c=s^3) (ds : (PowerSeries.derivative ℚ) s=c^3) : c^4-s^4=1 := by
  apply PowerSeries.derivative.ext
  · simp only [map_sub,derivative_pow,dc,ds,Derivation.map_one_eq_zero]
    norm_num
    ring
  · simp [hc,hs]

theorem quartic_data (c s : PS) (hc : constantCoeff c=1) (hs : constantCoeff s=0)
    (dc : (PowerSeries.derivative ℚ) c=s^3) (ds : (PowerSeries.derivative ℚ) s=c^3) :
    (PowerSeries.derivative ℚ) (c*s)=c^4+s^4 ∧ (PowerSeries.derivative ℚ) (c^4+s^4)=8*(c*s)^3 ∧
    (c^4+s^4)^2-1=4*(c*s)^4 := by
  have h := conserved c s hc hs dc ds
  refine ⟨?_,?_,?_⟩
  · simp only [Derivation.leibniz,smul_eq_mul,dc,ds]
    ring
  · simp only [map_add,derivative_pow,dc,ds]
    norm_num
    ring
  · calc
      _ = (c^4+s^4)^2-(c^4-s^4)^2 := by rw [h]; ring
      _ = _ := by ring

private theorem chain_one (p : Polynomial ℤ) (z : PS) :
    (PowerSeries.derivative ℚ) (Polynomial.aeval z p) = Polynomial.aeval z p.derivative * (PowerSeries.derivative ℚ) z := by
  exact ((PowerSeries.derivative ℚ).restrictScalars ℤ).map_aeval p z

private theorem chain_four (p : Polynomial ℤ) (z : PS) :
    ((PowerSeries.derivative ℚ)^[4]) (Polynomial.aeval z p) =
      ((PowerSeries.derivative ℚ) z)^4 * Polynomial.aeval z (Polynomial.derivative^[4] p) +
      6*((PowerSeries.derivative ℚ) z)^2*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z) * Polynomial.aeval z (Polynomial.derivative^[3] p) +
      (3*((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z))^2+4*(PowerSeries.derivative ℚ) z*(PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z)))*Polynomial.aeval z (Polynomial.derivative^[2] p) +
      (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z)))*Polynomial.aeval z p.derivative := by
  change (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) (Polynomial.aeval z p)))) = _
  simp only [chain_one,Derivation.leibniz,smul_eq_mul,map_add,Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  ring

theorem calculus_step (v z : PS) (hv : (PowerSeries.derivative ℚ) v=z) (hz : (PowerSeries.derivative ℚ) z=8*v^3)
    (rel : z^2-1=4*v^4) (p : Polynomial ℤ) :
    ((PowerSeries.derivative ℚ)^[4]) (Polynomial.aeval z p) = 16*Polynomial.aeval z (T p) := by
  have dz2 : (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z)=24*v^2*z := by
    rw [hz,Derivation.leibniz,derivative_pow,hv,dnum 8]
    simp only [smul_eq_mul]
    norm_num
    ring
  have dz3 : (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z))=48*v*z^2+192*v^5 := by
    rw [dz2]
    simp only [Derivation.leibniz,derivative_pow,smul_eq_mul,hv,hz,dnum 24]
    norm_num
    ring
  have dz4 : (PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) ((PowerSeries.derivative ℚ) z)))=48*z^3+1728*v^4*z := by
    rw [dz3]
    simp only [map_add,Derivation.leibniz,derivative_pow,smul_eq_mul,hv,hz,dnum 48,dnum 192]
    norm_num
    ring
  rw [chain_four,dz4,dz3,dz2,hz]
  simp only [T,map_add,map_mul,map_sub,map_pow,map_one,map_ofNat,Polynomial.aeval_X,rel]
  have last : 16*(30*z^3-27*z) = 48*z^3+1728*v^4*z := by
    linear_combination 432*z*rel
  linear_combination -Polynomial.aeval z p.derivative*last

end OMA.A153303

namespace OMA.A153303
open PowerSeries

private theorem repeat_smul (j m : ℕ) (x : PS) : ((PowerSeries.derivative ℚ)^[j]) (m • x) = m • (((PowerSeries.derivative ℚ)^[j]) x) := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply',ih,map_nsmul]

private theorem repeat_four (v z : PS) (hv : (PowerSeries.derivative ℚ) v=z) (hz : (PowerSeries.derivative ℚ) z=8*v^3)
    (rel : z^2-1=4*v^4) (n : ℕ) :
    ((PowerSeries.derivative ℚ)^[4*n]) z = (16^n:ℕ) • Polynomial.aeval z ((T^[n]) Polynomial.X) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 4*(n+1)=4+4*n by omega,Function.iterate_add_apply,ih,repeat_smul,
      calculus_step v z hv hz rel,Function.iterate_succ_apply']
    simp only [nsmul_eq_mul,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat,pow_succ]
    ring

private theorem const_eval (z : PS) (hz : constantCoeff z=1) (p : Polynomial ℤ) :
    constantCoeff (Polynomial.aeval z p) = (p.eval 1 : ℤ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial j i => simp [Polynomial.aeval_monomial,hz]

theorem finish (c s : PS) (hc : constantCoeff c=1) (hs : constantCoeff s=0)
    (dc : (PowerSeries.derivative ℚ) c=s^3) (ds : (PowerSeries.derivative ℚ) s=c^3) (n : ℕ) (hn : 0<n) :
    ∃ m : ℤ, Odd m ∧ S_oeis_a153303.a c n = 2^(4*n-1)*m := by
  let z := c^4+s^4
  have z0 : constantCoeff z = 1 := by simp [z,hc,hs]
  obtain ⟨dv,dz,rel⟩ := quartic_data c s hc hs dc ds
  have scaled := repeat_four (c*s) z dv dz rel n
  obtain ⟨q,hq⟩ := iterate_congr n
  rw [hq] at scaled
  have hfirst : (PowerSeries.derivative ℚ) z = (2:ℕ) • (PowerSeries.derivative ℚ) (c^4) := by
    change (PowerSeries.derivative ℚ) (c^4+s^4)=_
    rw [dz,derivative_pow,dc]
    norm_num [nsmul_eq_mul]
    ring
  have repeated : ((PowerSeries.derivative ℚ)^[4*n]) z=(2:ℕ) • (((PowerSeries.derivative ℚ)^[4*n]) (c^4)) := by
    obtain ⟨j,hj⟩ : ∃ j, 4*n=j+1 := ⟨4*n-1,by omega⟩
    rw [hj,Function.iterate_succ_apply,Function.iterate_succ_apply,hfirst,repeat_smul]
  rw [repeated] at scaled
  have sc := congrArg PowerSeries.constantCoeff scaled
  simp only [map_mul,map_pow,map_ofNat,constantCoeff_iterate_derivative,const_eval z z0,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
    Polynomial.eval_ofNat,Int.cast_add,Int.cast_mul,Int.cast_one,Int.cast_ofNat] at sc
  have powers : (16:ℚ)^n = 2*(2:ℚ)^(4*n-1) := by
    calc
      _ = (2:ℚ)^(4*n) := by rw [pow_mul]; norm_num
      _ = (2:ℚ)^((4*n-1)+1) := by congr 1; omega
      _ = _ := by rw [pow_succ,mul_comm]
  rw [powers] at sc
  refine ⟨1+2*q.eval 1, ⟨q.eval 1,by ring⟩,?_⟩
  unfold S_oeis_a153303.a
  push_cast
  linarith

end OMA.A153303

theorem OMA.solution : type_of% @OMA.S_oeis_a153303.main :=
  OMA.A153303.finish
