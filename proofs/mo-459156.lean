import OMAStatements.S_mo_459156
import Mathlib
open OMA.S_mo_459156
noncomputable section
private abbrev X : R := PowerSeries.X
private abbrev f := algebraMap R K
private theorem twoK : (2:K)=0 := by
  let h := (algebraMap R K).comp (PowerSeries.C : ZMod 2 →+* R)
  rw [← map_ofNat h 2, show (2 : ZMod 2) = 0 by decide, map_zero]
private theorem test (A B : M) (ha : A ∈ H 2) (hb : B ∈ H 2) (hta : A.trace = 0) (htb : B.trace = 0) : ∃ z : R, (A*B).trace = f (X^2*z) := by
  obtain ⟨a,b,c,d,rfl,_⟩ := ha
  obtain ⟨e,h,i,j,rfl,_⟩ := hb
  simp [Matrix.trace, Fin.sum_univ_two] at hta htb
  refine ⟨b*i+c*h, ?_⟩
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul, map_pow] at *
  linear_combination (f e)*hta + (f d)*htb - (f e * f d)*twoK
 theorem OMA.solution : type_of% @OMA.S_mo_459156.main := by
  intro n hn g eq
  let A : M := (!![(1:R),1;0,1] : Matrix _ _ R).map f
  let B : M := (!![(1:R),0;X^n,1] : Matrix _ _ R).map f
  have ha : A ∈ H n := ⟨1,1,0,1,by simp [A],by simp [A, Matrix.det_fin_two]⟩
  have hb : B ∈ H n := ⟨1,0,1,1,by simp [B,X],by simp [B, Matrix.det_fin_two]⟩
  let C := fun m : M => (g:M)*m*(↑g⁻¹:M)
  have tr (m : M) : (C m).trace = m.trace := by
    change ((g:M)*m*(↑g⁻¹:M)).trace = m.trace
    rw [Matrix.trace_mul_comm]
    simp [← mul_assoc]
  have hzero : (1:K)+1=0 := by simpa [one_add_one_eq_two] using twoK
  have h1 : (C A).trace = 0 := by rw [tr]; simpa [A, Matrix.trace, Fin.sum_univ_two] using hzero
  have h2 : (C B).trace = 0 := by rw [tr]; simpa [B, Matrix.trace, Fin.sum_univ_two] using hzero
  obtain ⟨z,hz⟩ := test (C A) (C B) (eq ▸ ⟨A,ha,rfl⟩) (eq ▸ ⟨B,hb,rfl⟩) h1 h2
  have hc : C A * C B = C (A*B) := by simp [C,mul_assoc]
  have hz' : (C (A*B)).trace = f (X^2*z) := by rw [← hc]; exact hz
  rw [tr] at hz'
  have he : X^n = X^2*z := IsFractionRing.injective R K (by
    simp [A,B,Matrix.trace,Matrix.mul_apply,Fin.sum_univ_two,map_mul,map_pow] at hz' ⊢
    linear_combination hz' - twoK)
  have hh := congrArg (PowerSeries.coeff n) he
  interval_cases n <;> simp [X,PowerSeries.coeff_X_pow_mul'] at hh
