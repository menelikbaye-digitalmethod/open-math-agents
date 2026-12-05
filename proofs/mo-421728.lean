import OMAStatements.S_mo_421728
import Mathlib
open OMA.S_mo_421728 Matrix
private noncomputable def unip {p : ℕ} (a : R p) : G p := ⟨!![1,a;0,1], by simp [det_fin_two]⟩
theorem OMA.solution : type_of% @OMA.S_mo_421728.main := by
 intro N
 obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (max N 2 + 1)
 letI : Fact p.Prime := ⟨hprime⟩
 let D := PowerSeries.derivative (ZMod p)
 refine ⟨p,hprime,by omega,fun g => g.val.map D,?_,?_,?_,?_⟩
 · intro n
   refine ⟨n+1,?_⟩
   intro g h H i j k hk
   simp only [map_apply,D,PowerSeries.coeff_derivative]
   rw [H i j (k+1) (by omega)]
 · intro g h
   ext i j : 2
   simp [SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two,D,Derivation.leibniz,smul_eq_mul]
   <;> ring
 · intro g
   have H := congrArg D g.property
   have hD : D 1 = 0 := by simp [D]
   simp only [det_fin_two,map_sub,Derivation.leibniz,smul_eq_mul,hD] at H
   simp [trace,diag,Fin.sum_univ_two,Matrix.mul_apply,SpecialLinearGroup.coe_inv,adjugate_fin_two]
   linear_combination H
 · rintro ⟨B,H⟩
   have aux (a : R p) := congrArg (fun A : M (LaurentSeries (ZMod p)) => A 0 1) (H (unip a))
   simp [unip,Matrix.mul_apply,Fin.sum_univ_two] at aux
   have h1 := aux 1
   have hx := aux PowerSeries.X
   simp [D] at h1 hx
   rw [show B 0 0 = B 1 1 by linear_combination -h1] at hx
   have : (1 : LaurentSeries (ZMod p)) = 0 := by linear_combination hx
   exact one_ne_zero this
