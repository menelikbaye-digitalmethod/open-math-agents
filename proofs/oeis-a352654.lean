import OMAStatements.S_oeis_a352654
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Polynomial.ShiftedLegendre
import Mathlib.Tactic

/-! # A trivariate reciprocal as iterated formal series

Write the denominator as (1-yz) - x(1+y)(1+z).
The coefficient of x^m is (1+y)^m (1+z)^m /(1-yz)^(m+1).
All three variables below are independent formal indeterminates.
-/

namespace Conjectures.LegendreDiagonal
open Finset PowerSeries
noncomputable section

abbrev U := PowerSeries ℚ
abbrev B := PowerSeries U
abbrev T := PowerSeries B

def g (R : Type*) [CommRing R] : PowerSeries R := (invOneSubPow R 1).val

theorem g_pow (R : Type*) [CommRing R] (k : ℕ) :
    g R^k=(invOneSubPow R k).val := by
  induction k with
  | zero => simp [invOneSubPow_zero]
  | succ k ih => rw [pow_succ,ih,invOneSubPow_add]; rfl

theorem g_mul (R : Type*) [CommRing R] : (1-X)*g R=1 := by
  have h := (invOneSubPow R 1).inv_val
  rw [invOneSubPow_inv_eq_one_sub_pow,pow_one] at h
  exact h

theorem bin_coeff (R : Type*) [CommRing R] (m j : ℕ) :
    coeff j ((1+X:PowerSeries R)^m)=(m.choose j:R) := by
  have h : (1+X:PowerSeries R)^m=(((1+Polynomial.X:Polynomial R)^m).toPowerSeries) := by simp
  rw [h,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

def yzInv : B := rescale (X:U) (g U)
def yzDen : B := 1-C (X:U)*X
def numer : B := (1+X)*C (1+X:U)

theorem zy_mul : yzDen*yzInv=1 := by
  simpa [yzDen,yzInv,map_sub,PowerSeries.rescale_X] using congrArg (rescale (X:U)) (g_mul U)

def denom : T := C yzDen-C numer*X
def reciprocal : T := mk fun m => numer^m*yzInv^(m+1)

theorem reciprocal_eq : denom*reciprocal=1 := by
  unfold denom
  rw [sub_mul]
  have e : C numer*X*reciprocal=(C numer*reciprocal)*X := by ring
  rw [e]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [coeff_C_mul,reciprocal,zy_mul]
  | succ n =>
    simp only [map_sub,coeff_C_mul,reciprocal,coeff_mk,coeff_succ_mul_X,coeff_one,Nat.succ_ne_zero,if_false]
    rw [show yzInv^(n+1+1)=yzInv*yzInv^(n+1) by ring, pow_succ numer]
    linear_combination numer^n*numer*yzInv^(n+1)*(zy_mul)

def x : T := X
def y : T := C (X:B)
def z : T := C (C (X:U))

theorem denominator_variables : denom=1-x-x*y-y*z-x*z-x*y*z := by
  simp only [denom,yzDen,numer,x,y,z,map_sub,map_add,map_mul,map_one]
  ring

theorem yz_coeff (m j : ℕ) : coeff j (yzInv^(m+1))=X^j*((m+j).choose m:U) := by
  rw [yzInv,←map_pow,g_pow,coeff_rescale,invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]

def component (m s t j : ℕ) : ℚ :=
  ((m+j).choose m:ℚ)*(m.choose (s-j):ℚ)*(m.choose (t-j):ℚ)

theorem coefficient (m s t : ℕ) :
    coeff t (coeff s (coeff m reciprocal))=∑ j∈range (min s t+1), component m s t j := by
  have row : coeff m reciprocal=C ((1+X:U)^m)*(yzInv^(m+1)*(1+X)^m) := by
    simp only [reciprocal,coeff_mk,numer,mul_pow,map_pow]
    ring
  rw [row,coeff_C_mul,coeff_mul (n:=s) (yzInv^(m+1)) ((1+X)^m),Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [yz_coeff,bin_coeff,mul_sum,map_sum]
  let f (j : ℕ) := if j≤t then component m s t j else 0
  calc
    _ = ∑ j∈range (s+1), f j := by
      apply sum_congr rfl
      intro j _
      have e : (1+X:U)^m*(X^j*((m+j).choose m:U)*(m.choose (s-j):U))=
          C (((m+j).choose m:ℚ)*(m.choose (s-j):ℚ))*((1+X:U)^m*X^j) := by
        simp only [map_mul,map_natCast]
        ring
      rw [e,coeff_C_mul,coeff_mul_X_pow',bin_coeff]
      by_cases h : j≤t <;> simp [f,component,h]
    _ = _ := by
      rw [←sum_filter]
      congr 1
      ext j
      simp only [mem_filter,mem_range]
      omega

theorem interchange (m s t : ℕ) :
    coeff t (coeff s (coeff m reciprocal))=coeff s (coeff t (coeff m reciprocal)) := by
  rw [coefficient,coefficient,min_comm]
  apply sum_congr rfl
  intro j _
  unfold component
  ring

end
end Conjectures.LegendreDiagonal

/-! # Ordinary Legendre polynomials from the shifted normalization

Mathlib's shifted polynomial has generating argument (1-t)/2.
Composing with this affine map gives the ordinary Legendre polynomial,
as checked by Rodrigues' defining formula.
-/

namespace Conjectures.LegendreDiagonal
open Polynomial Finset
noncomputable section

def affine : ℚ[X] := C (1/2:ℚ)*(1-X)
def shifted (m : ℕ) := (shiftedLegendre m).map (Int.castRingHom ℚ)
def legendre (m : ℕ) : ℚ[X] := (shifted m).comp affine

theorem iter_affine (p : ℚ[X]) (k : ℕ) :
    derivative^[k] (p.comp affine)=C ((-1/2:ℚ)^k)*(derivative^[k] p).comp affine := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,derivative_C_mul,derivative_comp,Function.iterate_succ_apply']
    have h : derivative affine=C (-1/2:ℚ) := by simp [affine,neg_div,div_eq_mul_inv]
    rw [h,pow_succ,map_mul,mul_assoc]

theorem shifted_rodrigues (m : ℕ) :
    derivative^[m] ((X:ℚ[X])^m*(1-X)^m)=(m.factorial:ℚ[X])*shifted m := by
  have h := congrArg (fun p : ℤ[X] => p.map (Int.castRingHom ℚ)) (factorial_mul_shiftedLegendre_eq m)
  simpa [←iterate_derivative_map,shifted] using h.symm

theorem rodrigues (m : ℕ) :
    derivative^[m] (((X:ℚ[X])^2-1)^m)=C ((2:ℚ)^m*(m.factorial:ℚ))*legendre m := by
  have e : (X:ℚ[X])^2-1=C (-4:ℚ)*(affine*(1-affine)) := by
    unfold affine
    have half : 2*C (1/2:ℚ)=(1:ℚ[X]) := by
      change C (2:ℚ)*C (1/2:ℚ)=C 1
      rw [←map_mul]
      norm_num
    rw [show C (-4:ℚ)=(-4:ℚ[X]) by simp only [map_neg,map_ofNat]]
    linear_combination -(X-1)*(2*C (1/2:ℚ)*X-2*C (1/2:ℚ)+X+1)*half
  rw [e,mul_pow,←map_pow,iterate_derivative_C_mul]
  have a : (affine*(1-affine))^m=((X:ℚ[X])^m*(1-X)^m).comp affine := by simp [mul_pow]
  rw [a,iter_affine,shifted_rodrigues,mul_comp]
  simp only [natCast_comp,legendre]
  have c : (-4:ℚ)^m*(-1/2:ℚ)^m=2^m := by rw [←mul_pow]; norm_num
  rw [←mul_assoc,←map_mul,c,map_mul]
  simp only [map_natCast]
  ring

end
end Conjectures.LegendreDiagonal

/-! # OEIS A352654 — two neighboring diagonals of a rational function

Use the standard Legendre polynomial evaluated at (1+x)/(1-x).
Its coefficient and both proposed off-diagonals have the same finite
binomial sum.
-/

namespace Conjectures.LegendreDiagonal
open Finset PowerSeries
noncomputable section

def mobius : U := (1+X)*g ℚ
def argument : U := X*g ℚ

theorem mobius_den : (1-X)*mobius=1+X := by
  calc
    _ = (1+X)*((1-X)*g ℚ) := by unfold mobius; ring
    _ = _ := by rw [g_mul,mul_one]

theorem half_argument : Polynomial.aeval mobius affine= -argument := by
  simp only [affine,map_mul,map_sub,map_one,Polynomial.aeval_C,Polynomial.aeval_X]
  change C (1/2:ℚ)*(1-mobius)= -argument
  have h : 2*C (1/2:ℚ)=(1:U) := by
    change C (2:ℚ)*C (1/2:ℚ)=C 1
    rw [←map_mul]
    norm_num
  unfold mobius argument
  linear_combination C (1/2:ℚ)*(g_mul ℚ) * (-1) - (X*g ℚ)*(h) 

def binSum (m : ℕ) : ℚ :=
  ∑ j∈range (m+1), if j=0 then 0 else (m.choose j:ℚ)*((m+j).choose m:ℚ)*(m.choose (j-1):ℚ)

theorem argument_coeff (m j : ℕ) (hj : j≤m) :
    coeff (m+1) (argument^j)=if j=0 then 0 else (m.choose (j-1):ℚ) := by
  cases j with
  | zero => simp [coeff_one]
  | succ j =>
    rw [argument,mul_pow,g_pow,coeff_X_pow_mul',if_pos (by omega),
      invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk]
    have he : j+(m+1-(j+1))=m := by omega
    rw [he]
    simp

theorem legendre_expansion (m : ℕ) :
    Polynomial.aeval mobius (legendre m)=∑ j∈range (m+1),
      C ((m.choose j:ℚ)*((m+j).choose m:ℚ))*argument^j := by
  rw [legendre,Polynomial.aeval_comp,half_argument]
  simp only [shifted,Polynomial.shiftedLegendre,Polynomial.map_sum,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_C,Polynomial.map_X,map_sum,map_mul,map_pow,
    Polynomial.aeval_C,Polynomial.aeval_X]
  apply sum_congr rfl
  intro j _
  rw [show (-argument)^j=(-1:U)^j*argument^j by rw [←mul_pow,neg_one_mul]]
  simp only [map_mul,map_pow,map_neg,map_one,map_natCast,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast]
  have hn : (-1:U)^j*(-1:U)^j=1 := by rw [←mul_pow]; norm_num
  linear_combination (m.choose j:U)*((m+j).choose m:U)*argument^j*hn

theorem legendre_coeff (m : ℕ) : coeff (m+1) (Polynomial.aeval mobius (legendre m))=binSum m := by
  rw [legendre_expansion,binSum,map_sum]
  apply sum_congr rfl
  intro j hj
  rw [coeff_C_mul,argument_coeff m j (Nat.le_of_lt_succ (mem_range.mp hj))]
  split <;> simp_all

theorem reciprocal_coeff (m : ℕ) : coeff (m+1) (coeff m (coeff m reciprocal))=binSum m := by
  rw [coefficient,binSum,min_eq_left (by omega)]
  apply sum_congr rfl
  intro j hj
  have h : j≤m := by have := mem_range.mp hj; omega
  rw [component,Nat.choose_symm h]
  cases j with
  | zero => simp
  | succ j =>
    have e : m+1-(j+1)=m-j := by omega
    rw [e,Nat.choose_symm (by omega : j≤m)]
    simp only [Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    ring

theorem diagonals (m : ℕ) :
    coeff (m+1) (Polynomial.aeval mobius (legendre m))=coeff (m+1) (coeff m (coeff m reciprocal)) ∧
    coeff (m+1) (Polynomial.aeval mobius (legendre m))=coeff m (coeff (m+1) (coeff m reciprocal)) := by
  rw [legendre_coeff,←reciprocal_coeff]
  exact ⟨rfl,interchange ..⟩

end
end Conjectures.LegendreDiagonal

open Conjectures.LegendreDiagonal in
theorem OMA.solution : type_of% @OMA.S_oeis_a352654.main := by
  refine ⟨reciprocal,?_,?_⟩
  · exact denominator_variables ▸ reciprocal_eq
  · intro m
    have hp : OMA.S_oeis_a352654.P m=legendre m := by
      unfold OMA.S_oeis_a352654.P
      rw [rodrigues,←mul_assoc,←map_mul,inv_mul_cancel₀ (by positivity),map_one,one_mul]
    simp only [OMA.S_oeis_a352654.a,hp]
    exact diagonals m
