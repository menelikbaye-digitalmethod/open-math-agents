import OMAStatements.S_oeis_a135594

/-
Touchard's continued fraction and its triangular exponents are classical.
The two-variable identity is presented, for example, as equation (1.1) of
H. Prodinger, arXiv:1102.5186. The proof below takes polynomial alternating
moments degree by degree to establish Peter Bala's exponential specialization.
-/

namespace BalaProof
open scoped Polynomial PowerSeries
open Finset
noncomputable section
abbrev P := Polynomial ℚ
abbrev S := PowerSeries ℚ
abbrev T := PowerSeries P

def E {A : Type*} [CommRing A] [Algebra ℚ A] (a:A) : PowerSeries A :=
  PowerSeries.rescale a (PowerSeries.exp A)

theorem E_add {A : Type*} [CommRing A] [Algebra ℚ A] (a b:A) : E (a+b)=E a*E b :=
  (PowerSeries.exp_mul_exp_eq_exp_add a b).symm

theorem E_zero {A : Type*} [CommRing A] [Algebra ℚ A] : E (0:A)=1 := by
  simp [E,PowerSeries.rescale_zero]

theorem coeff_E {A : Type*} [CommRing A] [Algebra ℚ A] (a:A) (n:ℕ) :
    PowerSeries.coeff n (E a)=algebraMap ℚ A (1/(n.factorial:ℚ))*a^n := by
  simp [E,PowerSeries.coeff_rescale,PowerSeries.coeff_exp,mul_comm]

theorem map_E {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f:A →+* B) (a:A) : PowerSeries.map f (E a)=E (f a) := by
  simp only [E, ←PowerSeries.rescale_map,PowerSeries.map_exp]

def liftS : S →+* T := PowerSeries.map Polynomial.C

def momentSeries : S := (1+E (1:ℚ))⁻¹

def moment (n:ℕ) : ℚ := (n.factorial:ℚ)*PowerSeries.coeff n momentSeries

def A : P →ₗ[ℚ] ℚ := Polynomial.lsum fun n => (moment n) • LinearMap.id

theorem A_C_mul (r:ℚ) (p:P) : A (Polynomial.C r*p)=r*A p := by
  rw [←Polynomial.smul_eq_C_mul,A.map_smul];rfl

theorem A_X (n:ℕ) : A (Polynomial.X^n)=moment n := by
  rw [←Polynomial.monomial_one_right_eq_X_pow]
  simp [A,Polynomial.lsum_apply,Polynomial.sum_monomial_index]

def M (f:T) : S := PowerSeries.mk fun n => A (PowerSeries.coeff n f)

theorem M_add (f g:T) : M (f+g)=M f+M g := by ext n; simp [M]
theorem M_sub (f g:T) : M (f-g)=M f-M g := by ext n; simp [M]
theorem M_lift_mul (f:S) (g:T) : M (liftS f*g)=f*M g := by
  ext n
  simp only [M,PowerSeries.coeff_mk,PowerSeries.coeff_mul,map_sum,liftS,PowerSeries.coeff_map,A_C_mul]

theorem ME_coeff (p:P) (n:ℕ) : PowerSeries.coeff n (M (E p))=A (p^n)/(n.factorial:ℚ) := by
  rw [M,PowerSeries.coeff_mk,coeff_E]
  change A (Polynomial.C (1/(n.factorial:ℚ))*p^n)=_
  rw [A_C_mul]; ring

theorem M_EX : M (E (Polynomial.X:P))=momentSeries := by
  ext n; rw [ME_coeff,A_X,moment]; field_simp

def shift : P →+* P := Polynomial.compRingHom (Polynomial.X+1)
def ev : P →+* ℚ := Polynomial.evalRingHom 0

theorem fundamental (p:P) : A p+A (shift p)=ev p := by
  have law : M (E (Polynomial.X:P))+M (E (Polynomial.X+1:P))=1 := by
    rw [show (Polynomial.X+1:P)=1+Polynomial.X by ring,E_add]
    have sc : E (1:P)=liftS (E (1:ℚ)) := by
      dsimp [liftS];rw [map_E,map_one]
    rw [sc,M_lift_mul,M_EX,←one_add_mul,momentSeries]
    apply PowerSeries.mul_inv_cancel
    simp [E]
  have base (n:ℕ) : A (Polynomial.X^n)+A (shift (Polynomial.X^n))=ev (Polynomial.X^n) := by
    have h := congrArg (PowerSeries.coeff n) law
    simp only [map_add,ME_coeff,PowerSeries.coeff_one] at h
    have sh : shift (Polynomial.X:P)=Polynomial.X+1 := by simp [shift]
    rw [map_pow shift,sh,map_pow ev]
    have z : ev (Polynomial.X:P)=0 := by simp [ev]
    rw [z]
    cases n with
    | zero => simpa using h
    | succ n =>
      simp only [Nat.succ_ne_zero,if_false,zero_pow (Nat.succ_ne_zero n)] at h ⊢
      field_simp at h
      simpa using h
  induction p using Polynomial.induction_on' with
  | add f g hf hg => simp only [map_add] at *; linarith
  | monomial n r =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,A_C_mul,map_mul shift,map_mul ev]
    have sc : shift (Polynomial.C r)=Polynomial.C r := by simp [shift]
    rw [sc,A_C_mul]
    have er : ev (Polynomial.C r)=r := by simp [ev]
    rw [er]; linear_combination r*base n

def Shift : T →+* T := PowerSeries.map shift
def Eval : T →+* S := PowerSeries.map ev

theorem fundamental_series (f:T) : M f+M (Shift f)=Eval f := by
  ext n
  simpa only [M,PowerSeries.coeff_mk,map_add,Shift,Eval,PowerSeries.coeff_map] using fundamental (PowerSeries.coeff n f)
end
end BalaProof

namespace BalaProof
open scoped Polynomial PowerSeries
noncomputable section

def qE {A : Type*} [CommRing A] [Algebra ℚ A] (a:A) := E (-4*a)
def J {A : Type*} [CommRing A] [Algebra ℚ A] (a:A) : PowerSeries A :=
  PowerSeries.mk fun n => -PowerSeries.coeff (n+1) (qE a)

theorem XJ {A : Type*} [CommRing A] [Algebra ℚ A] (a:A) : J a*PowerSeries.X=1-qE a := by
  ext n
  cases n with
  | zero => simp only [map_sub,PowerSeries.coeff_zero_mul_X,PowerSeries.coeff_zero_one,qE,coeff_E];simp
  | succ n => simp [PowerSeries.coeff_succ_mul_X,J]

theorem qE_add {A : Type*} [CommRing A] [Algebra ℚ A] (a b:A) : qE (a+b)=qE a*qE b := by
  simp only [qE,mul_add,E_add]

theorem J_add {A : Type*} [CommRing A] [Algebra ℚ A] (a b:A) : J (a+b)=J a+qE a*J b := by
  have h : J (a+b)*PowerSeries.X=(J a+qE a*J b)*PowerSeries.X := by
    rw [add_mul,mul_assoc,XJ,XJ,XJ,qE_add];ring
  ext n
  simpa only [PowerSeries.coeff_succ_mul_X] using congrArg (PowerSeries.coeff (n+1)) h

theorem map_qE {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f:A →+* B) (a:A) : PowerSeries.map f (qE a)=qE (f a) := by unfold qE; rw [map_E]; congr 1; simp [show f 4 = 4 from map_natCast f 4]

theorem map_J {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (f:A →+* B) (a:A) : PowerSeries.map f (J a)=J (f a) := by
  ext n
  simp only [J,PowerSeries.coeff_map,PowerSeries.coeff_mk,map_neg]
  rw [←PowerSeries.coeff_map,map_qE]

theorem J_const (a:ℚ) : PowerSeries.constantCoeff (J a)=4*a := by
  rw [←PowerSeries.coeff_zero_eq_constantCoeff]
  simp [J,qE,coeff_E]

def arg (h:ℕ) : P := Polynomial.X+(h:P)
def B : T := E (-2*(Polynomial.X:P)*(Polynomial.X+1))
def V : ℕ→T
  | 0 => 1
  | h+1 => V h*J (arg (h+1))
def denom : ℕ→S
  | 0 => 1
  | h+1 => denom h*J (h+1:ℚ)
def U (h:ℕ) : S := M (B*V h)

theorem arg_shift (h:ℕ) : shift (arg h)=arg (h+1) := by simp [arg,shift];ring
theorem eval_arg (h:ℕ) : ev (arg h)=(h:ℚ) := by simp [arg,ev]
theorem shiftB : Shift B=B*qE (arg 1) := by
  rw [Shift,B,map_E,qE,←E_add]
  congr 1; simp [shift,arg];ring
theorem evB : Eval B=1 := by rw [Eval,B,map_E];simp [ev,E_zero]

theorem Vshift (h:ℕ) : Shift (V h)*J (arg 1)=V (h+1) := by
  induction h with
  | zero => simp [V]
  | succ h ih =>
    rw [V,map_mul]
    have sh : Shift (J (arg (h+1)))=J (arg ((h+1)+1)) := by rw [Shift,map_J,arg_shift]
    rw [sh,mul_right_comm,ih];rfl

theorem Vev (h:ℕ) : Eval (V h)=denom h := by
  induction h with
  | zero => simp [V,denom]
  | succ h ih => rw [V,denom,map_mul,ih,Eval,map_J,eval_arg];simp

theorem denomUnit (h:ℕ) : IsUnit (denom h) := by
  induction h with
  | zero => exact isUnit_one
  | succ h ih =>
    apply ih.mul
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [J_const]; exact isUnit_iff_ne_zero.mpr (by positivity)

private theorem denom_ne (h:ℕ) : PowerSeries.constantCoeff (denom h)≠0 :=
  isUnit_iff_ne_zero.mp (PowerSeries.isUnit_constantCoeff _ (denomUnit h))

private theorem liftJ (a:ℚ) : liftS (J a)=J (Polynomial.C a) := map_J _ _
private theorem liftX : liftS (PowerSeries.X:S)=PowerSeries.X := by simp [liftS]
private theorem shiftLift (f:S) : Shift (liftS f)=liftS f := by
  ext n
  simp [Shift,liftS,shift]
private theorem evLift (f:S) : Eval (liftS f)=f := by ext n; simp [Eval,liftS,ev]

private theorem tail_sub (h:ℕ) : B*V h*qE (arg (h+1))=B*V h-liftS PowerSeries.X*(B*V (h+1)) := by
  rw [V,liftX]
  linear_combination (B*V h)*XJ (arg (h+1))

theorem Ubase : 1=2*U 0-PowerSeries.X*U 1 := by
  have f:=fundamental_series B
  rw [shiftB,evB] at f
  have h := congrArg M (tail_sub 0)
  simp only [V,mul_one] at h f
  rw [M_sub,M_lift_mul] at h
  simp only [U,V,mul_one]
  linear_combination -f+h

theorem Ustep (h:ℕ) : J (h+1:ℚ)*U h = 2*U (h+1)-PowerSeries.X*U (h+2) := by
  let Z := B*V (h+1)-liftS (J (h+1:ℚ))*(B*V h)
  have ez : Eval Z=0 := by
    simp only [Z,map_sub,map_mul,evB,one_mul,Vev,evLift,denom]; ring
  have subZ : Z=B*V h*(qE ((h+1:P))*J (Polynomial.X:P)) := by
    have a : arg (h+1)=((h+1:P))+Polynomial.X := by simp [arg];ring
    dsimp only [Z]
    rw [V,a,J_add,liftJ]
    simp; ring
  have sz : Shift Z=B*V (h+1)*qE (arg (h+2)) := by
    rw [subZ,map_mul,map_mul,map_mul,shiftB]
    have sj : Shift (J (Polynomial.X:P))=J (arg 1) := by rw [Shift,map_J]; simp [shift,arg]
    have sq : Shift (qE (h+1:P))=qE (h+1:P) := by rw [Shift,map_qE];simp
    rw [sj,sq,←Vshift]
    have a : arg (h+2)=arg 1+(h+1:P) := by simp [arg];ring
    rw [a,qE_add (arg 1) (h+1:P)];ring
  have f:=fundamental_series Z
  rw [sz,ez,tail_sub] at f
  unfold Z at f
  simp only [M_sub,M_lift_mul] at f
  change _=2*M (B*V (h+1))-PowerSeries.X*M (B*V (h+2))
  change J (h+1:ℚ)*M (B*V h)=_
  linear_combination -f

def G : ℕ→S
  | 0 => 1
  | h+1 => U h*(denom h)⁻¹

theorem Gzero : G 0=1 := rfl
theorem Gone : G 1=M B := by simp [G,U,denom,V]
private theorem den_cancel (h:ℕ) : denom h*(denom h)⁻¹=1 := PowerSeries.mul_inv_cancel _ (denom_ne _)

private theorem Gvalue (h:ℕ) : denom h*G (h+1)=U h := by
  rw [G,mul_left_comm,den_cancel,mul_one]

theorem Grec (h:ℕ) : G h=2*G (h+1)-(1-qE (h+1:ℚ))*G (h+2) := by
  rw [←XJ]
  cases h with
  | zero =>
    have h0:=Gvalue 0
    have h1:=Gvalue 1
    simp only [denom,one_mul] at h0 h1
    change 1=2*G 1-J (0+1:ℚ)*PowerSeries.X*G 2
    rw [h0]
    linear_combination Ubase+PowerSeries.X*h1
  | succ h =>
    have d : denom (h+1) ≠ 0 := (denomUnit _).ne_zero
    apply mul_left_cancel₀ d
    have h0:=Gvalue h
    have h1:=Gvalue (h+1)
    have h2:=Gvalue (h+2)
    have r:=Ustep h
    rw [←h0,←h1,←h2] at r
    simp only [denom] at r ⊢
    push_cast
    push_cast at r
    linear_combination r
end
end BalaProof

namespace BalaProof
open scoped Polynomial PowerSeries
open OMA.S_oeis_a135594
noncomputable section

def Y : P := 2*Polynomial.X+1
def H : S := M (E Y)

theorem hyper : (E (1:ℚ)+E (-1:ℚ))*H=1 := by
  have f:=fundamental_series (E Y)
  have s : Shift (E Y) = liftS (E (2:ℚ))*E Y := by
    rw [Shift,map_E, liftS,map_E,←E_add]
    congr 1; simp [shift,Y,show Polynomial.C (2:ℚ)=(2:P) from map_natCast (Polynomial.C:ℚ →+* P) 2]; ring
  have v : Eval (E Y)=E (1:ℚ) := by rw [Eval,map_E];simp [ev,Y]
  rw [s,v,M_lift_mul] at f
  change H+E (2:ℚ)*H=E (1:ℚ) at f
  have e : E (-1:ℚ)*E (1:ℚ)=1 := by rw [←E_add];norm_num [E_zero]
  have e' : E (-1:ℚ)*E (2:ℚ)=E 1 := by rw [←E_add];norm_num
  linear_combination E (-1:ℚ)*f-H*e'+e

def ι : ℚ →+* ℂ := algebraMap ℚ ℂ
def liftC : S →+* PowerSeries ℂ := PowerSeries.map ι
def rot : S →+* PowerSeries ℂ := (PowerSeries.rescale Complex.I).comp liftC

theorem co_rot (p:S) (n:ℕ) : PowerSeries.coeff n (rot p)=Complex.I^n*ι (PowerSeries.coeff n p) := by
  simp [rot,liftC,PowerSeries.coeff_rescale]

private theorem co_ratE (n:ℕ) (r:ℚ) : PowerSeries.coeff n (E r)=r^n/(n.factorial:ℚ) := by
  rw [coeff_E];simp;ring

theorem cos_rot : rot (E (1:ℚ)+E (-1:ℚ))=2*liftC (PowerSeries.cos ℚ) := by
  ext n
  rw [co_rot,two_mul,map_add,map_add,co_ratE,co_ratE]
  simp only [liftC,PowerSeries.coeff_map,←map_add,PowerSeries.cos]
  rcases Nat.even_or_odd n with ⟨j,rfl⟩ | ⟨j,rfl⟩
  · rw [show j+j=2*j by omega,pow_mul,Complex.I_sq]
    simp [ι,neg_one_pow_eq_pow_mod_two]
    ring
  · simp [ι,Nat.not_even_bit1,neg_one_pow_eq_pow_mod_two]; ring

theorem sec_rot : 2*rot H=liftC (PowerSeries.cos ℚ)⁻¹ := by
  have law:=congrArg rot hyper
  rw [map_mul,map_one,cos_rot] at law
  have prod := congrArg liftC (PowerSeries.mul_inv_cancel (PowerSeries.cos ℚ) (by
    rw [←PowerSeries.coeff_zero_eq_constantCoeff];simp [PowerSeries.cos]))
  rw [map_mul,map_one] at prod
  have ne : liftC (PowerSeries.cos ℚ)≠0 := by intro z;rw [z,zero_mul] at prod; exact zero_ne_one prod
  apply mul_left_cancel₀ ne
  linear_combination law-prod

theorem sec_moment (j:ℕ) : 2*A (Y^(2*j))=(-1:ℚ)^j*secant j := by
  have e:=congrArg (PowerSeries.coeff (2*j)) sec_rot
  rw [two_mul (rot H),map_add,co_rot,pow_mul,Complex.I_sq, H, ME_coeff] at e
  simp only [liftC,PowerSeries.coeff_map] at e
  have x : (-1:ℚ)^j*(A (Y^(2*j))/(2*j).factorial)+(-1:ℚ)^j*(A (Y^(2*j))/(2*j).factorial) =
      PowerSeries.coeff (2*j) (PowerSeries.cos ℚ)⁻¹ := by
    apply ι.injective
    simpa only [map_add,map_mul,map_pow,map_neg,map_one] using e
  have sg : ((-1:ℚ)^j)^2=1 := by rw [←pow_mul,mul_comm, pow_mul];norm_num
  rw [secant]
  field_simp at x
  linear_combination (-1:ℚ)^j*x-(2*A (Y^(2*j)))*sg
end
end BalaProof

namespace BalaProof
open scoped Polynomial PowerSeries
open Finset OMA.S_oeis_a135594
noncomputable section

private theorem poly_expand (n:ℕ) :
    A ((Y^2+1)^n)=∑i∈range (n+1),(n.choose i:ℚ)*A (Y^(2*i)) := by
  rw [add_pow,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [one_pow,mul_one,←pow_mul]
  rw [mul_comm,←map_natCast (Polynomial.C:ℚ →+* P) (n.choose i),A_C_mul]

private theorem sign_cancel (n i:ℕ) (h:i≤n) : (-1:ℚ)^n*(-1)^i=(-1)^(n-i) := by
  have a : (-1:ℚ)^n=(-1)^(n-i)*(-1)^i := by rw [←pow_add,Nat.sub_add_cancel h]
  rw [a,mul_assoc,←pow_add,←two_mul,pow_mul]; norm_num

private theorem weighted (n:ℕ) :
    2*(-1/2:ℚ)^n*(∑ i∈range (n+1),(n.choose i:ℚ)*A (Y^(2*i)))=seq n := by
  rw [seq,div_pow]
  apply (eq_div_iff (by positivity : (2:ℚ)^n ≠ 0)).mpr
  have h : (2*((-1:ℚ)^n/2^n))*(∑ i∈range (n+1),(n.choose i:ℚ)*A (Y^(2*i)))*2^n =
      (2*(-1:ℚ)^n)*(∑ i∈range (n+1),(n.choose i:ℚ)*A (Y^(2*i))) := by field_simp
  rw [h,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  calc
    _ = ((-1:ℚ)^n*(n.choose i:ℚ))*(2*A (Y^(2*i))) := by ring
    _ = ((-1:ℚ)^n*(-1:ℚ)^i)*(n.choose i:ℚ)*secant i := by rw [sec_moment]; ring
    _ = _ := by rw [sign_cancel n i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem transform (n:ℕ) :
    PowerSeries.coeff n (2*eExp (-1)*G 1)=seq n/(n.factorial:ℚ) := by
  let F : P := Polynomial.C (-1/2:ℚ)*(Y^2+1)
  have e : eExp (-1)*G 1=M (E F) := by
    rw [Gone,←M_lift_mul]
    congr 1
    rw [liftS,B,show eExp (-1)=E (-1:ℚ) from rfl,map_E,←E_add]
    congr 1
    have ch : 2*Polynomial.C (-1/2:ℚ)=(-1:P) := by
      calc
        _ = Polynomial.C (2*(-1/2:ℚ)) := by rw [map_mul,Polynomial.C_ofNat]
        _ = _ := by norm_num
    dsimp only [F,Y]
    simp only [map_neg,map_one]
    linear_combination -(2*Polynomial.X^2+2*Polynomial.X+1)*ch
  rw [mul_assoc,e,two_mul (M (E F)),map_add,ME_coeff]
  have p : A (F^n)=(-1/2:ℚ)^n*(∑ i∈range (n+1),(n.choose i:ℚ)*A (Y^(2*i))) := by
    dsimp only [F];rw [mul_pow,←map_pow Polynomial.C,A_C_mul,poly_expand]
  rw [p,←weighted n]
  ring
end
end BalaProof

namespace OMA.S_oeis_a135594
open Finset PowerSeries
open scoped PowerSeries
private theorem exp_const_one (a : ℚ) : PowerSeries.constantCoeff (eExp a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [eExp, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]

private theorem cf_const_two : constantCoeff (2 : ℚ⟦X⟧) = 2 := by
  rw [← one_add_one_eq_two, map_add, map_one]
  norm_num

private theorem tail_divisible (G : ℕ → ℚ⟦X⟧)
    (rec : ∀ h : ℕ, G h = 2*G (h+1)-(1-eExp (-4*(h+1:ℚ)))*G (h+2))
    (d h : ℕ) : (X : ℚ⟦X⟧)^(d+1) ∣ cfTail d h * G h - G (h+1) := by
  induction d generalizing h with
  | zero =>
    rw [pow_one, PowerSeries.X_dvd_iff]
    have hh := congrArg (PowerSeries.constantCoeff (R := ℚ)) (rec h)
    simp [exp_const_one, cf_const_two] at hh
    simp [cfTail, hh]
  | succ d ih =>
    let B := 1 - eExp (-4*(h+1:ℚ))
    let f := cfTail d (h+1)
    let u := 2-B*f
    have hB : constantCoeff B = 0 := by simp [B, exp_const_one]
    have hu : constantCoeff u ≠ 0 := by simp [u, hB, cf_const_two]
    have hInv : u⁻¹*u=1 := by rw [mul_comm, PowerSeries.mul_inv_cancel u hu]
    change (X : ℚ⟦X⟧)^(d+1+1) ∣ u⁻¹*G h-G (h+1)
    have eqn : u⁻¹*G h-G (h+1) = u⁻¹*(B*(f*G (h+1)-G (h+2))) := by
      calc
        _ = u⁻¹*(G h-u*G (h+1)) := by rw [mul_sub, ← mul_assoc, hInv, one_mul]
        _ = _ := by rw [rec h]; dsimp [u, B, f]; ring
    rw [eqn, pow_succ']
    exact dvd_mul_of_dvd_right (mul_dvd_mul (PowerSeries.X_dvd_iff.mpr hB) (ih (h+1))) _

theorem cf_stability (G : ℕ → ℚ⟦X⟧) (initial : G 0=1)
    (rec : ∀ h : ℕ, G h = 2*G (h+1)-(1-eExp (-4*(h+1:ℚ)))*G (h+2))
    (n : ℕ) : PowerSeries.coeff n (2*eExp (-1)*cfTail n 0) =
        PowerSeries.coeff n (2*eExp (-1)*G 1) := by
  have hh := tail_divisible G rec n 0
  rw [initial, mul_one] at hh
  have hd := dvd_mul_of_dvd_right hh (2*eExp (-1))
  have hc := PowerSeries.X_pow_dvd_iff.mp hd n (Nat.lt_succ_self n)
  rwa [mul_sub, map_sub, sub_eq_zero] at hc
end OMA.S_oeis_a135594

namespace OMA.S_oeis_a135594
open Finset PowerSeries
open scoped PowerSeries
private def secValues : List ℕ := [1, 1, 5, 61, 1385, 50521, 2702765, 199360981, 19391512145, 2404879675441, 370371188237525, 69348874393137901, 15514534163557086905, 4087072509293123892361, 1252259641403629865468285, 441543893249023104553682821, 177519391579539289436664789665, 80723299235887898062168247453281, 41222060339517702122347079671259045, 23489580527043108252017828576198947741, 14851150718114980017877156781405826684425, 10364622733519612119397957304745185976310201]
private def cosAt (j : ℕ) : ℚ :=
  if j%2=0 then (-1:ℚ)^(j/2)/(j.factorial:ℚ) else 0
private def secAt (j : ℕ) : ℚ :=
  if j%2=0 then (secValues[j/2]?.getD 0 : ℚ)/(j.factorial:ℚ) else 0

-- Verify the supplied inverse-cosine coefficients by multiplying through degree 42.
private theorem certificate_row (n : Fin 43) :
    ∑ k ∈ range (n.val+1), cosAt k * secAt (n.val-k) = (if n.val=0 then 1 else 0) := by
  have rows : ∀ j : Fin 43, ∑ k ∈ range (j.val+1),
      cosAt k * secAt (j.val-k) = (if j.val=0 then 1 else 0) := by
    set_option maxRecDepth 12000 in
    set_option maxHeartbeats 1000000 in
    decide +kernel
  exact rows n

private theorem cos_at (j : ℕ) : coeff j (PowerSeries.cos ℚ) = cosAt j := by
  simp [PowerSeries.cos, cosAt, Nat.even_iff]

private theorem sec_agrees :
    (X : ℚ⟦X⟧)^43 ∣ (PowerSeries.cos ℚ)⁻¹ - PowerSeries.mk secAt := by
  have hcos : constantCoeff (PowerSeries.cos ℚ) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, cos_at]
    norm_num [cosAt]
  have hprod : (X : ℚ⟦X⟧)^43 ∣ 1 - PowerSeries.cos ℚ * PowerSeries.mk secAt := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro j hj
    rw [map_sub, sub_eq_zero, coeff_one, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simpa only [cos_at, coeff_mk] using (certificate_row ⟨j,hj⟩).symm
  have hh := dvd_mul_of_dvd_right hprod (PowerSeries.cos ℚ)⁻¹
  rwa [mul_sub, mul_one, ← mul_assoc, PowerSeries.inv_mul_cancel _ hcos, one_mul] at hh

private theorem secant_table (i : ℕ) (hi : i≤21) :
    secant i = (secValues[i]?.getD 0 : ℚ) := by
  have hc := PowerSeries.X_pow_dvd_iff.mp sec_agrees (2*i) (by omega)
  rw [map_sub, sub_eq_zero, coeff_mk] at hc
  rw [secant, hc]
  have hd : (2*i)/2=i := by omega
  simp [secAt, hd]
  field_simp

theorem secant_mod_example : seq 1=0 ∧ ∃m:ℤ, seq 21=(m:ℚ) ∧ m%25=20 := by
  let tableTerm (n : ℕ) : ℚ :=
    (∑ i ∈ range (n+1), (-1:ℚ)^(n-i)*(n.choose i:ℚ)*(secValues[i]?.getD 0:ℚ))/2^n
  have hv (n : ℕ) (hn : n≤21) : seq n = tableTerm n := by
    unfold seq tableTerm
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [secant_table i (by have := Finset.mem_range.mp hi; omega)]
  rw [hv 1 (by decide), hv 21 (by decide)]
  exact ⟨by decide +kernel, 4795850293421766287309338534240208820, by decide +kernel, by decide⟩
end OMA.S_oeis_a135594

namespace OMA.S_oeis_a135594

/-- The counterexample precludes every period dividing the totient of 25. -/
theorem no_totient_period :
    ¬ ∃ d : ℕ, d ∣ Nat.totient 25 ∧ ∀ n : ℕ, 1≤n →
      ∃ z : ℤ, seq (n+d)=seq n+25*(z:ℚ) := by
  rintro ⟨d,⟨k,hk⟩,period⟩
  have hφ : Nat.totient 25=20 := by decide
  rw [hφ] at hk
  have iter (j:ℕ) : ∃z:ℤ,seq (1+d*j)=seq 1+25*(z:ℚ) := by
    induction j with
    | zero => exact ⟨0,by simp⟩
    | succ j ih =>
      obtain ⟨a,ha⟩:=ih
      obtain ⟨b,hb⟩:=period (1+d*j) (by omega)
      refine ⟨a+b,?_⟩
      rw [Nat.mul_succ,←Nat.add_assoc,hb,ha,Int.cast_add];ring
  obtain ⟨z,hz⟩:=iter k
  obtain ⟨h1,m,hm,hmod⟩:=secant_mod_example
  rw [←hk,h1,show 1+20=21 by decide,hm,zero_add] at hz
  have he : m=25*z := by exact_mod_cast hz
  omega
end OMA.S_oeis_a135594

theorem OMA.solution : type_of% @OMA.S_oeis_a135594.main := by
  refine ⟨?_, OMA.S_oeis_a135594.secant_mod_example, OMA.S_oeis_a135594.no_totient_period⟩
  intro n
  exact (OMA.S_oeis_a135594.cf_stability BalaProof.G BalaProof.Gzero BalaProof.Grec n).trans (BalaProof.transform n)
