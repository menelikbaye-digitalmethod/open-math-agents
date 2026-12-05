import OMAStatements.S_oeis_a227845
import Mathlib

/- Finite application of Zhi-Wei Sun, Acta Arith. 156 (2012), (1.2) and
Theorem 1.3(i), to Hanna and Bala’s A227845. The required vanishing is
proved below using Mathlib’s shifted-Legendre symmetry and Taylor formula. -/

namespace Bala
open Polynomial Finset
noncomputable section

def moment (a b : ℕ) : ℚ :=
  ((2*a).factorial:ℚ)*(2*b).factorial /
    (4^(a+b)*(a.factorial:ℚ)*b.factorial*(a+b).factorial)

lemma moment_sym (a b : ℕ) : moment a b=moment b a := by unfold moment;rw [Nat.add_comm a b];ring

lemma moment_rec (a b : ℕ) : moment a (b+1)=moment a b-moment (a+1) b := by
  simp only [moment,show 2*(a+1)=2*a+1+1 by omega,show 2*(b+1)=2*b+1+1 by omega,
    show a+1+b=a+b+1 by omega,show a+(b+1)=a+b+1 by omega,Nat.factorial_succ,pow_succ]
  push_cast;field_simp;ring

lemma moment_zero (a : ℕ) : moment a 0=((2*a).choose a:ℚ)/4^a := by
  have hh : ((2*a).choose a:ℚ)*a.factorial*a.factorial=(2*a).factorial := by
    exact_mod_cast (show (2*a).choose a*a.factorial*a.factorial=(2*a).factorial by
      simpa only [show 2*a-a=a by omega] using Nat.choose_mul_factorial_mul_factorial (show a≤2*a by omega))
  simp [moment];field_simp;linear_combination -hh

def L : ℚ[X] →ₗ[ℚ] ℚ := Polynomial.lsum fun n => (moment n 0) • LinearMap.id

lemma L_mono (n : ℕ) (a : ℚ) : L (C a*X^n)=a*moment n 0 := by
  rw [C_mul_X_pow_eq_monomial,L,lsum_apply,sum_monomial_index]
  · simp [mul_comm]
  · simp

lemma L_pure (n : ℕ) : L (X^n)=moment n 0 := by simpa using L_mono n 1

lemma L_mixed (a b : ℕ) : L (X^a*(1-X)^b)=moment a b := by
  induction b generalizing a with
  | zero => simpa using L_pure a
  | succ b ih =>
    rw [show (X:ℚ[X])^a*(1-X)^(b+1)=X^a*(1-X)^b-X^(a+1)*(1-X)^b by ring,map_sub,ih,ih,moment_rec]

lemma symmetric (f : ℚ[X]) : L (f.comp (1-X))=L f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => simp only [add_comp,map_add,hf,hg]
  | monomial n a =>
    rw [←C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,←smul_eq_C_mul,map_smul,L_mono]
    have hh:=L_mixed 0 n
    simpa [moment_sym 0 n,mul_comm] using congrArg (fun q : ℚ=>a*q) hh

lemma odd_sum {n : ℕ} (hn : Odd n) :
    ∑ k ∈ range (n+1), ((-1:ℚ)^k*(n.choose k)*((n+k).choose n))*((2*k).choose k)/4^k = 0 := by
  let f := (shiftedLegendre n).map (Int.castRingHom ℚ)
  have sym := Polynomial.neg_one_pow_mul_shiftedLegendre_comp_one_sub_X_eq n
  have S := congrArg (fun q : ℤ[X]=>q.map (Int.castRingHom ℚ)) sym
  simp only [Polynomial.map_neg,Polynomial.map_one,
    map_comp,Polynomial.map_sub,map_X,hn.neg_one_pow,neg_one_mul] at S
  change -f.comp (1-X)=f at S
  have H : L f=0 := by have eq:=congrArg L S;rw [map_neg,symmetric] at eq;linarith
  dsimp [f,shiftedLegendre] at H
  simp only [Polynomial.map_sum,Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,
    map_sum,L_mono,moment_zero,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,
    Int.cast_natCast,Int.coe_castRingHom] at H
  convert H using 1;apply sum_congr rfl;intro k hk;ring
end
end Bala

namespace Bala
open Polynomial Finset
noncomputable section
abbrev Mod (p : ℕ) := ZMod (p^2)

lemma odd_zero (P n : ℕ) (hn : Odd n) (hnP : n≤P) :
    ∑ k ∈ range (P+1), (4:ℤ)^(P-k)*(-1)^k*n.choose k*((n+k).choose n)*((2*k).choose k)=0 := by
  have H := odd_sum hn
  have H' : ∑ k ∈ range (n+1), (4:ℚ)^(P-k)*(-1)^k*n.choose k*((n+k).choose n)*((2*k).choose k)=0 := by
    calc
      _ = ∑ k ∈ range (n+1), (4:ℚ)^P*(((-1:ℚ)^k*(n.choose k)*((n+k).choose n))*((2*k).choose k)/4^k) := by
        apply sum_congr rfl;intro k hk
        have le : k≤P := by simp at hk;omega
        rw [show (4:ℚ)^P=4^(P-k)*4^k by rw [←pow_add,Nat.sub_add_cancel le]]
        field_simp
      _ = 0 := by rw [←mul_sum,H,mul_zero]
  have Hn : ∑ k ∈ range (n+1), (4:ℤ)^(P-k)*(-1)^k*n.choose k*((n+k).choose n)*((2*k).choose k)=0 := by
    exact_mod_cast H'
  rw [←Hn];symm
  apply sum_subset (range_mono (by omega))
  intro k hk h;have : n<k := by simpa using h
  simp [Nat.choose_eq_zero_of_lt this]

def fall {R : Type*} [CommRing R] (x : R) (k : ℕ) := ∏ i ∈ range k, (x-i)
lemma fall_succ {R : Type*} [CommRing R] (x : R) (k : ℕ) :
    fall x (k+1)=fall x k*(x-k) := Finset.prod_range_succ ..

lemma fall_nat {R : Type*} [CommRing R] (n k : ℕ) :
    fall (n:R) k = (k.factorial:R)*n.choose k := by
  by_cases h : k≤n
  · rw [←Nat.cast_mul,←Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_prod_range,
      Nat.cast_prod,fall];apply prod_congr rfl;intro i hi
    rw [Nat.cast_sub (by simp at hi;omega)]
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<k)]; simp only [Nat.cast_zero,mul_zero]
    exact Finset.prod_eq_zero (mem_range.mpr (by omega : n<k)) (sub_self _)

lemma fall_neg {R : Type*} [CommRing R] (n k : ℕ) :
    fall (-1-(n:R)) k=(-1:R)^k * k.factorial*((n+k).choose n) := by
  rw [Nat.choose_symm_add, mul_assoc,←Nat.cast_mul,←Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_prod_range,Nat.cast_prod]
  unfold fall
  calc
    _ = ∏ i ∈ range k, (-1:R)*((n+1+i:ℕ):R) := by apply prod_congr rfl;intro i hi;push_cast;ring
    _ = _ := by rw [prod_mul_distrib];simp

lemma factorial_unit {p k : ℕ} (hp : p.Prime) (hk : k<p) : IsUnit (k.factorial:Mod p) :=
  (ZMod.isUnit_iff_coprime ..).mpr ((hp.coprime_factorial_of_lt hk).symm.pow_right 2)

def bn (p k : ℕ) (v : (Mod p)[X]) : (Mod p)[X] :=
  C (k.factorial:Mod p)⁻¹ * fall v k
lemma eval_bn (p k : ℕ) (w : Mod p) (v : (Mod p)[X]) :
    (bn p k v).eval w=(k.factorial:Mod p)⁻¹ * fall (v.eval w) k := by
  simp [bn,fall,eval_prod]

def term (p k : ℕ) : (Mod p)[X] := C (((2*k).choose k:ℕ):Mod p) * bn p k X * bn p k (-1-X)
def Psum (p : ℕ) : (Mod p)[X] := ∑ k ∈ range p, C ((4:Mod p)^(p-1-k)) * term p k

lemma eval_term_nat {p k : ℕ} (hp : p.Prime) (hk : k<p) (r : ℕ) :
    (term p k).eval (r:Mod p)=(-1:Mod p)^k*r.choose k*((r+k).choose r)*((2*k).choose k) := by
  simp only [term,eval_mul,eval_C,eval_bn,eval_X,eval_sub,eval_neg,eval_one,fall_nat,fall_neg]
  have h:=ZMod.inv_mul_of_unit _ (factorial_unit hp hk)
  linear_combination ( ((2*k).choose k:Mod p)*(-1)^k*r.choose k*((r+k).choose r)*
    ((k.factorial:Mod p)⁻¹*k.factorial+1)) *h

lemma eval_odd {p r : ℕ} (hp : p.Prime) (hr : r<p) (odd : Odd r) :
    (Psum p).eval (r:Mod p)=0 := by
  simp only [Psum,eval_finsetSum,eval_mul,eval_C]
  have H:=congrArg (fun z : ℤ => (z:Mod p)) (odd_zero (p-1) r odd (by omega))
  push_cast at H
  rw [show p-1+1=p by omega] at H
  convert H using 1;apply sum_congr rfl;intro k hk;rw [eval_term_nat hp (mem_range.mp hk) r];ring

lemma eval_sym (p : ℕ) (w : Mod p) : (Psum p).eval (-1-w)=(Psum p).eval w := by
  simp only [Psum,eval_finsetSum,eval_mul,eval_C,term,eval_bn,eval_X,eval_sub,eval_neg,eval_one]
  simp only [sub_sub_cancel];apply sum_congr rfl;intro k hk;ring

lemma critical {p : ℕ} (hp : p.Prime) (r : ℕ) (hr : r<p) (ro : Odd r) (po : Odd p)
    (u : Mod p) : (Psum p).eval ((r:Mod p)-(p:Mod p)*u)=0 := by
  have Pr : (Psum p).eval (r:Mod p)=0 := eval_odd hp hr ro
  have PS : (p:Mod p)^2=0 := by norm_cast; simp [Mod]
  have Prp : (Psum p).eval ((r:Mod p)-p)=0 := by
    have R:=eval_odd hp (r:=p-1-r) (by omega) (by rcases po with ⟨a,ha⟩;rcases ro with ⟨b,hb⟩;exact ⟨a-b-1,by omega⟩)
    rw [←eval_sym] at R
    convert R using 2
    rw [Nat.cast_sub (by omega : r≤p-1),Nat.cast_sub (by omega : 1≤p)]
    push_cast;ring
  rw [sub_eq_add_neg,eval_add_of_sq_eq_zero _ _ _ (by rw [neg_sq];exact PS),Pr,zero_add] at Prp
  rw [sub_eq_add_neg,eval_add_of_sq_eq_zero _ _ _ (by rw [neg_sq,mul_pow,PS,zero_mul]),Pr,zero_add]
  linear_combination u * Prp
end
end Bala

namespace Bala
open OMA.S_oeis_a227845 Finset

def u (h k : ℕ) := (h+k).choose (2*k)
def c (k : ℕ) := (2*k).choose k
def w (k : ℕ) := c k * c (2*k)

lemma collapse (n : ℕ) : a n=∑ k ∈ range (n/2+1), ((n-k).choose k)^2*c (n-2*k) := by
  unfold a;apply sum_congr rfl;intro k hk
  rw [c,←Nat.sum_range_choose_sq, mul_sum];apply sum_congr rfl;intro i hi
  rw [←mul_pow, Nat.choose_mul (show k≤k+i by omega)]
  rw [show n-k-k=n-2*k by omega,show k+i-k=i by omega,mul_pow]

lemma sequence (h : ℕ) : a (2*h)=∑ k ∈ range (h+1), (u h k)^2*c (2*k) := by
  rw [collapse,show 2*h/2=h by omega]
  rw [←sum_range_reflect (fun k=>((2*h-k).choose k)^2*c (2*h-2*k)) (h+1)]
  apply sum_congr rfl;intro k hk
  have kh : k≤h := by simpa using hk
  simp only [Nat.add_sub_cancel,show 2*h-(h-k)=h+k by omega,show 2*h-2*(h-k)=2*k by omega]
  rw [u,Nat.choose_symm_of_eq_add (a:=h-k) (b:=2*k) (by omega : h+k=h-k+2*k)]

lemma cstep (k : ℕ) : (k+1)*c (k+1)=2*(2*k+1)*c k := Nat.succ_mul_centralBinom_succ k

lemma wstep (k : ℕ) : (k+1)^2*w (k+1)=4*(4*k+1)*(4*k+3)*w k := by
  have h1 := cstep k
  have h2 := cstep (2*k)
  have h3 := cstep (2*k+1)
  change (k+1)^2*(c (k+1)*c (2*k+2))=_ 
  rw [w]
  apply Nat.mul_left_cancel (show 0<2*(2*k+1) by positivity)
  calc
    _ = ((k+1)*c (k+1))*((2*k+2)*c (2*k+1+1))*(2*k+1) := by ring
    _ = _ := by rw [h1,h3];linear_combination (2*(2*k+1)*c k*2*(2*(2*k+1)+1))*h2

lemma ustep (h k : ℕ) (kh : k<h) : (2*k+2)*(2*k+1)*u h (k+1)=(h+k+1)*(h-k)*u h k := by
  have h1:=Nat.add_one_mul_choose_eq (h+k) (2*k+1)
  have h2:=Nat.choose_succ_right_eq (h+k) (2*k)
  rw [show h+k-2*k=h-k by omega] at h2
  unfold u
  rw [show h+(k+1)=h+k+1 by omega,show 2*(k+1)=2*k+1+1 by omega]
  calc
    _ = ((h+k+1).choose (2*k+1+1)*(2*k+1+1))*(2*k+1) := by ring
    _ = _ := by rw [←h1];linear_combination (h+k+1)*h2

end Bala

namespace Bala
open OMA.S_oeis_a227845 Polynomial Finset
noncomputable section

lemma unit_lt {p k : ℕ} (hp : p.Prime) (kp : 0<k) (hk : k<p) : IsUnit (k:Mod p) :=
  (ZMod.isUnit_iff_coprime ..).mpr ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt kp hk)).symm.pow_right 2)

def bv (p k : ℕ) (x : Mod p) := (k.factorial:Mod p)⁻¹*fall x k

lemma bv_scale {p k : ℕ} (hp : p.Prime) (hk : k<p) (x : Mod p) :
    (k.factorial:Mod p)*bv p k x=fall x k := by
  rw [bv,←mul_assoc,ZMod.mul_inv_of_unit _ (factorial_unit hp hk),one_mul]

lemma bv_step {p k : ℕ} (hp : p.Prime) (hk : k+1<p) (x : Mod p) :
    ((k:Mod p)+1)*bv p (k+1) x=(x-k)*bv p k x := by
  apply (factorial_unit hp (by omega : k<p)).mul_left_cancel
  calc
    _ = ((k+1).factorial:Mod p)*bv p (k+1) x := by push_cast [Nat.factorial_succ];ring
    _ = _ := by rw [bv_scale hp hk,fall_succ,←bv_scale hp (by omega : k<p) x];ring

lemma bin_pair {p : ℕ} (hp : p.Prime) (x y : Mod p)
    (xy : ∀ t : Mod p, 16*(x-t)*(y-t)=(4*t+1)*(4*t+3))
    (k : ℕ) (hk : k<p) :
    (64:Mod p)^k*bv p k x*bv p k y=w k := by
  induction k with
  | zero => simp [bv,fall,w,c]
  | succ k ih =>
    have hunit : IsUnit ((k:Mod p)+1) := by simpa using unit_lt hp (Nat.zero_lt_succ k) hk
    apply (hunit.pow 2).mul_left_cancel
    have WX : (((k:Mod p)+1)^2)*(w (k+1):Mod p)=4*(4*k+1)*(4*k+3)*(w k:Mod p) := by
      simpa only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:Mod p)) (wstep k)
    rw [WX,←ih (by omega)]
    calc
      _ = 4*64^k*(16*(((k:Mod p)+1)*bv p (k+1) x)*(((k:Mod p)+1)*bv p (k+1) y)) := by ring
      _ = _ := by rw [bv_step hp hk,bv_step hp hk];linear_combination (4*64^k*bv p k x*bv p k y)*xy (k:Mod p)

lemma center_step {p h : ℕ} (hp : p.Prime) (ph : p=2*h+1) {k : ℕ} (kh : k<h) :
    8*((k:Mod p)+1)*(u h (k+1):Mod p)= -(2*k+1)*(u h k:Mod p) := by
  have uns : IsUnit (2*(k:Mod p)+1) := by
    simpa using unit_lt hp (show 0<2*k+1 by omega) (show 2*k+1<p by omega)
  apply uns.mul_left_cancel
  have uu : (2*(k:Mod p)+2)*(2*k+1)*(u h (k+1):Mod p)=
      ((h:Mod p)+k+1)*(h-k)*(u h k:Mod p) := by
    have e := congrArg (fun n : ℕ => (n:Mod p)) (ustep h k kh)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_sub kh.le,Nat.cast_one,Nat.cast_ofNat] using e
  have PP : (2*(h:Mod p)+1)^2=0 := by
    have hP : (p:Mod p)^2=0 := by norm_cast;simp [Mod]
    have e : (p:Mod p) = 2*h+1 := by simpa using congrArg (fun n : ℕ => (n:Mod p)) ph
    rwa [←e]
  linear_combination 4*uu + (u h k:Mod p)*PP

lemma center {p h : ℕ} (hp : p.Prime) (ph : p=2*h+1) (k : ℕ) (hk : k≤h) :
    (-16:Mod p)^k*(u h k:Mod p)=c k := by
  induction k with
  | zero => simp [u,c]
  | succ k ih =>
    have un : IsUnit ((k:Mod p)+1) := by simpa using unit_lt hp (Nat.zero_lt_succ k) (show k+1<p by omega)
    apply un.mul_left_cancel
    have CS : ((k:Mod p)+1)*(c (k+1):Mod p)=2*(2*k+1)*(c k:Mod p) := by
      simpa only [c,Nat.centralBinom,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using congrArg (fun n : ℕ => (n:Mod p)) (Nat.succ_mul_centralBinom_succ k)
    rw [CS,←ih (by omega)]
    linear_combination (-2*(-16:Mod p)^k)*center_step hp ph (show k<h by omega)

end
end Bala

namespace Bala
open OMA.S_oeis_a227845 Polynomial Finset
noncomputable section

lemma term_value {p : ℕ} (hp : p.Prime) (x : Mod p)
    (xy : ∀ t : Mod p, 16*(x-t)*(-1-x-t)=(4*t+1)*(4*t+3))
    (k : ℕ) (hk : k<p) : (64:Mod p)^k*(term p k).eval x=(c k:Mod p)^2*c (2*k) := by
  have B:=bin_pair hp x (-1-x) xy k hk
  simp only [w,Nat.cast_mul] at B
  simp only [term,eval_mul,eval_C,eval_bn,eval_X,eval_sub,eval_neg,eval_one]
  change 64^k*((c k:Mod p)*bv p k x*bv p k (-1-x))=_
  linear_combination (c k:Mod p)*B

lemma term_actual {p h : ℕ} (hp : p.Prime) (ph : p=2*h+1) (p5 : 5≤p) (x : Mod p)
    (xy : ∀ t : Mod p,16*(x-t)*(-1-x-t)=(4*t+1)*(4*t+3))
    (k : ℕ) (hk : k<p) :
    (term p k).eval x = (4:Mod p)^k*(u h k:Mod p)^2*c (2*k) := by
  have un : IsUnit (64:Mod p) := by
    have two : IsUnit (2:Mod p) := by simpa using unit_lt hp (by decide : 0<2) (show 2<p by omega)
    convert two.pow 6 using 1;norm_num
  apply (un.pow k).mul_left_cancel
  rw [term_value hp x xy k hk]
  by_cases kh : k≤h
  · rw [←center hp ph k kh]
    have eq : ((-16:Mod p)^k)^2=64^k*4^k := by
      rw [←mul_pow,←pow_mul,Nat.mul_comm,pow_mul];congr 1;ring
    rw [mul_pow,eq];ring
  · have big:=hp.dvd_choose (a:=k) (b:=2*k) hk (by omega) (by omega)
    obtain ⟨d,hd⟩:=big
    change c k=p*d at hd
    have zz : (c k:Mod p)^2=0 := by
      have z : (p:Mod p)^2=0 := by norm_cast;simp [Mod]
      rw [hd,Nat.cast_mul,mul_pow,z,zero_mul]
    rw [zz,show u h k=0 by exact Nat.choose_eq_zero_of_lt (by omega)];simp

lemma classify {p : ℕ} (hp : p.Prime) (res : p%8=5 ∨ p%8=7) : p^2 ∣ a (p-1) := by
  let h:=(p-1)/2
  let r:=p/4
  have p5 : 5≤p := by omega
  have ph : p=2*h+1 := by dsimp [h];omega
  have hr : r<p := by dsimp [r];omega
  have ro : Odd r := ⟨p/8,by dsimp [r];omega⟩
  have po : Odd p := ⟨h,ph⟩
  have four : IsUnit (4:Mod p) := by simpa using unit_lt hp (by decide : 0<4) (show 4<p by omega)
  let x : Mod p := r-p*(4:Mod p)⁻¹
  have x4 : 4*x=(4*(r:Mod p)-p) := by
    dsimp [x];linear_combination -(p:Mod p)*(ZMod.mul_inv_of_unit _ four)
  have xy : ∀ t : Mod p,16*(x-t)*(-1-x-t)=(4*t+1)*(4*t+3) := by
    intro t
    rcases res with rr|rr
    · have h4 : 4*r+1=p := by dsimp [r];omega
      have he : 4*(r:Mod p)+1=p := by simpa using congrArg (fun n : ℕ => (n:Mod p)) h4
      have hX : 4*x= -1 := by linear_combination x4+he
      linear_combination -(4*x+3)*hX
    · have h4 : 4*r+3=p := by dsimp [r];omega
      have he : 4*(r:Mod p)+3=p := by simpa using congrArg (fun n : ℕ => (n:Mod p)) h4
      have hX : 4*x= -3 := by linear_combination x4+he
      linear_combination -(4*x+1)*hX
  have HH := critical hp r hr ro po (4:Mod p)⁻¹
  change (Psum p).eval x=0 at HH
  simp only [Psum,eval_finsetSum,eval_mul,eval_C] at HH
  have HH' : (4:Mod p)^(p-1)*∑ k ∈ range p, (u h k:Mod p)^2*c (2*k)=0 := by
    rw [mul_sum];rw [←HH];apply sum_congr rfl;intro k hk
    rw [term_actual hp ph p5 x xy k (mem_range.mp hk)]
    rw [show (4:Mod p)^(p-1)=4^(p-1-k)*4^k by rw [←pow_add,Nat.sub_add_cancel (by simp at hk;omega)]]
    ring
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [show p-1=2*h by omega,sequence]
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow]
  have drop : ∑ k ∈ range (h+1), (u h k:Mod p)^2*c (2*k)=∑ k ∈ range p,(u h k:Mod p)^2*c (2*k) := by
    apply sum_subset (range_mono (by omega))
    intro k hk hs;have : h<k := by simpa using hs
    simp [u,Nat.choose_eq_zero_of_lt (show h+k<2*k by omega)]
  rw [drop]
  exact (four.pow (p-1)).mul_left_cancel (by simpa using HH')
end
end Bala

namespace Bala
open OMA.S_oeis_a227845

lemma order_residue {p : ℕ} (hp : p.Prime) (nz : (-2:ZMod p)≠0) (ho : orderOf (-2:ZMod p)=p-1) :
    p%8=5 ∨ p%8=7 := by
  have : Fact p.Prime := ⟨hp⟩
  have p2 : p≠2 := by rintro rfl;exact nz (by decide)
  have odd:=hp.odd_of_ne_two p2
  obtain ⟨j,ej⟩:=odd
  have jp : 0<j := by have:=hp.two_le;omega
  have non : ¬ IsSquare (-2:ZMod p) := by
    rintro ⟨w,hw⟩
    have wn : w≠0 := by rintro rfl;exact nz (hw.trans (zero_mul _))
    have hpow : (-2:ZMod p)^j=1 := by
      rw [hw,←pow_two,←pow_mul,show 2*j=p-1 by omega]
      exact ZMod.pow_card_sub_one_eq_one wn
    have hle := orderOf_le_of_pow_eq_one jp hpow
    omega
  rw [ZMod.exists_sq_eq_neg_two_iff p2] at non
  omega

theorem result : Statement := fun _ hp =>
  ⟨fun ⟨hn,ho⟩=>classify hp (order_residue hp hn ho),classify hp⟩
end Bala

theorem OMA.solution : type_of% @OMA.S_oeis_a227845.main := Bala.result
