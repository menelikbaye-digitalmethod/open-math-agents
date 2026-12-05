import OMAReductions.R_oeis_a227864_R1_H2_R1
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.NumberTheory.Pell
import Mathlib.NumberTheory.FLT.Four
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Factorization.PrimePow

/-! Classify composite values of the half-root reversal using coprime norm factors and the Pell equation. The exclusion of powers of exponent at least three formalizes Theorem 4 of Liqun Tao, A Note on Two Diophantine Equations (2012). -/

namespace A227864.MinusTwo

abbrev R := Zsqrtd (-2)

private def quotient (x y : R) : R :=
  if y=0 then 0 else
    let u := x*star y
    let m := y.norm.natAbs
    ⟨u.re.bdiv m,u.im.bdiv m⟩

private theorem norm_pos {y : R} (nonzero : y≠0) : 0<y.norm :=
  lt_of_le_of_ne (Zsqrtd.norm_nonneg (by decide) y)
    (Ne.symm (fun h => nonzero ((Zsqrtd.norm_eq_zero_iff (by decide) y).mp h)))

private theorem balanced_bound (v : ℤ) {m : ℕ} (pos : 0 < m) :
    4*(v.bmod m)^2≤(m:ℤ)^2 := by
  have low := Int.le_bmod (x:=v) pos
  have high := Int.bmod_lt (x:=v) pos
  nlinarith only [mul_nonneg (show 0≤(m:ℤ)-2*v.bmod m by omega)
    (show 0≤(m:ℤ)+2*v.bmod m by omega)]

private theorem smaller (x : R) {y : R} (nonzero : y≠0) :
    (x-y*quotient x y).norm.natAbs < y.norm.natAbs := by
  let m := y.norm.natAbs
  let u := x*star y
  let r := x-y*quotient x y
  have pos := norm_pos nonzero
  have cast : (m:ℤ)=y.norm := Int.natAbs_of_nonneg pos.le
  have mp : 0 < m := by omega
  have identity : r*star y=u-(y.norm:R)*quotient x y := by
    dsimp only [u,r]; rw [Zsqrtd.norm_eq_mul_conj]; ring
  have quotient_coords : quotient x y=⟨u.re.bdiv m,u.im.bdiv m⟩ := by
    rw [quotient,if_neg nonzero]
  have coords : r*star y=⟨u.re.bmod m,u.im.bmod m⟩ := by
    rw [identity,quotient_coords]
    ext
    · simp only [Zsqrtd.re_sub,Zsqrtd.re_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
        mul_zero,zero_mul,add_zero]
      rw [←cast]; linarith only [Int.bdiv_add_bmod u.re m]
    · simp only [Zsqrtd.im_sub,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
        zero_mul,add_zero]
      rw [←cast]; linarith only [Int.bdiv_add_bmod u.im m]
  have norm := congrArg Zsqrtd.norm coords
  rw [Zsqrtd.norm_mul,Zsqrtd.norm_conj] at norm
  change r.norm*y.norm=u.re.bmod m*u.re.bmod m-(-2)*u.im.bmod m*u.im.bmod m at norm
  have a := balanced_bound u.re mp
  have b := balanced_bound u.im mp
  rw [cast] at a b
  have strict : r.norm<y.norm := by
    by_contra! bad
    nlinarith only [a,b,norm,mul_nonneg (sub_nonneg.mpr bad) pos.le,
      mul_pos pos pos]
  have non := Zsqrtd.norm_nonneg (by decide) r
  change r.norm.natAbs < m
  omega

scoped instance euclidean : EuclideanDomain R :=
  { (inferInstance : CommRing R), (inferInstance : Nontrivial R) with
    quotient := quotient
    remainder := fun a b => a-b*quotient a b
    quotient_zero := fun _ => by simp [quotient]
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := fun a b => a.norm.natAbs<b.norm.natAbs
    r_wellFounded := (measure (fun a : R => a.norm.natAbs)).wf
    remainder_lt := fun x _ h => smaller x h
    mul_left_not_lt := fun a b nz => by
      have bp := norm_pos nz
      change ¬(a*b).norm.natAbs<a.norm.natAbs
      rw [Zsqrtd.norm_mul,Int.natAbs_mul]
      have h : 0<b.norm.natAbs := by omega
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left a.norm.natAbs h) }

end A227864.MinusTwo

namespace A227864.MinusTwo

open scoped QuadraticAlgebra

abbrev F (m : ℕ) := QuadraticAlgebra (ZMod m) (-2) 0

def reduce (m : ℕ) : R →+* F m where
  toFun z := ⟨z.re,z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [Zsqrtd.re_mul,Zsqrtd.im_mul]

theorem real_dvd_odd_power (w : R) (t : ℕ) : w.re∣(w^(2*t+1)).re := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨k,hk⟩ := ih
    rw [show 2*(t+1)+1=(2*t+1)+2 by omega,pow_add,pow_two,Zsqrtd.re_mul,
      Zsqrtd.im_mul,hk]
    exact ⟨k*(w*w).re-4*(w^(2*t+1)).im*w.im,by ring⟩

theorem real_at_prime {p : ℕ} (hp : p.Prime) (odd : Odd p) (w : R) :
    ((w^p).re:ZMod p)=(w.re:ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : CharP (F p) p := charP_of_injective_algebraMap' (ZMod p) p
  let A := algebraMap (ZMod p) (F p)
  let i : F p := QuadraticAlgebra.omega
  have i₂ : i^2=A (-2) := by ext <;> simp [i,A,pow_two]
  have rep : reduce p w=A w.re+A w.im*i := by ext <;> simp [reduce,A,i]
  change (reduce p (w^p)).re=_
  rw [map_pow,rep,add_pow_char,mul_pow,←map_pow,←map_pow,ZMod.pow_card,ZMod.pow_card]
  obtain ⟨t,ht⟩ := odd
  have imag : i^p=A ((-2)^t)*i := calc
    _=i^(2*t+1) := congrArg (fun k : ℕ => i^k) ht
    _=_ := by rw [pow_succ,pow_mul,i₂,map_pow]
  have pure (r : ZMod p) : (A r*i).re=0 := by simp [A,i]
  rw [imag,←mul_assoc,←map_mul,QuadraticAlgebra.re_add,pure,add_zero]
  rfl

theorem real_one {p : ℕ} (hp : p.Prime) (gt : 2<p) {w : R}
    (h : (w^p).re=1) : w.re=1 := by
  have odd := hp.odd_iff.mpr gt
  obtain ⟨t,ht⟩ := odd
  have d := real_dvd_odd_power w t
  rw [←ht,h] at d
  obtain ⟨k,hk⟩ := d
  apply (Int.eq_one_or_neg_one_of_mul_eq_one hk.symm).resolve_right
  intro no
  have val := real_at_prime hp ⟨t,ht⟩ w
  rw [h,no] at val
  push_cast at val
  have zero : (2:ZMod p)=0 := by linear_combination val
  have dvd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp zero
  have := Nat.le_of_dvd (by decide : 0<2) dvd
  omega

end A227864.MinusTwo

namespace A227864.MinusTwo

open scoped A227864.MinusTwo

theorem norm_units {z : R} (unit : IsUnit z) : z=1 ∨ z= -1 := by
  have val := (Zsqrtd.norm_eq_one_iff' (by decide) z).mpr unit
  change z.re*z.re-(-2)*z.im*z.im=1 at val
  have imag : z.im=0 := by
    by_contra h
    have hsq := Int.add_one_le_of_lt (sq_pos_of_ne_zero h)
    nlinarith [sq_nonneg z.re]
  rw [imag] at val
  have rp : z.re*z.re=1 := by nlinarith
  rcases Int.eq_one_or_neg_one_of_mul_eq_one rp with h|h
  · left; exact Zsqrtd.ext h imag
  · right; exact Zsqrtd.ext h imag

theorem odd_power_lift {x y n : ℕ} (odd : Odd n) (eq : 2*x^2+1=y^n) :
    ∃ z : R, z^n=⟨1,x⟩ := by
  let a : R := ⟨1,x⟩
  have norm : a.norm=(y:ℤ)^n := by
    have hh : 2*(x:ℤ)^2+1=(y:ℤ)^n := by exact_mod_cast eq
    change 1*1-(-2)*(x:ℤ)*x=(y:ℤ)^n
    nlinarith only [hh]
  have prod : a*star a=(y:R)^n := by
    rw [←Zsqrtd.norm_eq_mul_conj,norm,Int.cast_pow,Int.cast_natCast]
  have cop : IsCoprime a (star a) := by
    refine ⟨star a-(x:R)^2,-(x:R)^2,?_⟩
    ext <;> simp [a,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring
  obtain ⟨z,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' cop prod
  rcases norm_units u.isUnit with plus|minus
  · exact ⟨z,by simpa [plus] using hu⟩
  · exact ⟨-z,by rw [odd.neg_pow]; simpa [minus] using hu⟩

theorem fifth_coordinate {x y : ℕ} (pos : 0<x) (eq : 2*x^2+1=y^5) : x=11 := by
  obtain ⟨⟨a,b⟩,pow⟩ := odd_power_lift (by decide : Odd 5) eq
  have re := congrArg Zsqrtd.re pow
  have im := congrArg Zsqrtd.im pow
  simp [pow_succ,Zsqrtd.re_mul,Zsqrtd.im_mul] at re im
  have f : a*(a^4-20*a^2*b^2+20*b^4)=1 := by nlinarith only [re]
  rcases Int.eq_one_or_neg_one_of_mul_eq_one f with h|h <;> subst a
  · have zero : b^2*(b-1)*(b+1)=0 := by nlinarith only [f]
    rcases mul_eq_zero.mp zero with ab|c
    · rcases mul_eq_zero.mp ab with a|v
      · have : b=0 := by by_contra nz; exact (pow_ne_zero 2 nz) a
        subst b; simp at im; omega
      · have : b=1 := by omega
        subst b; norm_num at im; omega
    · have : b= -1 := by omega
      subst b; norm_num at im; omega
  · have impossible : 5*(4*b^2-4*b^4)=2 := by nlinarith only [f]
    omega

end A227864.MinusTwo

namespace A227864.MinusTwo

private theorem exponential_gap (u : ℕ) : 2*(u+2)-1<4^(u+1) := by
  induction u with
  | zero => decide
  | succ u ih => rw [pow_succ 4 (u+1)]; omega

private theorem small_denominator {p j : ℕ} (hp : p.Prime) (large : 2≤j) :
    ((2*j).choose 2).factorization p < 2*(j-1) := by
  have val : (2*j).choose 2=j*(2*j-1) := by
    rw [Nat.choose_two_right,Nat.mul_assoc]; omega
  rw [val]
  have jp : 0<j := by omega
  have ap : 0<2*j-1 := by omega
  have prime := hp.prime
  have close : 2*j-1<p^(2*(j-1)) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le large
    have h₁ := exponential_gap k
    have h₂ := Nat.pow_le_pow_left hp.two_le (2*(j-1))
    have id : (2:ℕ)^(2*(j-1))=4^(k+1) := by rw [pow_mul,show j-1=k+1 by omega]; rfl
    rw [id] at h₂
    omega
  by_contra! hi
  have dvd := (hp.pow_dvd_iff_le_factorization (Nat.mul_pos jp ap).ne').2 hi
  by_cases a : p∣j
  · have no : ¬p∣2*j-1 := by
      intro hit
      have both := Nat.dvd_sub (dvd_mul_of_dvd_right a 2) hit
      rw [show 2*j-(2*j-1)=1 by omega] at both
      exact hp.not_dvd_one both
    have bound := Nat.le_of_dvd jp (prime.pow_dvd_of_dvd_mul_right _ no dvd)
    omega
  · have bound := Nat.le_of_dvd ap (prime.pow_dvd_of_dvd_mul_left _ a dvd)
    omega

private theorem val_mul {p a b : ℕ} (ha : a≠0) (hb : b≠0) :
    (a*b).factorization p=a.factorization p+b.factorization p := by
  rw [Nat.factorization_mul ha hb,Finsupp.add_apply]

theorem higher_binomial_term {p n j D : ℕ} (hp : p.Prime) (Dpos : 0<D)
    (square : p^2∣D) (large : 2≤j) (index : 2*j≤n) :
    p^((D*n.choose 2).factorization p+1) ∣ D^j*n.choose (2*j) := by
  have n₂ : 2≤n := by omega
  have j₂ : 2≤2*j := by omega
  have b₁ := (Nat.choose_pos index).ne'
  have b₂ := (Nat.choose_pos j₂).ne'
  have b₃ := (Nat.choose_pos n₂).ne'
  have b₄ := (Nat.choose_pos (show 2*j-2≤n-2 by omega)).ne'
  have relation := congrArg (fun k : ℕ => k.factorization p) (Nat.choose_mul (n:=n) j₂)
  change ((n.choose (2*j))*((2*j).choose 2)).factorization p =
    ((n.choose 2)*((n-2).choose (2*j-2))).factorization p at relation
  rw [val_mul b₁ b₂,val_mul b₃ b₄] at relation
  have gap := small_denominator hp large
  have vD := (hp.pow_dvd_iff_le_factorization Dpos.ne').1 square
  apply (hp.pow_dvd_iff_le_factorization (mul_ne_zero (pow_ne_zero _ Dpos.ne') b₁)).mpr
  rw [val_mul Dpos.ne' b₃,val_mul (pow_ne_zero _ Dpos.ne') b₁,Nat.factorization_pow,
    Finsupp.smul_apply,smul_eq_mul]
  have mul := Nat.mul_le_mul_left (j-1) vD
  have calcD : j*D.factorization p = D.factorization p+(j-1)*D.factorization p := by
    rw [←Nat.add_one_sub_one j,show j+1-1=j by omega]
    cases j with
    | zero => omega
    | succ k => simp [Nat.succ_mul,Nat.add_comm]
  omega

end A227864.MinusTwo

namespace A227864.MinusTwo

private def realAdd : R →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

theorem imaginary_small {b : ℤ} {n : ℕ} (ge : 2≤n)
    (real : ((⟨1,b⟩:R)^n).re=1) : b.natAbs≤1 := by
  by_contra! large
  obtain ⟨p,hp,dvd⟩ := Nat.exists_prime_and_dvd (show b.natAbs≠1 by omega)
  let D := 2*b.natAbs^2
  let M := p^((D*n.choose 2).factorization p+1)
  let w : R := ⟨0,b⟩
  let term (i : ℕ) : ℤ := (w^i).re*(n.choose i:ℤ)
  have dp : 0<D := by dsimp [D]; positivity
  have dz : (D:ℤ)=2*b^2 := by simp [D,sq_abs]
  have square : p^2∣D := dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd dvd 2) 2
  have w₂ : w^2=(-(D:ℤ):R) := by
    ext <;> simp [w,pow_two,Zsqrtd.re_mul,Zsqrtd.im_mul,dz]
    ring
  have evenRe (j : ℕ) : (w^(2*j)).re=(-(D:ℤ))^j := by
    rw [pow_mul,w₂,←Int.cast_neg,←Int.cast_pow,Zsqrtd.re_intCast]
  have oddRe (j : ℕ) : (w^(2*j+1)).re=0 := by
    rw [pow_succ,pow_mul,w₂,←Int.cast_neg,←Int.cast_pow,Zsqrtd.re_mul,Zsqrtd.im_intCast]
    simp [w]
  have sum : ∑ i ∈ Finset.range (n+1), term i=1 := by
    have id : w+1=(⟨1,b⟩:R) := by ext <;> simp [w]
    change realAdd ((⟨1,b⟩:R)^n)=1 at real
    rw [←id,add_pow,map_sum] at real
    convert real using 1
    apply Finset.sum_congr rfl
    intro i hi
    change (w^i).re*(n.choose i:ℤ)=(w^i*1^(n-i)*(n.choose i:R)).re
    simp [Zsqrtd.re_mul]
  have f₀ : term 0=1 := by simp [term]
  have f₁ : term 1=0 := by simp [term,w]
  have f₂ : term 2= -(D:ℤ)*(n.choose 2:ℤ) := by
    dsimp only [term]
    have := evenRe 1
    simpa using congrArg (fun a : ℤ => a*(n.choose 2:ℤ)) this
  rw [show n+1=3+(n-2) by omega,Finset.sum_range_add] at sum
  have first : ∑ i ∈ Finset.range 3,term i=1-(D:ℤ)*(n.choose 2:ℤ) := by
    simp [Finset.sum_range_succ,f₀,f₁,f₂]; ring
  rw [first] at sum
  have tail : (M:ℤ)∣∑ i ∈ Finset.range (n-2),term (3+i) := by
    apply Finset.dvd_sum
    intro i hi
    have range := Finset.mem_range.mp hi
    rcases Nat.even_or_odd (3+i) with ⟨j,je⟩|⟨j,jo⟩
    · have ji : 3+i=2*j := by omega
      rw [ji]
      have h := higher_binomial_term hp dp square (show 2≤j by omega) (show 2*j≤n by omega)
      have cast : (M:ℤ)∣(D:ℤ)^j*(n.choose (2*j):ℤ) := by exact_mod_cast h
      change (M:ℤ)∣(w^(2*j)).re*(n.choose (2*j):ℤ)
      rw [evenRe,show (-(D:ℤ))^j=(-1:ℤ)^j*(D:ℤ)^j by rw [←mul_pow]; simp,mul_assoc]
      exact dvd_mul_of_dvd_right cast _
    · rw [jo]
      change (M:ℤ)∣(w^(2*j+1)).re*(n.choose (2*j+1):ℤ)
      rw [oddRe,zero_mul]; exact dvd_zero _
  have same : ∑ i ∈ Finset.range (n-2),term (3+i)=((D*n.choose 2:ℕ):ℤ) := by
    push_cast; linarith
  rw [same] at tail
  have returnNat : M∣D*n.choose 2 := by exact_mod_cast tail
  have bad := (hp.pow_dvd_iff_le_factorization (mul_pos dp (Nat.choose_pos ge)).ne').mp returnNat
  omega

end A227864.MinusTwo

namespace A227864.MinusTwo

open scoped QuadraticAlgebra

def beta : R := ⟨1,1⟩
private def v := beta^4
private def state : F 8 := ⟨2,7⟩

private theorem doubling (j : ℕ) :
    ∃ W : R, v^(2^(j+1))=1+(2:R)^(j+3)*W ∧ reduce 8 W=state := by
  induction j with
  | zero => exact ⟨⟨2,7⟩,by decide +kernel,by decide +kernel⟩
  | succ j ih =>
    obtain ⟨W,eq,mod⟩ := ih
    refine ⟨W+(2:R)^(j+2)*W^2,?_,?_⟩
    · rw [pow_succ (2:ℕ) (j+1),pow_mul,eq]
      simp only [pow_succ]; ring
    · simp only [map_add,map_mul,map_pow,map_ofNat,mod]
      rw [pow_add (2:F 8) j 2,mul_assoc,show (2:F 8)^2*state^2=0 by decide +kernel,
        mul_zero,add_zero]

private theorem raise_power (D W : R) (zero : reduce 8 D=0) (m : ℕ) :
    ∃ T : R, (1+D*W)^m=1+D*T ∧ reduce 8 T=(m:F 8)*reduce 8 W := by
  induction m with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨T,eq,mod⟩ := ih
    refine ⟨T+W+D*T*W,?_,?_⟩
    · rw [pow_succ,eq]; ring
    · simp only [map_add,map_mul,zero,zero_mul,add_zero,mod,Nat.cast_succ]; ring

private theorem away {seed : R} (one : seed.re=1)
    (four : (reduce 8 seed*state).re=4) (j m : ℕ) (odd : Odd m) :
    (seed*v^(2^(j+1)*m)).re≠1 := by
  obtain ⟨W,step,mod⟩ := doubling j
  have zero : reduce 8 ((2:R)^(j+3))=0 := by
    rw [map_pow,map_ofNat,pow_add,show (2:F 8)^3=0 by decide +kernel,mul_zero]
  obtain ⟨T,rep,rem⟩ := raise_power _ W zero m
  have id : seed*v^(2^(j+1)*m)=seed+(((2:ℤ)^(j+3):ℤ):R)*(seed*T) := by
    rw [pow_mul,step,rep,Int.cast_pow,Int.cast_ofNat]; ring
  have scalar (k : ℤ) (z : R) : ((k:R)*z).re=k*z.re := by simp [Zsqrtd.re_mul]
  intro hit
  rw [id,Zsqrtd.re_add,one,scalar] at hit
  have st : (seed*T).re=0 := (mul_eq_zero.mp
    (show (2:ℤ)^(j+3)*(seed*T).re=0 by linarith)).resolve_left (by positivity)
  have sz : (reduce 8 (seed*T)).re=0 := by change ((seed*T).re:ZMod 8)=0; rw [st]; simp
  have move : reduce 8 seed*((m:F 8)*state)=(m:F 8)*(reduce 8 seed*state) := by ring
  rw [map_mul,rem,mod,move] at sz
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
    mul_zero,zero_mul,add_zero,four] at sz
  obtain ⟨a,ha⟩ := odd
  rw [ha] at sz; push_cast at sz
  have notzero : (4:ZMod 8)≠0 := by decide
  apply notzero
  have eight : (8:ZMod 8)=0 := by decide
  linear_combination sz-(a:ZMod 8)*eight

private theorem even_step {seed : R} (one : seed.re=1)
    (four : (reduce 8 seed*state).re=4) {k : ℕ} (pos : 0<k) (even : Even k) :
    (seed*v^k).re≠1 := by
  obtain ⟨j,m,om,factor⟩ := Nat.exists_eq_two_pow_mul_odd pos.ne'
  obtain ⟨s,hs⟩ := even
  cases j with
  | zero => simp at factor; obtain ⟨u,hu⟩ := om; omega
  | succ j => rw [factor]; exact away one four j m om

theorem odd_real_one {n : ℕ} (odd : Odd n) (real : (beta^n).re=1) : n=1 ∨ n=5 := by
  obtain ⟨t,ht⟩ := odd
  let k := n/4
  have cases : n=4*k+1 ∨ n=4*k+3 := by dsimp [k]; omega
  rcases cases with first|third
  · rw [first,pow_succ,pow_mul,mul_comm] at real
    change (beta*v^k).re=1 at real
    by_cases small : k≤1
    · omega
    by_cases ev : Even k
    · exact (even_step (seed:=beta) (by decide) (by decide +kernel) (by omega) ev real).elim
    · have ke : Even (k-1) := by obtain ⟨a,ha⟩ := Nat.not_even_iff_odd.mp ev; exact ⟨a,by omega⟩
      have same : beta*v^k=beta^5*v^(k-1) := by
        calc beta*v^k=beta*v^(k-1+1) := by congr 2; omega
             _=beta^5*v^(k-1) := by rw [pow_succ]; dsimp [v]; ring
      rw [same] at real
      exact (even_step (seed:=beta^5) (by decide +kernel) (by decide +kernel) (by omega) ke real).elim
  · have hm : (reduce 4 (beta^n)).re=1 := by change ((beta^n).re:ZMod 4)=1; rw [real]; simp
    have vmod : reduce 4 (beta^4)=1 := by decide +kernel
    rw [third,pow_add,pow_mul,map_mul,map_pow,vmod,one_pow,one_mul] at hm
    exact (show (reduce 4 (beta^3)).re≠1 by decide +kernel).elim hm

end A227864.MinusTwo

namespace A227864.HalfPowerPell

open OMA.S_oeis_a227864
open Pell Pell.Solution₁

def pellUnit : Solution₁ 2 := .mk 3 2 (by decide)

private theorem fundamental : IsFundamental pellUnit := by
  refine ⟨by decide,by decide,?_⟩
  intro b hb
  change 3≤b.x
  by_contra! lt
  have eq : b.x=2 := by omega
  have h := b.prop
  rw [eq] at h
  omega

private theorem real_increases : StrictMono (fun n : ℕ => (pellUnit^n).x) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have px := x_pow_pos (a:=pellUnit) (by decide) n
  have py : 0≤(pellUnit^n).y := by
    cases n with
    | zero => simp
    | succ m => exact (y_pow_succ_pos (a:=pellUnit) (by decide) (by decide) m).le
  rw [pow_succ,x_mul]
  change (pellUnit^n).x < (pellUnit^n).x*3+2*((pellUnit^n).y*2)
  omega

private theorem real_dvd_odd (a : Solution₁ 2) (j : ℕ) : a.x∣(a^(2*j+1)).x := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add,pow_two,x_mul,y_mul,hk]
    exact ⟨k*(a*a).x+4*(a^(2*j+1)).y*a.y,by ring⟩

/-- A prime real coordinate of a nontrivial positive Pell solution has dyadic index. -/
theorem prime_square_index {q x : ℕ} (qp : q.Prime) (eq : q^2=2*x^2+1) :
    ∃ j : ℕ, (pellUnit^(2^j)).x=q ∧ (pellUnit^(2^j)).y=x := by
  let point : Solution₁ 2 := .mk q x (by
    have h : (q:ℤ)^2=2*(x:ℤ)^2+1 := by exact_mod_cast eq
    linarith)
  obtain ⟨n,hn⟩ := fundamental.eq_pow_of_nonneg (a:=point) (by change 0 < (q:ℤ); exact_mod_cast qp.pos)
    (by change 0≤(x:ℤ); positivity)
  have hx : (pellUnit^n).x=(q:ℤ) := by rw [←hn]; rfl
  have hy : (pellUnit^n).y=(x:ℤ) := by rw [←hn]; rfl
  have nz : n≠0 := by
    intro zero
    rw [zero,pow_zero,x_one] at hx
    have := qp.two_le
    omega
  obtain ⟨j,m,om,fact⟩ := Nat.exists_eq_two_pow_mul_odd nz
  have val : m=1 := by
    obtain ⟨k,hk⟩ := om
    let a := pellUnit^(2^j)
    have d : a.x ∣ (q:ℤ) := by
      rw [←hx,fact,hk,pow_mul]
      exact real_dvd_odd _ _
    have av : 1<a.x := by
      have h := real_increases (show 0<2^j by positivity)
      simpa [a] using h
    lift a.x to ℕ using (by omega : 0≤a.x) with t ht
    have td : t∣q := by exact_mod_cast d
    have eqv : t=q := (qp.eq_one_or_self_of_dvd t td).resolve_left (by omega)
    by_contra! diff
    have lt : 2^j<n := by
      rw [fact]
      have two : 1 < m := by omega
      simpa using Nat.mul_lt_mul_of_pos_left two (show 0<2^j by positivity)
    have mono := real_increases lt
    change a.x<(pellUnit^n).x at mono
    rw [hx] at mono
    omega
  have same : n=2^j := by simpa [val] using fact
  exact ⟨j,same ▸ hx,same ▸ hy⟩

/-- Fourth powers are impossible without any Diophantine theorem about odd exponents. -/
theorem not_fourth {x y : ℕ} (pos : 0<x) : 2*x^2+1 ≠ y^4 := by
  intro eq
  have yp : y≠0 := by intro z; simp [z] at eq
  have h : 2*(x:ℤ)^2+1=(y:ℤ)^4 := by exact_mod_cast eq
  apply not_fermat_42 (a:=(y:ℤ)) (b:=(x:ℤ)) (c:=(x:ℤ)^2+1)
    (by exact_mod_cast yp) (by exact_mod_cast Nat.ne_of_gt pos)
  nlinarith only [h]

end A227864.HalfPowerPell

namespace A227864.HalfPowerPell

open Pell Pell.Solution₁

private abbrev K := ZMod 93955

private def step (z : K × K) : K × K :=
  (z.1*z.1+2*(z.2*z.2), z.1*z.2+z.2*z.1)

private def coord (j : ℕ) : K × K :=
  (((pellUnit^(2^j)).x:K), ((pellUnit^(2^j)).y:K))

private theorem coord_succ (j : ℕ) : coord (j+1)=step (coord j) := by
  simp only [coord,step,pow_succ 2 j,pow_mul,pow_two,x_mul,y_mul,Int.cast_add,
    Int.cast_mul,Int.cast_ofNat]

private def table : Fin 20 → K × K :=
  ![(577,408),(8172,1057),(53112,81843),(53202,34682),(22902,32993),
    (89587,39152),(13117,58283),(48167,66507),(58147,93888),(17957,6567),
    (577,20188),(8172,90067),(53112,62063),(53202,39627),(22902,52773),
    (89587,34207),(13117,38503),(48167,71452),(58147,19713),(17957,1622)]

private theorem cycle : ∀ i : Fin 20,
    step (table i) = table ⟨(i.val+1)%20,by omega⟩ := by decide

private theorem at_index (k : ℕ) : coord (k+2)=table ⟨k%20,by omega⟩ := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k+1+2=(k+2)+1 by omega,coord_succ,ih,cycle]
    congr 1
    apply Fin.ext
    simp [Nat.add_mod]

private theorem possible : ∀ i : Fin 20, (2*(table i).2+1).val.Coprime 93955 →
    (i.val+2)%20=0 ∨ (i.val+2)%20=4 ∨ (i.val+2)%20=8 := by decide

theorem prime_root_index {p : ℕ} (hp : p.Prime) (large : 43<p) (k : ℕ)
    (root : 2*(pellUnit^(2^(k+2))).y+1=(p:ℤ)) :
    (k+2)%20=0 ∨ (k+2)%20=4 ∨ (k+2)%20=8 := by
  have cop : p.Coprime 93955 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro dv
    change p∣5*19*23*43 at dv
    simp only [hp.dvd_mul] at dv
    rcases dv with ((h|h)|h)|h <;> have := Nat.le_of_dvd (by decide) h <;> omega
  have val := congrArg (fun a : ℤ => (a:K)) root
  push_cast at val
  change 2*(coord (k+2)).2+1=(p:K) at val
  rw [at_index] at val
  let i : Fin 20 := ⟨k%20,by omega⟩
  have unit : IsUnit (2*(table i).2+1) := val.symm ▸ (ZMod.isUnit_iff_coprime _ _).2 cop
  have c : (2*(table i).2+1).val.Coprime 93955 :=
    (ZMod.isUnit_iff_coprime _ _).1 (by rwa [ZMod.natCast_zmod_val])
  have finite := possible i c
  change (k%20+2)%20=0 ∨ (k%20+2)%20=4 ∨ (k%20+2)%20=8 at finite
  simpa [Nat.add_mod] using finite

end A227864.HalfPowerPell

namespace A227864.MinusTwo

open scoped A227864.MinusTwo

theorem odd_prime_exponent {x y l : ℕ} (xp : 0<x) (lp : l.Prime) (large : 2<l)
    (eq : 2*x^2+1=y^l) : x=11 ∧ y=3 ∧ l=5 := by
  have odd := lp.odd_iff.mpr large
  obtain ⟨z,hz⟩ := odd_power_lift odd eq
  have real : (z^l).re=1 := congrArg Zsqrtd.re hz
  have one := real_one lp large real
  have rep : z=(⟨1,z.im⟩:R) := Zsqrtd.ext one rfl
  have small := imaginary_small (b:=z.im) (by omega : 2≤l) (rep ▸ real)
  have coord : z.im=1 ∨ z.im= -1 := by
    have nz : z.im≠0 := by
      intro zero
      have allone : z=1 := Zsqrtd.ext one zero
      rw [allone,one_pow] at hz
      have h : (0:ℤ)=x := congrArg Zsqrtd.im hz
      omega
    omega
  have betaReal : (beta^l).re=1 := by
    rcases coord with pos|neg
    · have same : z=beta := Zsqrtd.ext one pos
      rwa [same] at real
    · have same : z=star beta := Zsqrtd.ext one neg
      rwa [same,←star_pow,Zsqrtd.re_star] at real
  have five := (odd_real_one odd betaReal).resolve_left (by omega)
  subst l
  have xeleven := fifth_coordinate xp eq
  refine ⟨xeleven,?_,rfl⟩
  apply Nat.pow_left_injective (by decide : (5:ℕ)≠0)
  change y^5=3^5
  rw [←eq,xeleven]
  decide

/-- Liqun Tao, A Note on Two Diophantine Equations (2012), Theorem 4. -/
theorem classification {x y n : ℕ} (xp : 0<x) (large : 3≤n) (eq : 2*x^2+1=y^n) :
    x=11 ∧ y=3 ∧ n=5 := by
  have no4 : ¬4∣n := by
    rintro ⟨k,hk⟩
    apply HalfPowerPell.not_fourth (y:=y^k) xp
    rw [eq,hk,Nat.mul_comm 4 k,pow_mul]
  obtain ⟨a,m,om,fact⟩ := Nat.exists_eq_two_pow_mul_odd (show n≠0 by omega)
  have m1 : m≠1 := by
    rintro rfl
    rw [mul_one] at fact
    have a₂ : 2≤a := by
      by_contra! h
      interval_cases a <;> norm_num at fact <;> omega
    apply no4
    rw [fact]
    exact pow_dvd_pow 2 a₂
  obtain ⟨l,lp,dm⟩ := Nat.exists_prime_and_dvd m1
  have llarge : 2<l := by
    have two := lp.two_le
    obtain ⟨u,hu⟩ := om
    by_contra! bad
    have l₂ : l=2 := by omega
    subst l; omega
  have dn : l∣n := fact ▸ dvd_mul_of_dvd_right dm _
  obtain ⟨k,hk⟩ := dn
  have factorPower : 2*x^2+1=(y^k)^l := by rw [eq,hk,Nat.mul_comm l k,pow_mul]
  obtain ⟨xx,prime,exponent⟩ := odd_prime_exponent xp lp llarge factorPower
  have ly : 2≤y := by
    by_contra! bad
    have := Nat.pow_le_pow_left (show y≤1 by omega) k
    simp [prime] at this
  have k₁ : k=1 := by
    by_contra! bad
    have k₂ : 2≤k := by
      by_contra! low
      have : k=0 := by omega
      simp [this] at prime
    have v := (Nat.pow_le_pow_left ly 2).trans (Nat.pow_le_pow_right (by omega : 0<y) k₂)
    omega
  exact ⟨xx,by simpa [k₁] using prime,by simpa [k₁,exponent] using hk⟩

theorem alternatives_of_prime_power {x : ℕ} (large : 11<x) (h : IsPrimePow (2*x^2+1)) :
    (2*x^2+1).Prime ∨ ∃ q : ℕ, q.Prime ∧ q^2=2*x^2+1 := by
  obtain ⟨q,e,qp,ep,eq⟩ := (isPrimePow_nat_iff _).mp h
  have bound : e≤2 := by
    by_contra! ge
    have := (classification (by omega : 0<x) ge eq.symm).1
    omega
  rcases (show e=1 ∨ e=2 by omega) with rfl|rfl
  · left; simpa [←eq] using qp
  · exact Or.inr ⟨q,qp,eq⟩


end A227864.MinusTwo

namespace A227864.MinusTwo

open scoped A227864.MinusTwo

private theorem norm_dvd_square {z : R} {m : ℕ} (div : z ∣ (m : R)) :
    z.norm.natAbs ∣ m^2 := by
  obtain ⟨v,h⟩ := div
  refine ⟨v.norm.natAbs,?_⟩
  have eq := congrArg (fun u : R => u.norm.natAbs) h
  simpa [Zsqrtd.norm_natCast,Zsqrtd.norm_mul,Int.natAbs_mul,pow_two] using eq

private theorem matching_norm {a b m n : ℕ} (prod : a*b=m*n) (cop : m.Coprime n)
    (left : a∣m^2) (right : b∣n^2) : a=m := by
  apply Nat.dvd_antisymm
  · have co : a.Coprime n := (cop.pow_left 2).coprime_dvd_left left
    exact co.dvd_of_dvd_mul_right (prod ▸ dvd_mul_right a b)
  · have co : m.Coprime b := (cop.pow_right 2).coprime_dvd_right right
    exact co.dvd_of_dvd_mul_right (prod.symm ▸ dvd_mul_right m n)

/-- The chosen element splits with exactly the specified rational norms. -/
theorem lift_norm_split {v : R} {m n : ℕ} (norm : v.norm=(m:ℤ)*n)
    (cop : m.Coprime n) :
    ∃ z w : R, z*w=v ∧ z.norm.natAbs=m ∧ w.norm.natAbs=n := by
  have prod : v*star v=(m:R)*n := by
    rw [←Zsqrtd.norm_eq_mul_conj,norm,Int.cast_mul,Int.cast_natCast,Int.cast_natCast]
  have div : v∣(m:R)*n := ⟨star v,prod.symm⟩
  obtain ⟨z,w,dz,dw,eq⟩ := exists_dvd_and_dvd_of_dvd_mul div
  have sizes : z.norm.natAbs*w.norm.natAbs=m*n := by
    simpa [eq,Zsqrtd.norm_mul,Int.natAbs_mul] using congrArg Int.natAbs norm
  have zm := norm_dvd_square dz
  have wn := norm_dvd_square dw
  exact ⟨z,w,eq.symm,matching_norm sizes cop zm wn,
    matching_norm (by simpa [mul_comm] using sizes) cop.symm wn zm⟩

private theorem prime_block {N : ℕ} (large : 1<N) :
    ∃ m n : ℕ, IsPrimePow m ∧ 0<n ∧ m.Coprime n ∧ m*n=N := by
  let r:=N.minFac
  have prime : r.Prime := Nat.minFac_prime (by omega)
  let e:=N.factorization r
  let n:=N/(r^e)
  have ep : 0<e := prime.factorization_pos_of_dvd (by omega) (Nat.minFac_dvd _)
  have fact : r^e*n=N := Nat.ordProj_mul_ordCompl_eq_self N r
  have cop : (r^e).Coprime n := (Nat.coprime_ordCompl prime (by omega : N≠0)).pow_left e
  have np : 0<n := Nat.ordCompl_pos r (by omega : N≠0)
  exact ⟨r^e,n,(isPrimePow_nat_iff _).mpr ⟨r,e,prime,ep,rfl⟩,np,cop,fact⟩

private theorem small_block {N : ℕ} (large : 1<N) (mixed : ¬IsPrimePow N) :
    ∃ m n : ℕ, IsPrimePow m ∧ m≤n ∧ m.Coprime n ∧ m*n=N := by
  obtain ⟨m,n,mp,np,cop,eq⟩ := prime_block large
  by_cases le : m≤n
  · exact ⟨m,n,mp,le,cop,eq⟩
  have nl : 1<n := by
    by_contra! h
    have one : n=1 := by omega
    simp [one] at eq
    exact mixed (eq ▸ mp)
  obtain ⟨a,b,ap,bp,ab,prod⟩ := prime_block nl
  have am : a.Coprime m := cop.symm.coprime_dvd_left ⟨b,prod.symm⟩
  have bound : a ≤ m*b := calc
    a ≤ n := Nat.le_of_dvd (by omega) ⟨b,prod.symm⟩
    _ ≤ m := by omega
    _ ≤ m*b := by simpa using Nat.mul_le_mul_left m bp
  exact ⟨a,m*b,ap,bound,am.mul_right ab,by rw [mul_left_comm,prod,eq]⟩

/-- A whole prime-power block becomes the smaller of the two coprime norms. -/
theorem split_nonpower {x : ℕ} (xp : 0<x) (mixed : ¬IsPrimePow (2*x^2+1)) :
    ∃ z w : R, z*w=⟨1,x⟩ ∧ IsPrimePow z.norm.natAbs ∧
      z.norm.natAbs≤w.norm.natAbs ∧ z.norm.natAbs.Coprime w.norm.natAbs := by
  have large : 1<2*x^2+1 := by
    have h : 0<x^2 := pow_pos xp _
    omega
  obtain ⟨m,n,mp,bound,cop,fact⟩ := small_block large mixed
  have norm : (⟨1,(x:ℤ)⟩:R).norm=(m:ℤ)*n := by
    change 1*1-(-2)*(x:ℤ)*x=_
    have h : (m:ℤ)*n=2*(x:ℤ)^2+1 := by exact_mod_cast fact
    nlinarith only [h]
  obtain ⟨z,w,eq,l,h⟩ := lift_norm_split norm cop
  exact ⟨z,w,eq,l ▸ mp,by rwa [l,h],by rwa [l,h]⟩

end A227864.MinusTwo

namespace A227864.HalfNormClassification

open HalfPowerPell

theorem classify : OMA.R_oeis_a227864_R1_H2_R1.H1 := by
  intro x large root composite
  by_cases power : IsPrimePow (2*x^2+1)
  · obtain ⟨q,prime,eq⟩ :=
      (MinusTwo.alternatives_of_prime_power (by omega) power).resolve_left composite
    obtain ⟨j,hq,hx⟩ := prime_square_index prime eq
    have two : 2≤j := by
      by_contra! low
      interval_cases j
      · have h : (pellUnit^(2^0)).y=2 := by decide
        omega
      · have h : (pellUnit^(2^1)).y=12 := by decide
        omega
    obtain ⟨k,rfl⟩ : ∃ k : ℕ, j=k+2 := ⟨j-2,by omega⟩
    have actual : 2*(pellUnit^(2^(k+2))).y+1=((2*x+1:ℕ):ℤ) := by
      rw [hx]
      push_cast
      rfl
    have mask := prime_root_index root (by omega) k actual
    have four : 4≤k+2 := by omega
    left
    refine ⟨k+2,four,mask,?_,?_⟩
    · change (pellUnit^(2^(k+2))).x.toNat.Prime
      simpa only [hq,Int.toNat_natCast] using prime
    · change (pellUnit^(2^(k+2))).y.toNat=x
      simp only [hx,Int.toNat_natCast]
  · exact Or.inr (MinusTwo.split_nonpower (by omega) power)

end A227864.HalfNormClassification

theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R1.H1 := A227864.HalfNormClassification.classify
