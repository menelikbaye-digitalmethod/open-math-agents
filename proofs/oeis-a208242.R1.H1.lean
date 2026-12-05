import OMAReductions.R_oeis_a208242_R1

/-! Prime exponents and lengths for perfect powers among repunits of length divisible by three. -/

namespace A208242.EisensteinInt

abbrev R := QuadraticAlgebra ℤ (-1) (-1)

theorem trace_norm (z : R) : 4*z.norm=z.trace^2+3*z.im^2 := by
  rw [QuadraticAlgebra.trace_def,QuadraticAlgebra.norm_def]
  ring

theorem norm_nonnegative (z : R) : 0≤z.norm := by
  nlinarith only [trace_norm z,sq_nonneg z.trace,sq_nonneg z.im]

theorem norm_positive {z : R} (nz : z≠0) : 0<z.norm := by
  by_contra! low
  have both := trace_norm z
  have van : z.im=0 := by nlinarith [sq_nonneg z.trace,sq_nonneg z.im]
  have re : z.re=0 := by
    rw [QuadraticAlgebra.trace_def,van] at both
    nlinarith [sq_nonneg z.re]
  exact nz (QuadraticAlgebra.ext re van)

private def quotient (x y : R) : R :=
  if y=0 then 0 else
    let u := x*star y
    let m := y.norm.natAbs
    ⟨u.re.bdiv m,u.im.bdiv m⟩

private theorem small (x : R) {y : R} (nz : y≠0) :
    (x-y*quotient x y).norm.natAbs<y.norm.natAbs := by
  let m:=y.norm.natAbs
  let u:=x*star y
  let r:=x-y*quotient x y
  have yp:=norm_positive nz
  have cast : (m:ℤ)=y.norm := Int.natAbs_of_nonneg yp.le
  have mp : 0 < m := by omega
  have identity : r*star y=u-(y.norm:R)*quotient x y := by
    have eq : (y.norm:R)=y*star y := by
      simpa using QuadraticAlgebra.algebraMap_norm_eq_mul_star y
    dsimp only [u,r]; rw [eq]; ring
  have q : quotient x y=⟨u.re.bdiv m,u.im.bdiv m⟩ := by rw [quotient,if_neg nz]
  have rem : r*star y=⟨u.re.bmod m,u.im.bmod m⟩ := by
    rw [identity,q]
    ext <;> simp <;> rw [←cast]
    · linarith only [Int.bdiv_add_bmod u.re m]
    · linarith only [Int.bdiv_add_bmod u.im m]
  have nr:=congrArg QuadraticAlgebra.norm rem
  rw [map_mul,QuadraticAlgebra.norm_star,QuadraticAlgebra.norm_def] at nr
  let a:=u.re.bmod m
  let b:=u.im.bmod m
  change r.norm*y.norm=a*a+(-1)*a*b-(-1)*b*b at nr
  have bound (v : ℤ) : 4*(v.bmod m)^2≤(m:ℤ)^2 := by
    have lo:=Int.le_bmod (x:=v) mp
    have hi:=Int.bmod_lt (x:=v) mp
    nlinarith only [mul_nonneg (show 0≤(m:ℤ)-2*v.bmod m by omega)
      (show 0≤(m:ℤ)+2*v.bmod m by omega)]
  have ba : 4*a^2≤y.norm^2 := cast ▸ bound u.re
  have bb : 4*b^2≤y.norm^2 := cast ▸ bound u.im
  have less : r.norm<y.norm := by
    by_contra! ge
    nlinarith only [nr,ba,bb,sq_nonneg (a+b),mul_nonneg (sub_nonneg.mpr ge) yp.le,
      mul_pos yp yp]
  have non:=norm_nonnegative r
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
    remainder_lt := fun a _ nz => small a nz
    mul_left_not_lt := fun a b nz => by
      have pos:=norm_positive nz
      change ¬(a*b).norm.natAbs<a.norm.natAbs
      rw [map_mul,Int.natAbs_mul]
      have h : 0<b.norm.natAbs := by omega
      exact not_lt_of_ge (by simpa using Nat.mul_le_mul_left a.norm.natAbs h) }

end A208242.EisensteinInt

namespace A208242.EisensteinInt

open scoped A208242.EisensteinInt
open scoped QuadraticAlgebra

private theorem unit_six {z : R} (hz : IsUnit z) : z^6=1 := by
  have h:=Int.isUnit_iff.mp (hz.map QuadraticAlgebra.norm)
  have nn:=norm_nonnegative z
  obtain ⟨a,b⟩:=z
  have norm : a*a-a*b+b*b=1 := by
    simp only [QuadraticAlgebra.norm_def] at h nn
    rcases h with h|h <;> nlinarith only [h,nn]
  have small_a : -1≤a ∧ a≤1 := by
    constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (2*b-a)]
  have small_b : -1≤b ∧ b≤1 := by
    constructor <;> by_contra! bad <;> nlinarith [sq_nonneg (2*a-b)]
  rcases small_a with ⟨_,_⟩
  rcases small_b with ⟨_,_⟩
  interval_cases a <;> interval_cases b <;> norm_num at norm <;> decide

theorem coprime_power_lift {a b y : R} {e : ℕ} (prime : e.Prime) (large : 3<e)
    (cop : IsCoprime a b) (prod : a*b=y^e) : ∃ z : R, z^e=a := by
  obtain ⟨z,u,hu⟩:=exists_associated_pow_of_mul_eq_pow' cop prod
  have co : e.Coprime 6 := prime.coprime_iff_not_dvd.mpr (by
    intro div
    rcases prime.dvd_mul.mp (show e∣2*3 from div) with d|d
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)) d
    · exact (Nat.not_dvd_of_pos_of_lt (by decide) large) d)
  obtain ⟨m,_,hm⟩:=Nat.exists_mul_mod_eq_one_of_coprime co (by decide)
  have same : ((u:R)^m)^e=(u:R) := by
    rw [←pow_mul,Nat.mul_comm]
    exact (pow_eq_pow_of_modEq (show e*m≡1 [MOD 6] from hm) (unit_six u.isUnit)).trans (pow_one _)
  exact ⟨z*(u:R)^m,by rw [mul_pow,same]; exact hu⟩

theorem offset_lift {k y e : ℕ} (km : 3∣k*(k+1)) (prime : e.Prime) (large : 3<e)
    (pow : k^2+k+1=y^e) : ∃ z : R, z^e=⟨k+1,1⟩ := by
  let a : R := ⟨k+1,1⟩
  have norm : a.norm=(y:ℤ)^e := by
    have eq : (k:ℤ)^2+k+1=(y:ℤ)^e := by exact_mod_cast pow
    simp only [a,QuadraticAlgebra.norm_def]
    nlinarith only [eq]
  have prod : a*star a=(y:R)^e := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,norm]
    simp
  have cop : IsCoprime a (star a) := by
    obtain ⟨v,hv⟩:=km
    have eq : (k:ℤ)*((k:ℤ)+1)=3*(v:ℤ) := by exact_mod_cast hv
    refine ⟨star a+(v:R)*(a-star a),-(v:R)*(a-star a),?_⟩
    ext <;> simp [a] <;> nlinarith only [eq]
  exact coprime_power_lift prime large cop prod

theorem im_dvd (z : R) (e : ℕ) : z.im∣(z^e).im := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,QuadraticAlgebra.im_mul]
    exact dvd_add (dvd_add (dvd_mul_left ..) (dvd_mul_of_dvd_left ih _)) (dvd_mul_left ..)

theorem trace_dvd (z : R) {e : ℕ} (odd : Odd e) : z.trace∣(z^e).trace := by
  have h:=odd.add_dvd_pow_add_pow z (star z)
  rw [←star_pow,←QuadraticAlgebra.algebraMap_trace_eq_add_star,
    ←QuadraticAlgebra.algebraMap_trace_eq_add_star] at h
  obtain ⟨v,eq⟩:=h
  exact ⟨v.re,by simpa using congrArg QuadraticAlgebra.re eq⟩

end A208242.EisensteinInt

namespace A208242.EisensteinBinomial

variable {R : Type*} [CommRing R]

private theorem double_power (d w : R) (j : ℕ) :
    ∃ v : R, (1+2*d*w)^(2^j*2)=
      1+2^j*2*(2*d)*w+2^j*(2*d)^2*(w^2+2*v) := by
  induction j with
  | zero => exact ⟨0,by simp only [pow_zero,one_mul]; ring⟩
  | succ j ih =>
    obtain ⟨v,h⟩:=ih
    refine ⟨v+2^j*(w+d*(w^2+2*v))^2,?_⟩
    rw [show 2^(j+1)*2=(2^j*2)*2 by rw [pow_succ],pow_mul,h,pow_succ (2:R) j]
    ring

private theorem multiple (S N d w v : R)
    (initial : S=1+2*N*(2*d)*w+N*(2*d)^2*(w^2+2*v)) (u : ℕ) :
    ∃ v' : R, S^u=1+2*N*u*(2*d)*w+N*(2*d)^2*(u*w^2+2*v') := by
  induction u with
  | zero => exact ⟨0,by simp⟩
  | succ u ih =>
    obtain ⟨z,eq⟩:=ih
    refine ⟨z+v+2*N*(u*w+d*(u*w^2+2*z))*(w+d*(w^2+2*v)),?_⟩
    rw [pow_succ,eq,initial,Nat.cast_succ]
    ring

theorem odd_expansion (d w : R) (j u : ℕ) :
    ∃ v : R, (1+2*d*w)^((2^j*2)*u+1)=
      1+(2^j*2*u+1)*(2*d)*w+2^j*(2*d)^2*(u*w^2+2*v) := by
  obtain ⟨v,h⟩:=double_power d w j
  obtain ⟨z,p⟩:=multiple _ (2^j) d w v (by simpa only [mul_comm (2:R) (2^j)] using h) u
  refine ⟨z+u*w^2+d*w*(u*w^2+2*z),?_⟩
  rw [pow_succ,pow_mul,p]
  ring

end A208242.EisensteinBinomial

namespace A208242.EisensteinInt

open scoped QuadraticAlgebra

private def zeta : R := ⟨0,1⟩
private def node (a : ℤ) : R := ⟨a,1⟩

private theorem six (e n d u : ℤ) (v : R) :
    (zeta*(1+(e:R)*(2*d)*zeta^2+(n:R)*(2*d)^2*((u:R)*(zeta^2)^2+2*v))).im =
      1+n*(2*d)^2*(-u+2*(v.re-v.im)) := by simp [zeta,pow_two]; ring

private theorem five (e n d u : ℤ) (v : R) :
    (zeta^2*(1+(e:R)*(2*d)*zeta^2+(n:R)*(2*d)^2*((u:R)*(zeta^2)^2+2*v))).im =
      -1+(2*d)*(e-4*n*d*v.re) := by simp [zeta,pow_two]; ring

private theorem at_one {e : ℕ} (odd : Odd e) (pow : zeta^e=zeta^2) (a : ℤ) :
    a-1∣((node a)^e).im+1 := by
  have base : node 1= -zeta^2 := by decide
  have known : (node 1)^e= -zeta := by
    rw [base,odd.neg_pow,←pow_mul,mul_comm 2 e,pow_mul,pow]
    rfl
  have h:=sub_dvd_pow_sub_pow (node a) (node 1) e
  obtain ⟨v,hv⟩:=h
  refine ⟨v.im,?_⟩
  have coords:=congrArg QuadraticAlgebra.im hv
  rw [known] at coords
  simpa [node,zeta] using coords

private theorem even_node {e : ℕ} (pe : e.Prime) (ge : 3<e) (d : ℤ)
    (small : ((node (2*d))^e).im=1 ∨ ((node (2*d))^e).im= -1) :
    d=0 ∨ d=1 := by
  by_cases zero : d=0
  · exact Or.inl zero
  right
  have odd:=pe.odd_iff.mpr (by omega)
  have en : e%3≠0 := by
    intro h
    have eq:=(Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pe).mp
      (Nat.dvd_of_mod_eq_zero h)
    omega
  obtain ⟨s,u,uo,form⟩:=Nat.exists_eq_two_pow_mul_odd (show e-1≠0 by omega)
  cases s with
  | zero =>
    simp only [pow_zero,one_mul] at form
    obtain ⟨v,hv⟩:=uo
    obtain ⟨w,hw⟩:=odd
    omega
  | succ j =>
    have ef : e=(2^j*2)*u+1 := by rw [pow_succ] at form; omega
    obtain ⟨v,exp⟩:=EisensteinBinomial.odd_expansion (d:R) (zeta^2) j u
    rw [←ef] at exp
    let n : ℤ := (2:ℤ)^j
    have scale : (n:R)=(2:R)^j := by simp [n]
    have ep : ((e:ℤ):R)=(2:R)^j*2*u+1 := by rw [ef]; push_cast; ring
    have fac : node (2*d)=zeta*(1+2*(d:R)*zeta^2) := by ext <;> simp [node,zeta,pow_two]
    have actual : (node (2*d))^e=zeta^e*(1+((e:ℤ):R)*(2*d)*zeta^2+
        (n:R)*(2*d)^2*(((u:ℤ):R)*(zeta^2)^2+2*v)) := by
      rw [fac,mul_pow,exp,scale,ep]; push_cast; rfl
    have cub : zeta^3=1 := by decide
    have ul : Odd (u:ℤ) := by exact_mod_cast uo
    have el : Odd (e:ℤ) := by exact_mod_cast odd
    by_cases mod : e%3=1
    · have root : zeta^e=zeta := (pow_eq_pow_of_modEq
        (show e≡1 [MOD 3] from mod) cub).trans (pow_one _)
      rw [actual,root,six] at small
      have np : n≠0 := by dsimp [n]; positivity
      obtain ⟨w,hw⟩:=ul
      rcases small with pos|neg
      · have prod : (n*(2*d)^2)*(-(u:ℤ)+2*(v.re-v.im))=0 := by linarith only [pos]
        rcases mul_eq_zero.mp prod with nd | h
        · exact (mul_ne_zero np (pow_ne_zero 2 (mul_ne_zero (by decide) zero)) nd).elim
        · omega
      · have eq : 4*(n*d^2*(-(u:ℤ)+2*(v.re-v.im))) = -2 := by nlinarith only [neg]
        omega
    · have root : zeta^e=zeta^2 := pow_eq_pow_of_modEq
        (show e≡2 [MOD 3] from (by change e%3=2; omega)) cub
      have cong:=at_one odd root (2*d)
      rw [actual,root,five] at small cong
      obtain ⟨w,hw⟩:=el
      rcases small with pos|neg
      · have eq : d*((e:ℤ)-4*n*d*v.re)=1 := by nlinarith only [pos]
        rcases Int.eq_one_or_neg_one_of_mul_eq_one eq with yes|no
        · exact yes
        · rw [pos,no] at cong
          norm_num at cong
      · have prod : (2*d)*((e:ℤ)-4*n*d*v.re)=0 := by linarith only [neg]
        have bad:=(mul_eq_zero.mp prod).resolve_left (mul_ne_zero (by decide) zero)
        have h : (e:ℤ)=4*(n*d*v.re) := by nlinarith only [bad]
        omega

theorem coefficient_one {e : ℕ} (pe : e.Prime) (ge : 3<e) (z : R) (im : (z^e).im=1) :
    z.norm=1 ∨ z.norm=3 := by
  have odd:=pe.odd_iff.mpr (by omega)
  have d:=im_dvd z e
  rw [im] at d
  have aux (a : ℤ) (h : ((node a)^e).im=1 ∨ ((node a)^e).im= -1) :
      (node a).norm=1 ∨ (node a).norm=3 := by
    have evenCase {b : ℤ} (par : Even b)
        (low : ((node b)^e).im=1 ∨ ((node b)^e).im= -1) :
        (node b).norm=1 ∨ (node b).norm=3 := by
      obtain ⟨t,ht⟩:=par
      have bval : b=2*t := by omega
      rw [bval] at low ⊢
      rcases even_node pe ge t low with rfl|rfl <;> decide
    rcases Int.even_or_odd a with ea|oa
    · exact evenCase ea h
    · have reflectNode : node (1-a)= -star (node a) := by ext <;> simp [node]; ring
      have ev : Even (1-a) := by obtain ⟨t,ht⟩:=oa; exact ⟨-t,by omega⟩
      have same : ((node (1-a))^e).im=((node a)^e).im := by
        rw [reflectNode,odd.neg_pow,←star_pow]
        simp only [QuadraticAlgebra.im_neg,QuadraticAlgebra.im_star,neg_neg]
      have norm : (node (1-a)).norm=(node a).norm := by rw [reflectNode]; simp
      rw [←norm]
      exact evenCase ev (same ▸ h)
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one d) with hi|hi
  · have eq : z=node z.re := QuadraticAlgebra.ext rfl hi
    rw [eq] at im ⊢
    exact aux _ (Or.inl im)
  · have eq : -z=node (-z.re) := QuadraticAlgebra.ext rfl (by change -z.im=1; omega)
    have ni : ((-z)^e).im= -1 := by rw [odd.neg_pow]; simp [im]
    rw [eq] at ni
    have res:=aux _ (Or.inr ni)
    simpa only [←eq,QuadraticAlgebra.norm_neg] using res

end A208242.EisensteinInt

namespace A208242.NagellQuadratic

def phi (k : ℕ) := k^2+k+1

private theorem nine {k : ℕ} : ¬9∣phi k := by
  intro d
  have h := (ZMod.natCast_eq_zero_iff (phi k) 9).mpr d
  have test : ∀ v : ZMod 9, v^2+v+1≠0 := by decide
  exact test k (by simpa [phi] using h)

theorem no_large_prime {k y e : ℕ} (pos : 0<k) (pe : e.Prime) (ge : 3<e) :
    phi k≠y^e := by
  intro eq
  have noThree : ¬3∣phi k := by
    intro d
    rw [eq] at d
    have dy:=(by decide : Nat.Prime 3).dvd_of_dvd_pow d
    have m : 9∣y^2 := by simpa using pow_dvd_pow_of_dvd dy 2
    exact nine (eq ▸ dvd_trans m (pow_dvd_pow y (by omega : 2≤e)))
  have mult : 3∣k*(k+1) := by
    have nz := (ZMod.natCast_eq_zero_iff (phi k) 3).not.mpr noThree
    have h : (k:ZMod 3)^2+k+1≠0 := by simpa [phi] using nz
    have test : ∀ v : ZMod 3, v^2+v+1≠0 → v*(v+1)=0 := by decide
    apply (ZMod.natCast_eq_zero_iff _ 3).mp
    simpa using test k h
  obtain ⟨z,hz⟩:=EisensteinInt.offset_lift mult pe ge eq
  have im : (z^e).im=1 := congrArg QuadraticAlgebra.im hz
  have h:=congrArg QuadraticAlgebra.norm hz
  rw [map_pow] at h
  have norm : z.norm^e=(phi k:ℤ) := by
    rw [h,QuadraticAlgebra.norm_def,phi]; push_cast; ring
  rcases EisensteinInt.coefficient_one pe ge z im with one|three
  · rw [one,one_pow] at norm
    have high : 1<phi k := by unfold phi; omega
    omega
  · rw [three] at norm
    have pn : 3^e=phi k := by exact_mod_cast norm
    exact noThree (pn ▸ dvd_pow_self 3 pe.ne_zero)

end A208242.NagellQuadratic

namespace A208242.EisensteinInt

open scoped QuadraticAlgebra

private theorem trace_next (z : R) (n : ℕ) : (z^(n+2)).trace=
    z.trace*(z^(n+1)).trace-z.norm*(z^n).trace := by
  have tr (m : ℕ) : ((z^m).trace:R)=z^m+(star z)^m := by
    simpa only [star_pow,eq_intCast] using QuadraticAlgebra.algebraMap_trace_eq_add_star (z^m)
  have t : (z.trace:R)=z+star z := by simpa using QuadraticAlgebra.algebraMap_trace_eq_add_star z
  have nz : (z.norm:R)=z*star z := by simpa using QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  have in_ring : ((z^(n+2)).trace:R)=
      ((z.trace*(z^(n+1)).trace-z.norm*(z^n).trace:ℤ):R) := by
    push_cast
    rw [tr,tr,tr,t,nz]
    ring
  simpa using congrArg QuadraticAlgebra.re in_ring

private theorem trace_terms {z : R} (one : z.trace=1) {e : ℕ} (ge : 3≤e) :
    ∃ h : ℤ, 2*(z^e).trace=2-2*e*z.norm+e*((e:ℤ)-3)*z.norm^2+z.norm^3*h := by
  let N:=z.norm
  let T (n : ℕ):=(z^n).trace
  have step (n : ℕ) : T (n+2)=T (n+1)-N*T n := by
    simpa only [T,N,one,one_mul] using trace_next z n
  have zero : T 0=2 := by simp [T,QuadraticAlgebra.trace_one]
  have first : T 1=1 := by simpa [T] using one
  have second : T 2=1-2*N := by
    have h:=step 0; norm_num only [Nat.reduceAdd] at h
    rw [first,zero] at h; linarith
  have third : T 3=1-3*N := by
    have h:=step 1; norm_num only [Nat.reduceAdd] at h
    rw [first,second] at h; linarith
  have fourth : T 4=1-4*N+2*N^2 := by
    have h:=step 2; norm_num only [Nat.reduceAdd] at h
    rw [second,third] at h; linear_combination h
  let good (k : ℕ) := ∃ h : ℤ, 2*T k=2-2*k*N+k*((k:ℤ)-3)*N^2+N^3*h
  have pair (k : ℕ) : good (k+3) ∧ good (k+4) := by
    induction k with
    | zero =>
      constructor
      · exact ⟨0,by norm_num [third]; ring⟩
      · exact ⟨0,by norm_num [fourth]; ring⟩
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      obtain ⟨a,ha⟩:=ih.1
      obtain ⟨b,hb⟩:=ih.2
      refine ⟨b-N*a-((k:ℤ)+3)*k,?_⟩
      have r:=step (k+3)
      change T (k+5)=T (k+4)-N*T (k+3) at r
      change 2*T (k+5)=_
      push_cast at ha hb ⊢
      linear_combination 2*r+hb-N*ha
  obtain ⟨j,hj⟩ : ∃ j, e=j+3 := ⟨e-3,by omega⟩
  exact hj ▸ (pair j).1

theorem trace_one_power {z : R} {e : ℕ} (one : z.trace=1) (pe : e.Prime) (ge : 3<e)
    (output : (z^e).trace=1 ∨ (z^e).trace= -1) : z.norm=1 := by
  have norm:=trace_norm z
  rw [one,one_pow] at norm
  have pos : 0<z.norm := by nlinarith only [norm,sq_nonneg z.im]
  by_contra ne
  have big : 4<z.norm := by
    by_contra! short
    have lo : -2≤z.im := by by_contra! h; nlinarith
    have hi : z.im≤2 := by by_contra! h; nlinarith
    interval_cases z.im <;> norm_num at norm <;> omega
  obtain ⟨h,eq⟩:=trace_terms one (by omega : 3≤e)
  rcases output with yes|neg
  · rw [yes] at eq
    have pro : z.norm*(-2*(e:ℤ)+e*((e:ℤ)-3)*z.norm+z.norm^2*h)=0 := by
      linear_combination -eq
    have zero:=(mul_eq_zero.mp pro).resolve_left pos.ne'
    let s:=(e:ℤ)*((e:ℤ)-3)+z.norm*h
    have ds : z.norm*s=2*e := by dsimp [s]; linear_combination zero
    have epi : Prime (e:ℤ) := Nat.prime_iff_prime_int.mp pe
    have ep : (e:ℤ)≠0 := by exact_mod_cast pe.ne_zero
    rcases epi.dvd_mul.mp (ds ▸ dvd_mul_left (e:ℤ) 2 : (e:ℤ)∣z.norm*s) with en|es
    · obtain ⟨a,ea⟩:=en
      have d2 : (e:ℤ)∣2 := by
        refine ⟨((e:ℤ)-3)*a+a^2*h,?_⟩
        apply mul_left_cancel₀ ep
        rw [ea] at zero
        linear_combination -zero
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) d2
      omega
    · obtain ⟨a,ea⟩:=es
      have d2 : z.norm∣2 := by
        refine ⟨a,?_⟩
        apply mul_left_cancel₀ ep
        rw [ea] at ds
        linear_combination -ds
      have := Int.le_of_dvd (by decide : (0:ℤ)<2) d2
      omega
  · rw [neg] at eq
    have dvd : z.norm∣4 := by
      refine ⟨2*e-e*((e:ℤ)-3)*z.norm-z.norm^2*h,?_⟩
      linear_combination -eq
    exact big.not_ge (Int.le_of_dvd (by decide : (0:ℤ)<4) dvd)

end A208242.EisensteinInt

namespace A208242.ConsecutiveCubes

def gap (s : ℕ) := 3*s^2+3*s+1

theorem no_cube {s y : ℕ} (pos : 0<s) : gap s≠y^3 := by
  intro eq
  have yp : y≠0 := by rintro rfl; unfold gap at eq; norm_num at eq
  apply fermatLastTheoremThree s y (s+1) pos.ne' yp (by omega)
  rw [←eq]
  unfold gap; ring

theorem no_large_prime {s y e : ℕ} (pos : 0<s) (pe : e.Prime) (big : 3<e) :
    gap s≠y^e := by
  intro eq
  let a : EisensteinInt.R := ⟨(s:ℤ)+1,2*s+1⟩
  have tr : a.trace=1 := by simp [a,QuadraticAlgebra.trace_def]; ring
  have norm : a.norm=(gap s:ℤ) := by simp [a,QuadraticAlgebra.norm_def,gap]; ring
  have add : a+star a=1 := by rw [←QuadraticAlgebra.algebraMap_trace_eq_add_star,tr,map_one]
  have cop : IsCoprime a (star a) := ⟨1,1,by simpa using add⟩
  have prod : a*star a=(y:EisensteinInt.R)^e := by
    rw [←QuadraticAlgebra.algebraMap_norm_eq_mul_star,norm,eq]
    simp
  obtain ⟨z,hz⟩:=EisensteinInt.coprime_power_lift pe big cop prod
  have odd:=pe.odd_iff.mpr (by omega)
  have trace : (z^e).trace=1 := hz ▸ tr
  have divides:=EisensteinInt.trace_dvd z odd
  rw [trace] at divides
  have zn : z.norm=1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one divides) with h|h
    · exact EisensteinInt.trace_one_power h pe big (Or.inl trace)
    · have trNeg : (-z).trace=1 := by simp [h]
      have im : ((-z)^e).trace= -1 := by rw [odd.neg_pow]; simp [trace]
      simpa only [QuadraticAlgebra.norm_neg] using
        EisensteinInt.trace_one_power trNeg pe big (Or.inr im)
  have same:=congrArg QuadraticAlgebra.norm hz
  rw [map_pow,zn,one_pow,norm] at same
  have high : 1<gap s := by unfold gap; omega
  omega

end A208242.ConsecutiveCubes

namespace A208242

open OMA.S_oeis_a208242 A208242.NagellQuadratic A208242.ConsecutiveCubes

def OnlyThree (a b : ℕ) : Prop := ∀ q : ℕ, q.Prime → q∣a → q∣b → q=3

private theorem append (b m n : ℕ) :
    repunit b (m+n)=repunit b m+b^m*repunit b n := by
  simp [repunit,Finset.sum_range_add,pow_add,Finset.mul_sum]

theorem triple (b m : ℕ) : repunit b (3*m)=phi (b^m)*repunit b m := by
  rw [show 3*m=m+(m+m) by omega,append b m (m+m),append b m m]
  unfold phi; ring

theorem isolate {b : ℕ} (big : 1<b) (m : ℕ) :
    OnlyThree (phi (b^m)) (repunit b m) := by
  intro q prime dq df
  have id : repunit b m*(b-1)+1=b^m := by
    simpa only [repunit,show b-1+1=b by omega] using geom_sum_mul_add (b-1) m
  have f:=(ZMod.natCast_eq_zero_iff _ q).mpr df
  have one:=(congrArg (fun n : ℕ => (n:ZMod q)) id).symm
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,f,zero_mul,zero_add] at one
  have zero:=(ZMod.natCast_eq_zero_iff _ q).mpr dq
  simp only [phi,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at zero
  have v : (b:ZMod q)^m=1 := by exact_mod_cast one
  rw [v] at zero
  have d : q∣3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by norm_num at zero ⊢; exact zero)
  exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp d

theorem unscaled {a b y e : ℕ} (iso : OnlyThree a b) (free : ¬3∣a)
    (eq : a*b=y^e) : ∃ z : ℕ, a=z^e := by
  have cop : a.Coprime b := by
    by_contra h
    obtain ⟨q,prime,da,db⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
    exact free (iso q prime da db ▸ da)
  apply exists_eq_pow_of_mul_eq_pow _ eq
  change IsUnit (a.gcd b)
  rw [show a.gcd b=1 from cop]
  exact isUnit_one

theorem scaled {t b y e : ℕ} (iso : OnlyThree (phi t) b) (ram : 3∣phi t)
    (eq : phi t*b=y^e) : ∃ u z : ℕ, t=3*u+1 ∧ gap u=z^e := by
  have zero:=(ZMod.natCast_eq_zero_iff _ 3).mpr ram
  have one : (t:ZMod 3)=1 := (by decide : ∀ v : ZMod 3, v^2+v+1=0 → v=1)
    _ (by simpa [phi] using zero)
  have rem : t%3=1 := (ZMod.natCast_eq_natCast_iff t 1 3).mp one
  obtain ⟨u,rfl⟩ : ∃ u, t=3*u+1 := ⟨t/3,by omega⟩
  have split : phi (3*u+1)=3*gap u := by unfold phi gap; ring
  have other : OnlyThree (gap u) (3*b) := by
    intro q prime dg db
    rcases prime.dvd_mul.mp db with h|h
    · exact (Nat.prime_dvd_prime_iff_eq prime (by decide)).mp h
    · exact iso q prime (split.symm ▸ dvd_mul_of_dvd_right dg 3) h
  have free : ¬3∣gap u := by rintro ⟨k,h⟩; unfold gap at h; omega
  have prod : gap u*(3*b)=y^e := by rw [split] at eq; convert eq using 1; ring
  obtain ⟨z,zpow⟩:=unscaled other free prod
  exact ⟨u,z,rfl,zpow⟩

theorem no_large_exponent {b m y e : ℕ} (base : 1 < b) (len : 0 < m)
    (pe : e.Prime) (big : 3<e) : repunit b (3*m)≠y^e := by
  rw [triple]
  intro eq
  have t : 1<b^m := Nat.one_lt_pow len.ne' base
  by_cases ram : 3∣phi (b^m)
  · obtain ⟨u,z,form,power⟩:=scaled (isolate base m) ram eq
    exact A208242.ConsecutiveCubes.no_large_prime (by omega) pe big power
  · obtain ⟨z,power⟩:=unscaled (isolate base m) ram eq
    exact A208242.NagellQuadratic.no_large_prime (by omega) pe big power

end A208242

namespace A208242

open OMA.S_oeis_a208242 A208242.NagellQuadratic A208242.ConsecutiveCubes

private theorem neighbors (u : ℕ) : (phi (u+1)).Coprime (phi u) := by
  by_contra h
  obtain ⟨q,prime,dp,dm⟩:=Nat.Prime.not_coprime_iff_dvd.mp h
  have atTwo : ∀ v : ZMod 2, v^2+v+1≠0 := by decide
  let _ : Fact q.Prime := ⟨prime⟩
  have pos:=(ZMod.natCast_eq_zero_iff _ q).mpr dp
  have neg:=(ZMod.natCast_eq_zero_iff _ q).mpr dm
  simp only [phi,Nat.cast_add,Nat.cast_pow,Nat.cast_one] at pos neg
  have prod : 2*((u:ZMod q)+1)=0 := by linear_combination pos-neg
  rcases mul_eq_zero.mp prod with two|one
  · have dv : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)
    obtain rfl:=(Nat.prime_dvd_prime_iff_eq prime (by decide)).mp dv
    exact atTwo u neg
  · rw [one] at pos
    simp at pos

private theorem split_isolate {a b c : ℕ} (cop : a.Coprime b) (iso : OnlyThree (a*b) c) :
    OnlyThree a (b*c) := by
  intro q prime da dm
  rcases prime.dvd_mul.mp dm with db|dc
  · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,prime,da,db⟩ cop).elim
  · exact iso q prime (dvd_mul_of_dvd_left da _) dc

private theorem nonsquare {u z : ℕ} (pos : 0<u) : phi u≠z^2 := by
  unfold phi
  rcases le_or_gt z u with h|h
  · have := Nat.pow_le_pow_left h 2; omega
  · have := Nat.pow_le_pow_left (show u+1≤z by omega) 2
    nlinarith

private theorem two_cubes {u z w : ℕ} (pos : 0<u) (first : phi u=z^3) :
    phi (u+1)≠w^3 := by
  intro second
  unfold phi at first second
  have zw : z<w := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    nlinarith
  have zp : 0<z := by by_contra! h; interval_cases z; simp at first
  have order : z^3≤z^4 := Nat.pow_le_pow_right zp (by decide)
  have size : u+1≤z^2 := by
    by_contra! h
    have := Nat.pow_le_pow_left (show z^2≤u by omega) 2
    nlinarith
  have := Nat.pow_le_pow_left (show z+1≤w by omega) 3
  nlinarith

private theorem six_prime {b m y e : ℕ} (base : 1<b) (len : 0 < m) (prime : e.Prime) :
    repunit b (6*m)≠y^e := by
  have form : 6*m=3*(2*m) := by omega
  rw [form]
  by_cases large : 3<e
  · exact no_large_exponent base (by omega) prime large
  intro eq
  have t : 1<b^m := Nat.one_lt_pow len.ne' base
  obtain ⟨u,hu⟩ : ∃ u, b^m=u+1 := ⟨b^m-1,by omega⟩
  have pos : 0<u := by omega
  have fac : phi (b^(2*m))=phi (u+1)*phi u := by
    rw [mul_comm 2 m,pow_mul,hu]
    unfold phi; ring
  let F:=repunit b (2*m)
  have iso:=isolate base (2*m)
  rw [fac] at iso
  have left : OnlyThree (phi (u+1)) (phi u*F) := split_isolate (neighbors u) iso
  have right : OnlyThree (phi u) (phi (u+1)*F) :=
    split_isolate (neighbors u).symm (by simpa only [Nat.mul_comm (phi u) (phi (u+1))] using iso)
  rw [triple,fac] at eq
  have leq : phi (u+1)*(phi u*F)=y^e := by rw [←mul_assoc]; exact eq
  have req : phi u*(phi (u+1)*F)=y^e := by simpa only [mul_left_comm (phi u)] using leq
  by_cases small : e=2
  · subst e
    by_cases ram : 3∣phi u
    · have free : ¬3∣phi (u+1) := fun h =>
        Nat.Prime.not_coprime_iff_dvd.mpr ⟨3,by decide,h,ram⟩ (neighbors u)
      obtain ⟨z,pow⟩:=unscaled left free leq
      exact nonsquare (by omega) pow
    · obtain ⟨z,pow⟩:=unscaled right ram req
      exact nonsquare pos pow
  have three : e=3 := by have := prime.two_le; omega
  subst e
  by_cases ram : 3∣phi (u+1)
  · obtain ⟨v,z,form,pow⟩:=scaled left ram leq
    exact no_cube (by omega) pow
  obtain ⟨w,wp⟩:=unscaled left ram leq
  by_cases div : 3∣phi u
  · obtain ⟨v,z,form,pow⟩:=scaled right div req
    by_cases zero : v=0
    · subst v
      have one : u=1 := by omega
      rw [one] at wp
      change 7=w^3 at wp
      by_cases h : w≤1
      · have := Nat.pow_le_pow_left h 3; omega
      · have := Nat.pow_le_pow_left (show 2≤w by omega) 3; omega
    · exact no_cube (by omega) pow
  obtain ⟨z,zp⟩:=unscaled right div req
  exact two_cubes pos zp wp

theorem sixfold {b m y q : ℕ} (base : 1<b) (len : 0 < m) (exponent : 1<q) :
    repunit b (6*m)≠y^q := by
  obtain ⟨e,prime,j,hj⟩:=Nat.exists_prime_and_dvd (by omega : q≠1)
  rw [hj,mul_comm e j,pow_mul]
  exact six_prime base len prime

end A208242

theorem OMA.solution : OMA.R_oeis_a208242_R1.H1 := by
  intro b m y e base len prime eq
  have odd : Odd m := by
    rcases Nat.even_or_odd m with ⟨j,hj⟩|odd
    · have row : 3*m=6*j := by omega
      exact (A208242.sixfold base (by omega : 0 < j) prime.one_lt (row ▸ eq)).elim
    · exact odd
  refine ⟨odd,?_⟩
  by_contra! h
  exact A208242.no_large_exponent base len prime (by have := prime.two_le; omega) eq
