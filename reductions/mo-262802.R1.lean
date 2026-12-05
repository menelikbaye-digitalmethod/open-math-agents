import OMAStatements.S_mo_262802
import Mathlib

/-!
# Exponential Diophantine system with additive bases and exponents

For positive x,z,b,c write the equation as x^(b+c)+(x+z)^b=z^c.
For b=1 the only primitive solution is x=1,z=2,c=2. Under x dividing z
the two solutions are x=1,3 with z=2x and c=2. For b=2 an even c is
impossible, and the primitive case c=3 has the unique solution x=3,z=7.
The general primitive and nonprimitive cases below remain open.

The modular argument starts from the divisibility observations previously
recorded in desk note #467044 by @bepolabs. The square-gap bound, primitive
exponent classifications and common-prime valuation equalities are developed here.
Source: https://mathoverflow.net/questions/262802
-/
-- Credit: @masmt555
-- uses note #467044

namespace OMA.R_mo_262802_R1

theorem ordering {x z b c : ℕ} (hx : 0<x) (hz : 0<z) (hb : 0<b)
    (h : x^(b+c)+(x+z)^b=z^c) : b<c ∧ x<z := by
  constructor
  · by_contra! hle
    have h' := (Nat.pow_le_pow_left (by omega : z≤x+z) c).trans
      (Nat.pow_le_pow_right (by omega : 0<x+z) hle)
    have pos := Nat.pow_pos hx (n:=b+c)
    omega
  · by_contra! hle
    have h' := (Nat.pow_le_pow_left hle c).trans
      (Nat.pow_le_pow_right hx (by omega : c≤b+c))
    have pos := Nat.pow_pos (by omega : 0<x+z) (n:=b)
    omega

theorem proportional_b_one {x z c : ℕ} (hx : 0<x) (hz : 0<z) (hxz : x∣z)
    (h : x^(1+c)+(x+z)=z^c) :
    c=2 ∧ ((x=1 ∧ z=2) ∨ (x=3 ∧ z=6)) := by
  have ⟨hc,hsmall⟩ := ordering (c:=c) hx hz (by decide : 0<1) (by simpa using h)
  obtain ⟨k,rfl⟩ := hxz
  have hk : 1<k := by
    by_contra! hh
    interval_cases k <;> simp_all
  let u := x^(c-1)
  have u0 : 0<u := Nat.pow_pos hx
  have power : x*u=x^c := by
    change x*x^(c-1)=x^c
    conv_rhs => rw [show c=(c-1)+1 by omega, pow_succ]
    ring
  have eqn : u*k^c=u*x+(k+1) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [mul_pow,pow_add,pow_one] at h
    calc
      x*(u*k^c) = x^c*k^c := by rw [← power]; ring
      _ = x*x^c+(x+x*k) := h.symm
      _ = x*(u*x+(k+1)) := by rw [← power]; ring
  have larger : x<k^c := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left u hh
    omega
  let q := k^c-x
  have hq : 0<q := Nat.sub_pos_of_lt larger
  have decomp : k^c=x+q := by dsimp [q]; omega
  have prod : k+1=u*q := by rw [decomp] at eqn; nlinarith only [eqn]
  have uBound : u≤k+1 := Nat.le_of_dvd (by omega) ⟨q,prod⟩
  have qBound : q≤k+1 := Nat.le_of_dvd (by omega) ⟨u,by simpa [mul_comm] using prod⟩
  have xU : x≤u := by
    simpa only [pow_one] using (Nat.pow_le_pow_right hx (by omega : 1≤c-1))
  have powBound : k^c≤2*(k+1) := by omega
  have kBound : k≤2 := by
    by_contra! h3
    have hs := Nat.pow_le_pow_right (by omega : 0<k) (by omega : 2≤c)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (by omega : 3≤k)
    rw [hj] at powBound hs
    nlinarith only [powBound,hs]
  obtain rfl : k=2 := by omega
  have c2 : c=2 := by
    by_contra hne
    have hi := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤c)
    omega
  subst c
  have xb : x≤3 := by omega
  interval_cases x <;> norm_num at *

theorem primitive_b_one {x z c : ℕ} (hx : 0<x) (hz : 0<z) (hcop : x.Coprime z)
    (h : x^(1+c)+(x+z)=z^c) : x=1 ∧ z=2 ∧ c=2 := by
  have ⟨hc,hxz⟩ := ordering (c:=c) hx hz (by decide : 0<1) (by simpa using h)
  let m := x+z
  let : NeZero m := ⟨by dsimp [m]; omega⟩
  have hm : (x:ZMod m)+(z:ZMod m)=0 := by
    change (x:ZMod (x+z))+(z:ZMod (x+z))=0
    rw [←Nat.cast_add, ZMod.natCast_eq_zero_iff]
  have hco : IsUnit (x:ZMod m) := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.coprime_self_add_right.mpr hcop)
  have hf : (x:ZMod m)^(1+c)+((x:ZMod m)+z)=(z:ZMod m)^c := by exact_mod_cast congrArg (fun v : ℕ => (v:ZMod m)) h
  have hneg : (z:ZMod m)= -(x:ZMod m) := by linear_combination hm
  rw [hm,add_zero,hneg,pow_add,pow_one,mul_comm] at hf
  have xone : x=1 := by
    rcases Nat.even_or_odd c with ev|od
    · rw [ev.neg_pow] at hf
      have eq : (x:ZMod m) = 1 := (hco.pow c).mul_left_cancel (by simpa using hf)
      have eq' : (x:ZMod m)=((1:ℕ):ZMod m) := by simpa using eq
      have modEq := (ZMod.natCast_eq_natCast_iff x 1 m).mp eq'
      exact modEq.eq_of_lt_of_lt (by dsimp [m]; omega) (by dsimp [m]; omega)
    · rw [od.neg_pow] at hf
      have eq : (x:ZMod m) = -1 := (hco.pow c).mul_left_cancel (by simpa using hf)
      have zero : ((x+1:ℕ):ZMod m)=0 := by push_cast; rw [eq]; ring
      have dvd := (ZMod.natCast_eq_zero_iff (x+1) m).mp zero
      exact False.elim ((Nat.not_dvd_of_pos_of_lt (by omega : 0<x+1) (by dsimp [m]; omega : x+1 < m)) dvd)
  subst x
  obtain ⟨h2,hh⟩ := proportional_b_one (by decide : 0<1) hz (one_dvd _) h
  rcases hh with ⟨_,rfl⟩ | ⟨hn,_⟩ <;> omega

theorem nat_add_val {p x y : ℕ} [Fact p.Prime] (hx : 0<x) (hy : 0<y)
    (h : padicValNat p x < padicValNat p y) : padicValNat p (x+y)=padicValNat p x := by
  have q := padicValRat.add_eq_of_lt (p:=p) (q:=(x:ℚ)) (r:=(y:ℚ))
    (by positivity) (by positivity) (by positivity) (by simpa using h)
  rw [←Nat.cast_add, padicValRat.of_nat (n:=x+y), padicValRat.of_nat (n:=x)] at q
  exact_mod_cast q

theorem nat_val_forced {p x y z : ℕ} [Fact p.Prime] (hx : 0<x) (hy : 0<y)
    (hz : 0<z) (hs : x+y=z) (hl : padicValNat p z < padicValNat p x) :
    padicValNat p y = padicValNat p z := by
  have eq : (z:ℚ)+(-(x:ℚ))=(y:ℚ) := by exact_mod_cast (show (z:ℤ)+ -(x:ℤ)=y by omega)
  have q := padicValRat.add_eq_of_lt (p:=p) (q:=(z:ℚ)) (r:=-(x:ℚ))
    (by rw [eq]; positivity) (by positivity) (by simp [hx.ne']) (by simpa using hl)
  rw [eq] at q
  simpa using q

theorem common_valuation {p x z b c : ℕ} [Fact p.Prime] (hx : 0<x) (hz : 0<z)
    (hb : 0<b) (hbc : b<c) (hp : p∣x) (hq : p∣z) (h : x^(b+c)+(x+z)^b=z^c) :
    padicValNat p x = padicValNat p z ∧ b*padicValNat p (x+z) = c*padicValNat p x := by
  let V := padicValNat p
  have vx : 0<V x := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero hx.ne').mp hp)
  have vz : 0<V z := Nat.pos_of_ne_zero ((dvd_iff_padicValNat_ne_zero hz.ne').mp hq)
  have high : 0<x^(b+c) := by positivity
  have mid : 0<(x+z)^b := by positivity
  have last : 0<z^c := by positivity
  have rule : ∀ t, V (x+z)=t → t≤V x → t≤V z → 0<t → False := by
    intro t he htx htz t0
    have A : b*t < (b+c)*V x := by nlinarith only [Nat.mul_le_mul_left b htx,Nat.mul_pos (by omega : 0<c) vx]
    have B : b*t < c*V z := by
      exact (Nat.mul_lt_mul_of_pos_right hbc t0).trans_le (Nat.mul_le_mul_left c htz)
    have hsm : V ((x+z)^b) < V (x^(b+c)) := by simpa [V,padicValNat.pow,he] using A
    have hh := nat_add_val mid high hsm
    rw [Nat.add_comm, h, padicValNat.pow,padicValNat.pow] at hh
    change c*V z=b*V (x+z) at hh
    rw [he] at hh
    omega
  have eq : V x=V z := by
    rcases lt_trichotomy (V x) (V z) with e|e|e
    · exact False.elim (rule _ (nat_add_val hx hz e) le_rfl e.le vx)
    · exact e
    · have sy : V (x+z)=V z := by simpa [Nat.add_comm] using nat_add_val hz hx e
      exact False.elim (rule _ sy e.le le_rfl vz)
  refine ⟨eq,?_⟩
  have smaller : V (z^c) < V (x^(b+c)) := by
    change padicValNat p (z^c)<padicValNat p (x^(b+c))
    rw [padicValNat.pow,padicValNat.pow]
    change c*V z < (b+c)*V x
    rw [←eq]
    nlinarith only [Nat.mul_pos hb vx]
  have hh := nat_val_forced high mid last h smaller
  simp only [padicValNat.pow] at hh
  change b*V (x+z)=c*V z at hh
  simpa [←eq] using hh

theorem fermat_obstruction {x z b c : ℕ} (hx : 0<x) (hz : 0<z)
    (h : x^(b+c)+(x+z)^b=z^c) (d : ℕ) (hd : FermatLastTheoremFor d) :
    ¬d∣Nat.gcd b c := by
  intro hdiv
  obtain ⟨u,hu⟩ := (Nat.dvd_gcd_iff.mp hdiv).1
  obtain ⟨v,hv⟩ := (Nat.dvd_gcd_iff.mp hdiv).2
  apply hd (x^(u+v)) ((x+z)^u) (z^v) (by positivity) (by positivity) (by positivity)
  rw [←pow_mul,←pow_mul,←pow_mul]
  simpa only [hu,hv,add_mul,Nat.mul_comm d] using h

theorem primitive_two_three {x z : ℕ} (hx : 0<x) (hz : 0<z) (cop : x.Coprime z)
    (h : x^5+(x+z)^2=z^3) : x=3 ∧ z=7 := by
  have H : (x:ZMod x)^5+((x:ZMod x)+z)^2=(z:ZMod x)^3 := by
    exact_mod_cast congrArg (fun t : ℕ => (t:ZMod x)) h
  have xzero : (x:ZMod x)=0 := (ZMod.natCast_eq_zero_iff x x).mpr (dvd_refl _)
  rw [xzero] at H
  have zu := ((ZMod.isUnit_iff_coprime z x).mpr cop.symm).pow 2
  have z1 : (z:ZMod x)=1 := zu.mul_left_cancel (by linear_combination -H)
  have xd : x∣z-1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub (by omega : 1≤z),z1]; simp)
  obtain ⟨k,hk⟩ := xd
  have zf : z=1+k*x := by rw [Nat.mul_comm] at hk; omega
  let m := x+z
  have my : (x:ZMod m)+(z:ZMod m)=0 := by
    rw [←Nat.cast_add,ZMod.natCast_eq_zero_iff]
  have zu' : (z:ZMod m) = -(x:ZMod m) := by linear_combination my
  have H' : (x:ZMod m)^5+((x:ZMod m)+z)^2=(z:ZMod m)^3 := by
    exact_mod_cast congrArg (fun t : ℕ => (t:ZMod m)) h
  rw [my,zu'] at H'
  have xu := ((ZMod.isUnit_iff_coprime x m).mpr (Nat.coprime_self_add_right.mpr cop)).pow 3
  have qzero : (x:ZMod m)^2+1=0 := xu.mul_left_cancel (by linear_combination H')
  have yd : m∣x^2+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by exact_mod_cast qzero)
  have yl : x+z≤x^2+1 := Nat.le_of_dvd (by positivity) yd
  have kb : k < x := by
    have e : x*(k+1)≤x*x := by nlinarith only [yl,zf]
    have := Nat.le_of_mul_le_mul_left e hx
    omega
  have eqn : k+x*(3*k^2+k^3*x)=2+x*(x^3+(k+1)^2) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    rw [zf] at h
    nlinarith only [h]
  have ke : k%x=2%x := by simpa [Nat.add_mod] using congrArg (fun t : ℕ => t%x) eqn
  by_cases low : x≤2
  · have kl : k≤1 := by omega
    interval_cases x <;> interval_cases k <;> subst z <;> norm_num at *
  · rw [Nat.mod_eq_of_lt kb,Nat.mod_eq_of_lt (by omega : 2<x)] at ke
    subst k
    have xx : x^3=8*x+3 := by
      have v : x*(x^3)=x*(8*x+3) := by nlinarith only [eqn]
      exact Nat.eq_of_mul_eq_mul_left hx v
    have x3 : x=3 := by
      have zz : (x:ℤ)^3=8*x+3 := by exact_mod_cast xx
      have ff : ((x:ℤ)-3)*(x^2+3*x+1)=0 := by linear_combination zz
      have z3 := (mul_eq_zero.mp ff).resolve_right (by positivity)
      omega
    omega

theorem even_b_two {x z k : ℕ} (hx : 0<x) (hk : 2≤k) (hxz : x<z)
    (h : x^(2+(k+k))+(x+z)^2=z^(k+k)) : False := by
  let U := x^(k+1)
  let V := z^k
  have hs : U^2+(x+z)^2=V^2 := by
    dsimp [U,V]
    rwa [←pow_mul,←pow_mul,show (k+1)*2=2+(k+k) by omega,show k*2=k+k by omega]
  have uv : U<V := by
    by_contra! hu
    have he := Nat.pow_le_pow_left hu 2
    have hp := Nat.pow_pos (by omega : 0<x+z) (n:=2)
    omega
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt uv)
  have fact : (d+1)*(V+U)=(x+z)^2 := by nlinarith only [hs,hd]
  have gap : V+U≤(x+z)^2 := by
    rw [←fact]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have small : (x+z)^2 < 4*z^2 := by
    have e := Nat.pow_lt_pow_left (by omega : x+z<2*z) (by decide : 2≠0)
    nlinarith only [e]
  by_cases h2 : k=2
  · subst k
    change z^2+x^3 ≤ (x+z)^2 at gap
    change z^2 = x^3+1+d at hd
    change (d+1)*(z^2+x^3)=(x+z)^2 at fact
    have d3 : d+1<4 := by
      by_contra! h4
      have he : 4*z^2 ≤ (d+1)*(z^2+x^3) := Nat.mul_le_mul h4 (by omega)
      omega
    have zsq : z^2≤x^3+3 := by omega
    have xsmall : x≤16 := by
      by_contra! hb
      have x2 : x^2≤x+2*z := by
        apply Nat.le_of_mul_le_mul_left (c:=x) _ hx
        nlinarith only [gap]
      have xs : x^2 ≤ 4*z := by omega
      have pow := Nat.pow_le_pow_left xs 2
      have high := Nat.mul_le_mul_right (x^3) (show 17≤x by omega)
      have x3high := Nat.pow_le_pow_left (show 17≤x by omega) 3
      nlinarith only [pow,zsq,high,x3high]
    have zsmall : z≤64 := by
      by_contra! high
      have a1 := Nat.pow_le_pow_left high 2
      have a2 := Nat.pow_le_pow_left xsmall 3
      norm_num at a1 a2
      omega
    have table : ∀ i : Fin 17, ∀ j : Fin 65, 0 < i.val → i.val < j.val →
        (i.val^3)^2+(i.val+j.val)^2≠(j.val^2)^2 := by decide +kernel
    exact table ⟨x,by omega⟩ ⟨z,by omega⟩ hx hxz hs
  · have z0 : 0<z := by omega
    have vc : z^3≤V := Nat.pow_le_pow_right z0 (by omega)
    have z3 : z≤3 := by
      by_contra! h4
      have ge := Nat.mul_le_mul_right (z^2) h4
      nlinarith only [ge,vc,gap,small,Nat.zero_le U]
    have x2 : x≤2 := by omega
    have sumS := Nat.pow_le_pow_left (by omega : x+z≤5) 2
    have k4 : k≤4 := by
      by_contra! h5
      have p1 := Nat.pow_le_pow_right (by decide : 0<2) h5
      have p2 := Nat.pow_le_pow_left (by omega : 2≤z) k
      change z^k+U≤(x+z)^2 at gap
      omega
    interval_cases x <;> interval_cases z <;> interval_cases k <;> norm_num at *

theorem primitive_local {x z b c : ℕ} (_hx : 0<x) (hz : 0<z) (hb : 0<b) (hbc : b<c)
    (cop : x.Coprime z) (h : x^(b+c)+(x+z)^b=z^c) :
    z∣x^c+1 ∧ x∣z^(c-b)-1 ∧ (x:ZMod (x+z))^b=(-1:ZMod (x+z))^c := by
  have base (m : ℕ) : (x:ZMod m)^(b+c)+((x:ZMod m)+z)^b=(z:ZMod m)^c := by
    exact_mod_cast congrArg (fun t : ℕ => (t:ZMod m)) h
  have zero (n : ℕ) : (n:ZMod n)=0 := (ZMod.natCast_eq_zero_iff n n).mpr (dvd_refl _)
  have yu : IsUnit (x:ZMod (x+z)) := (ZMod.isUnit_iff_coprime ..).mpr (Nat.coprime_self_add_right.mpr cop)
  constructor
  · have H := base z
    rw [zero z,add_zero,zero_pow (by omega : c≠0),pow_add] at H
    have equ : (x:ZMod z)^c+1=0 := ((ZMod.isUnit_iff_coprime _ _).mpr cop).pow b |>.mul_left_cancel
      (by linear_combination H)
    exact (ZMod.natCast_eq_zero_iff ..).mp (by exact_mod_cast equ)
  constructor
  · have H := base x
    rw [zero x,zero_pow (by omega : b+c≠0),zero_add,zero_add] at H
    have decomp : (z:ZMod x)^c = (z:ZMod x)^b * (z:ZMod x)^(c-b) := by rw [←pow_add,show b+(c-b)=c by omega]
    rw [decomp] at H
    have equ : (z:ZMod x)^(c-b)=1 := ((ZMod.isUnit_iff_coprime _ _).mpr cop.symm).pow b |>.mul_left_cancel
      (by simpa using H.symm)
    apply (ZMod.natCast_eq_zero_iff ..).mp
    rw [Nat.cast_sub (show 1≤z^(c-b) from Nat.pow_pos hz),Nat.cast_one,Nat.cast_pow,equ,sub_self]
  · have H := base (x+z)
    have sum0 : (x:ZMod (x+z))+z=0 := by simpa only [Nat.cast_add] using zero (x+z)
    have neg : (z:ZMod (x+z))=(-1)*(x:ZMod (x+z)) := by linear_combination sum0
    rw [sum0,zero_pow (by omega : b≠0),add_zero,neg,mul_pow,pow_add] at H
    exact (yu.pow c).mul_left_cancel (by linear_combination H)

theorem linear_binomial (k x b : ℕ) : ∃ s : ℕ, (1+k*x)^b=1+(b*k)*x+s*x^2 := by
  induction b with
  | zero => exact ⟨0,by simp⟩
  | succ b ih =>
    obtain ⟨s,hs⟩ := ih
    refine ⟨b*k^2+s*(1+k*x),?_⟩
    rw [pow_succ,hs]; ring

theorem consecutive_lift {x z b : ℕ} (hx : 0<x) (hz : 0<z) (hb : 0<b)
    (local_dvd : x∣z-1) (h : x^(b+(b+1))+(x+z)^b=z^(b+1)) :
    ∃ k : ℕ, z=1+k*x ∧ k≡b [MOD x] := by
  obtain ⟨k,hk⟩ := local_dvd
  have zf : z=1+k*x := by rw [Nat.mul_comm] at hk; omega
  obtain ⟨s,hs⟩ := linear_binomial k x (b+1)
  obtain ⟨r,hr⟩ := linear_binomial (k+1) x b
  have factor : x^(b+(b+1))=x^2*x^(b+(b+1)-2) := by rw [←pow_add,show 2+(b+(b+1)-2)=b+(b+1) by omega]
  rw [zf,show x+(1+k*x)=1+(k+1)*x by ring,hr,hs,factor] at h
  have eqn : k+x*s = b+x*(r+x^(b+(b+1)-2)) := by
    apply Nat.eq_of_mul_eq_mul_left hx
    nlinarith only [h]
  refine ⟨k,zf,?_⟩
  change k%x=b%x
  simpa [Nat.add_mod] using congrArg (fun v : ℕ => v%x) eqn

/-- The remaining primitive cases, after reducing modulo each of the three bases. -/
def H1 : Prop := ∀ x z b c : ℕ, 0<x → x<z → 2≤b → b<c → x.Coprime z →
    ¬3∣Nat.gcd b c → ¬4∣Nat.gcd b c → (b=2 → 5≤c ∧ Odd c) →
    z∣x^c+1 → x∣z^(c-b)-1 → (x:ZMod (x+z))^b=(-1:ZMod (x+z))^c →
    (c=b+1 → ∃ k : ℕ, z=1+k*x ∧ k≡b [MOD x]) →
    x^(b+c)+(x+z)^b≠z^c

/-- The remaining nonprimitive cases, with the exact valuations at every common prime. -/
def H2 : Prop := ∀ x z b c : ℕ, 0<x → x<z → 0<b → b<c → ¬x.Coprime z →
    ¬3∣Nat.gcd b c → ¬4∣Nat.gcd b c → (b=1 → ¬x∣z) → (b=2 → Odd c) →
    (∀ p : ℕ, p.Prime → p∣x → p∣z →
      padicValNat p x=padicValNat p z ∧ b*padicValNat p (x+z)=c*padicValNat p x) →
    x^(b+c)+(x+z)^b≠z^c

theorem main : H1 → H2 → type_of% @OMA.S_mo_262802.main := by
  intro prim nonprim
  ext ⟨x,y,z,a,b,c⟩
  change (0<x ∧ 0<y ∧ 0<z ∧ 0<a ∧ 0<b ∧ 0<c ∧ x^a+y^b=z^c ∧ x+z=y ∧ b+c=a) ↔ _
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx,_,hz,_,hb,_,h,rfl,rfl⟩
    obtain ⟨bc,xz⟩ := ordering hx hz hb h
    have f3 := fermat_obstruction hx hz h 3 fermatLastTheoremThree
    have f4 := fermat_obstruction hx hz h 4 fermatLastTheoremFour
    have odd2 (he : b=2) : Odd c := by
      subst b
      rcases Nat.even_or_odd c with ⟨k,rfl⟩|ho
      · exact False.elim (even_b_two hx (by omega) xz h)
      · exact ho
    by_cases cp : x.Coprime z
    · by_cases be : b=1
      · subst b
        obtain ⟨rfl,rfl,rfl⟩ := primitive_b_one hx hz cp (by simpa using h)
        norm_num
      by_cases both : b=2 ∧ c=3
      · obtain ⟨rfl,rfl⟩ := both
        obtain ⟨rfl,rfl⟩ := primitive_two_three hx hz cp (by simpa using h)
        norm_num
      obtain ⟨zD,xD,xyD⟩ := primitive_local hx hz hb bc cp h
      have lift (e : c=b+1) : ∃ k : ℕ, z=1+k*x ∧ k≡b [MOD x] := by
        subst c
        exact consecutive_lift hx hz hb (by simpa using xD) h
      have other (he : b=2) : 5≤c ∧ Odd c := by
        have ho := odd2 he
        obtain ⟨k,hk⟩ := ho
        exact ⟨by omega,⟨k,hk⟩⟩
      exact False.elim (prim x z b c hx xz (Nat.succ_le_of_lt (lt_of_le_of_ne hb (fun e => be (Eq.symm e)))) bc cp f3 f4 other zD xD xyD lift h)
    · by_cases special : b=1 ∧ x∣z
      · obtain ⟨rfl,d⟩ := special
        obtain ⟨rfl,pairs⟩ := proportional_b_one hx hz d (by simpa using h)
        rcases pairs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num
      apply False.elim
      apply nonprim x z b c hx xz hb bc cp f3 f4 (fun he hd => special ⟨he,hd⟩) odd2 _ h
      intro p hp hl hr
      let : Fact p.Prime := ⟨hp⟩
      exact common_valuation hx hz hb bc hl hr h
  · rintro (e|e|e) <;> cases e <;> norm_num

end OMA.R_mo_262802_R1
