import FormalConjectures.Arxiv.«2501.03234».ArithmeticSumS

/-!
Independently authored proof of the eventual theta growth conjecture4.4.

Original problem: Berndt, Bhat, Meyer, Xie, Zaharescu, An Arithmetic Sum
Associated with the Classical Theta Function, Results in Mathematics81:25
(2026), DOI10.1007/s00025-025-02584-2, REFEREED,
https://link.springer.com/article/10.1007/s00025-025-02584-2 .

Method context: Bourgain and Garaev, Sumsets of reciprocals in prime fields
and multilinear Kloosterman sums, Izvestiya Mathematics78(2014),656--707,
REFEREED, https://arxiv.org/abs/1211.4184 ; N.K.Semenova, New estimates for
short Kloosterman sums with weights, Izvestiya Mathematics86:3(2022),560--585,
REFEREED, DOI10.1070/IM9168. Mathematical sections of Samson Fraser,
An asymptotic formula for the theta-function sum S(p), and a proof of a
conjecture of Berndt, Bhat, Meyer, Xie and Zaharescu,
DOI10.5281/zenodo.23606319, record23935368, UNREFEREED, informed the
cotangent/head-tail method. No source theorem is assumed; all needed
estimates and every new proof body are independently proved below.
No external Lean implementation is copied. Earlier floor-sign site ideas:
@sebastianbachmaier PR5611/PR6138, credited as mathematical context only.
The definition-only research mirror retains the upstream Apache attribution
and is identified with the canonical S by a final definitional equality.
-/

/- Problem-definition mirror attribution: Copyright2025 The Formal
Conjectures Authors, Apache2.0, https://github.com/google-deepmind/formal-conjectures . -/
namespace OMATheta44
namespace Nc6
def S' (h k:ℕ):ℤ:= ∑ j ∈ Finset.Ico 1 k,
  (-1:ℤ) ^ (j + 1 + ⌊(h * j:ℚ) / k⌋₊)
def S (k:ℕ):ℤ:= ∑ h ∈ Finset.Ico 1 k, S' h k
end Nc6

namespace Nc6
namespace N7b
open Finset
def d141 (a b:ℕ):ℤ:=
  ∑ j ∈ Ico 1 b, (-1:ℤ) ^ (a * j / b)
lemma d61 (b h j:ℕ) (hb:0 < b) (hh:h ≤ b)
    (hnd:¬ b ∣ h * j):
    (b - h) * j / b + h * j / b + 1 = j:= by
  have hsum:(b - h) * j + h * j = b * j:= by
    rw [← add_mul, Nat.sub_add_cancel hh]
  have hpos:0 < h * j % b:= Nat.pos_of_ne_zero (fun hz => hnd (Nat.dvd_of_mod_eq_zero hz))
  have hx:= Nat.div_add_mod ((b - h) * j) b
  have hy:= Nat.div_add_mod (h * j) b
  have hq:= Nat.add_div (a:= (b - h) * j) (b:= h * j) hb
  rw [hsum, Nat.mul_div_cancel_left _ hb] at hq
  by_cases hc:b ≤ (b - h) * j % b + h * j % b
  · simpa only [if_pos hc] using hq.symm
  · simp only [if_neg hc, add_zero] at hq
    have hz:(b - h) * j % b + h * j % b = 0:= by
      nlinarith [hsum]
    omega
lemma d281 (p a j:ℕ) (hp:p.Prime)
    (ha:a ∈ Ico 1 p) (hj:j ∈ Ico 1 p):
    (p - a) * j / p + a * j / p + 1 = j:= by
  simp only [mem_Ico] at ha hj
  apply d61 p a j hp.pos ha.2.le
  intro hd
  rcases hp.dvd_mul.mp hd with hd | hd
  · exact (not_le_of_gt ha.2) (Nat.le_of_dvd ha.1 hd)
  · exact (not_le_of_gt hj.2) (Nat.le_of_dvd hj.1 hd)
lemma d149 (a j p:ℕ):⌊(a * j:ℚ) / p⌋₊ = a * j / p:= by
  rw [← Nat.cast_mul, Nat.floor_div_eq_div]
lemma d369 (p:ℕ) (f:ℕ → ℤ):
    (∑ a ∈ Ico 1 p, f (p - a)) = ∑ a ∈ Ico 1 p, f a:= by
  simpa using (Finset.sum_Ico_reflect f 1 (m:= p) (n:= p) (by omega))
lemma d4 (p:ℕ) (hp:p.Prime):
    Nc6.S p = ∑ a ∈ Ico 1 p, d141 a p:= by
  unfold Nc6.S
  rw [← d369 p (fun a => Nc6.S' a p)]
  apply sum_congr rfl
  intro a ha
  unfold Nc6.S' d141
  apply sum_congr rfl
  intro j hj
  rw [d149]
  have hq:= d281 p a j hp ha hj
  have he:j + 1 + (p - a) * j / p = a * j / p + 2 * ((p - a) * j / p + 1):= by omega
  rw [he, pow_add, pow_mul]
  simp
lemma d142 (a p:ℕ) (hp:p.Prime) (ha:a ∈ Ico 1 p) (he:Even a):
    d141 a p = 0:= by
  have hpair:(∑ j ∈ Ico 1 p, (-1:ℤ) ^ (a * (p - j) / p)) =
      - ∑ j ∈ Ico 1 p, (-1:ℤ) ^ (a * j / p):= by
    rw [← Finset.sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    have hq:= d281 p j a hp hj ha
    rw [mul_comm (p - j) a, mul_comm j a] at hq
    have hpar:Even (a * (p - j) / p + a * j / p + 1):= by rw [hq]; exact he
    have hzero:(a * (p - j) / p + a * j / p) % 2 = 1:= by
      rw [Nat.even_iff] at hpar
      omega
    by_cases h0:(a * j / p) % 2 = 0
    · have h1:(a * (p - j) / p) % 2 = 1:= by omega
      simp [neg_one_pow_eq_pow_mod_two, h0, h1]
    · have h1:(a * j / p) % 2 = 1:= by omega
      have hv:(a * (p - j) / p) % 2 = 0:= by omega
      simp [neg_one_pow_eq_pow_mod_two, h1, hv]
  have hs:d141 a p = -d141 a p:= by
    calc
      _ = ∑ j ∈ Ico 1 p, (-1:ℤ) ^ (a * (p - j) / p):=
        (d369 p (fun j => (-1:ℤ) ^ (a * j / p))).symm
      _ = _:= hpair
  omega
lemma d116 (p:ℕ) (hp:Odd p) (f:ℕ → ℤ):
    (∑ j ∈ (Ico 1 p).filter Even, f j) =
      ∑ j ∈ (Ico 1 p).filter Odd, f (p - j):= by
  apply Finset.sum_bij (fun j _ => p - j)
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj ⊢
    have hpmod:= Nat.odd_iff.mp hp
    have hjmod:= Nat.even_iff.mp hj.2
    refine ⟨⟨by omega, by omega⟩, Nat.odd_iff.mpr (by omega)⟩
  · intro j hj k hk he
    simp only [mem_filter, mem_Ico] at hj hk
    omega
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    refine ⟨p - j, ?_, by omega⟩
    simp only [mem_filter, mem_Ico]
    have hpmod:= Nat.odd_iff.mp hp
    have hjmod:= Nat.odd_iff.mp hj.2
    exact ⟨⟨by omega, by omega⟩, Nat.even_iff.mpr (by omega)⟩
  · intro j hj
    simp only [mem_filter, mem_Ico] at hj
    congr 1
    omega
lemma d145 (a p j:ℕ) (hp:p.Prime)
    (ha:a ∈ Ico 1 p) (hj:j ∈ Ico 1 p) (hoa:Odd a):
    (-1:ℤ) ^ (a * (p - j) / p) = (-1:ℤ) ^ (a * j / p):= by
  have hq:= d281 p j a hp hj ha
  rw [mul_comm (p - j) a, mul_comm j a] at hq
  have hm:= Nat.odd_iff.mp hoa
  have he:(a * (p - j) / p) % 2 = (a * j / p) % 2:= by omega
  conv_lhs => rw [neg_one_pow_eq_pow_mod_two]
  conv_rhs => rw [neg_one_pow_eq_pow_mod_two]
  rw [he]
lemma d144 (a p:ℕ) (hp:p.Prime) (hop:Odd p)
    (ha:a ∈ Ico 1 p) (hoa:Odd a):
    d141 a p = 2 * ∑ j ∈ (Ico 1 p).filter Odd, (-1:ℤ) ^ (a * j / p):= by
  have he:(∑ j ∈ (Ico 1 p).filter Even, (-1:ℤ) ^ (a * j / p)) =
      ∑ j ∈ (Ico 1 p).filter Odd, (-1:ℤ) ^ (a * j / p):= by
    rw [d116 p hop]
    apply sum_congr rfl
    intro j hj
    exact d145 a p j hp ha (mem_filter.mp hj).1 hoa
  have hs:= Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd
    (fun j => (-1:ℤ) ^ (a * j / p))
  simp only [Nat.not_odd_iff_even] at hs
  unfold d141
  linarith
lemma d5 (p:ℕ) (hp:p.Prime) (hop:Odd p):
    Nc6.S p =
      2 * ∑ a ∈ (Ico 1 p).filter Odd, ∑ j ∈ (Ico 1 p).filter Odd,
        (-1:ℤ) ^ (a * j / p):= by
  rw [d4 p hp]
  have hf:(∑ a ∈ (Ico 1 p).filter (fun a => ¬ Odd a), d141 a p) = 0:= by
    apply sum_eq_zero
    intro a ha
    exact d142 a p hp (mem_filter.mp ha).1
      (Nat.not_odd_iff_even.mp (mem_filter.mp ha).2)
  have hs:= Finset.sum_filter_add_sum_filter_not (Ico 1 p) Odd (fun a => d141 a p)
  rw [hf, add_zero] at hs
  rw [← hs]
  rw [mul_sum]
  apply sum_congr rfl
  intro a ha
  exact d144 a p hp hop (mem_filter.mp ha).1 (mem_filter.mp ha).2
end N7b
end Nc6

namespace N3f
open Finset
variable {F:Type*} [CommRing F] [Fintype F] [DecidableEq F]
def d151 (ψ:AddChar F ℂ) (f:F→ℂ) (s:F):ℂ:=
  ∑r:F,f r*ψ (-s*r)
theorem d118 (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive)
    (f:F→ℂ) (x:F):
    (∑s:F,d151 ψ f s*ψ (s*x))=(Fintype.card F:ℂ)*f x:=by
  classical
  unfold d151
  simp only [sum_mul]
  calc
    (∑s:F,∑r:F,(f r*ψ (-s*r))*ψ (s*x))=
        ∑r:F,∑s:F,(f r*ψ (-s*r))*ψ (s*x):=sum_comm
    _=∑r:F,f r*(∑s:F,ψ (s*(x-r))):=by
      apply sum_congr rfl
      intro r hr
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      rw [mul_assoc,←AddChar.map_add_eq_mul]
      congr 2
      ring
    _=∑r:F,f r*(if x-r=0 then (Fintype.card F:ℂ) else 0):=by
      simp_rw [AddChar.sum_mulShift _ hψ,Nat.cast_ite,Nat.cast_zero]
    _=(Fintype.card F:ℂ)*f x:=by simp [sub_eq_zero,mul_comm]
theorem d34f (q n:ℕ) [NeZero q]:
    (ZMod.stdAddChar:AddChar (ZMod q) ℂ) (n:ZMod q)=
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(n:ℂ)/(q:ℂ)):=by
  simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N:=q) (n:ℤ))
end N3f

namespace N4c
open Finset N3f
variable {F:Type*} [CommRing F] [Fintype F] [DecidableEq F]
noncomputable def wave (J:Finset F) (x:F):ℂ:=by
  classical
  exact (if x∈J then (1:ℂ) else 0)-(if -x∈J then (1:ℂ) else 0)
theorem d3ae (ψ:AddChar F ℂ) (J:Finset F) (s:F):
    d151 ψ (wave J) s=
      (∑r∈J,ψ (-s*r))-(∑r∈J,ψ (s*r)):=by
  classical
  have hneg:(∑r:F,if -r∈J then ψ (-s*r) else 0)=
      ∑r:F,if r∈J then ψ (s*r) else 0:=by
    simpa only [Equiv.neg_apply,mul_neg,neg_mul] using
      Equiv.sum_comp (Equiv.neg F) (fun r:F=> if r∈J then ψ (s*r) else 0)
  unfold d151 wave
  simp only [sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib]
  rw [hneg]
  simp
def d1a4 (p:ℕ):Finset (ZMod (2*p)):=
  (Ico 1 p).image (fun r:ℕ=>(r:ZMod (2*p)))
theorem d1a5 (p:ℕ) (hp:0< p)
    (ψ:AddChar (ZMod (2*p)) ℂ) (s:ZMod (2*p)):
    (∑r∈d1a4 p,ψ (s*r))=∑r∈Ico 1 p,(ψ s)^r:=by
  classical
  unfold d1a4
  rw [sum_image]
  · apply sum_congr rfl
    intro r hr
    have he:s*(r:ZMod (2*p))=r•s:=by simp [nsmul_eq_mul,mul_comm]
    rw [he,AddChar.map_nsmul_eq_pow]
  · intro r hr t ht he
    have hrp:r<2*p:=by have h:r< p:=(mem_Ico.mp hr).2;omega
    have htp:t<2*p:=by have h:t< p:=(mem_Ico.mp ht).2;omega
    have hv:=congrArg ZMod.val he
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hrp,Nat.mod_eq_of_lt htp] using hv
theorem d286 (p:ℕ) (hp:0< p) (z:ℂ):
    (∑r∈Ico 1 p,z^r)=(∑r∈range p,z^r)-1:=by
  have h:=sum_range_add_sum_Ico (fun r:ℕ=> z^r) (show 1≤ p by omega)
  simp only [sum_range_one,pow_zero] at h
  linear_combination h
theorem d3af (p:ℕ) (hp:0< p) [NeZero (2*p)]
    (ψ:AddChar (ZMod (2*p)) ℂ) (s:ZMod (2*p)):
    d151 ψ (wave (d1a4 p)) s=
      (∑r∈range p,((ψ s)⁻¹)^r)-(∑r∈range p,(ψ s)^r):=by
  rw [d3ae]
  have h1:=d1a5 p hp ψ (-s)
  have h2:=d1a5 p hp ψ s
  rw [h1,h2,AddChar.map_neg_eq_inv,d286 p hp,
    d286 p hp]
  ring
end N4c

namespace Nf3
open Finset N4c
theorem d1e3 (p:ℕ) (hp:0< p) (x:ZMod (2*p)):
    x∈d1a4 p↔1≤ x.val ∧ x.val< p:=by
  letI:NeZero (2*p):=⟨by omega⟩
  constructor
  · intro hx
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hx
    have hrp:r<2*p:=by have h:r< p:=(mem_Ico.mp hr).2;omega
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hrp,mem_Ico] using hr
  · intro hx
    exact mem_image.mpr ⟨x.val,mem_Ico.mpr hx,ZMod.natCast_zmod_val x⟩
theorem d3b3 (p:ℕ) (hp:0< p) (x:ZMod (2*p))
    (hx0:0< x.val) (hxp:x.val< p):wave (d1a4 p) x=1:=by
  letI:NeZero (2*p):=⟨by omega⟩
  have hx:x≠0:=by intro h;rw [h,ZMod.val_zero] at hx0;omega
  letI:NeZero x:=⟨hx⟩
  have hneg:(-x).val=2*p-x.val:=ZMod.val_neg_of_ne_zero x
  have hmem:x∈d1a4 p:=(d1e3 p hp x).mpr ⟨by omega,hxp⟩
  have hnmem:-x∉d1a4 p:=by
    rw [d1e3 p hp (-x),hneg]
    omega
  simp only [wave,if_pos hmem,if_neg hnmem,sub_zero]
theorem d3b2 (p:ℕ) (hp:0< p) (x:ZMod (2*p))
    (hxp:p< x.val):wave (d1a4 p) x= -1:=by
  letI:NeZero (2*p):=⟨by omega⟩
  have hxlt:=ZMod.val_lt x
  have hx:x≠0:=by intro h;rw [h,ZMod.val_zero] at hxp;omega
  letI:NeZero x:=⟨hx⟩
  have hneg:(-x).val=2*p-x.val:=ZMod.val_neg_of_ne_zero x
  have hmem:x∉d1a4 p:=by rw [d1e3 p hp x];omega
  have hnmem:-x∈d1a4 p:=by
    rw [d1e3 p hp (-x),hneg]
    omega
  simp only [wave,if_neg hmem,if_pos hnmem,zero_sub]
theorem d28c (p n:ℕ) (hp:0< p):
    n/p=(n%(2*p))/p+2*(n/(2*p)):=by
  calc
    n/p=(n%(2*p)+p*(2*(n/(2*p))))/p:=by
      congr 1
      calc
        n=n%(2*p)+(2*p)*(n/(2*p)):=(Nat.mod_add_div n (2*p)).symm
        _=_:=by ring
    _=_:=Nat.add_mul_div_left _ _ hp
theorem d3b5 (p n:ℕ) (hp:0< p) (hn:¬p∣n):
    (wave (d1a4 p) (n:ZMod (2*p))).re=(-1:ℝ)^(n/p):=by
  letI:NeZero (2*p):=⟨by omega⟩
  have hrlt:n%(2*p)<2*p:=Nat.mod_lt _ (by omega)
  have hm:(n%(2*p))%p=n%p:=Nat.mod_mod_of_dvd _ (dvd_mul_left p 2)
  have hn0:n%p≠0:=fun h=> hn (Nat.dvd_of_mod_eq_zero h)
  have hr0:0< n%(2*p):=by
    by_contra h
    have hz:n%(2*p)=0:=by omega
    rw [hz,Nat.zero_mod] at hm
    exact hn0 hm.symm
  have hrp:n%(2*p)≠p:=by intro h;rw [h,Nat.mod_self] at hm;exact hn0 hm.symm
  have hsign:(-1:ℝ)^(n/p)=(-1:ℝ)^((n%(2*p))/p):=by
    rw [d28c p n hp,pow_add,pow_mul]
    norm_num
  rw [hsign]
  by_cases hsmall:n%(2*p)< p
  · rw [Nat.div_eq_of_lt hsmall,pow_zero]
    have hw:=d3b3 p hp (n:ZMod (2*p))
      (by simpa only [ZMod.val_natCast] using hr0)
      (by simpa only [ZMod.val_natCast] using hsmall)
    simpa only [Complex.one_re] using congrArg Complex.re hw
  · have hlarge:p< n%(2*p):=by omega
    have hdiv:(n%(2*p))/p=1:=Nat.div_eq_of_lt_le (by omega) (by omega)
    rw [hdiv,pow_one]
    have hw:=d3b2 p hp (n:ZMod (2*p))
      (by simpa only [ZMod.val_natCast] using hlarge)
    simpa only [Complex.neg_re,Complex.one_re] using congrArg Complex.re hw
end Nf3

namespace N1b
open Finset
theorem d169 {R:Type*} [CommRing R] (z:R) (N:ℕ):
    (1-z)*(∑r∈range N,z^r)=1-z^N:=by
  induction N with
  | zero=> simp
  | succ N ih=> rw [sum_range_succ,mul_add,ih,pow_succ];ring
theorem d220 (z:ℂ) (M:ℕ):
    (1-z^2)*(∑s∈range M,z^(2*s+1))=z-z^(2*M+1):=by
  have hs:(∑s∈range M,z^(2*s+1))=z*(∑s∈range M,(z^2)^s):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [pow_add,pow_one,pow_mul]
    ring
  rw [hs,mul_left_comm,d169,pow_add,pow_mul,pow_one]
  ring
theorem d221 (z:ℂ) (M:ℕ) (hz:z^(2*M+1)= -1)
    (hz1:z≠1) (hzm:z≠ -1):
    (∑s∈range M,z^(2*s+1))=1/(1-z):=by
  have hminus:1-z≠0:=sub_ne_zero.mpr (Ne.symm hz1)
  have hplus:1+z≠0:=by intro h;apply hzm;linear_combination h
  have hfactor:1-z^2=(1-z)*(1+z):=by ring
  have h:=d220 z M
  rw [hz,hfactor] at h
  have he:(1-z)*(∑s∈range M,z^(2*s+1))=1:=by
    apply mul_right_cancel₀ hplus
    calc
      ((1-z)*(∑s∈range M,z^(2*s+1)))*(1+z)=
          ((1-z)*(1+z))*(∑s∈range M,z^(2*s+1)):=by ring
      _=z-(-1):=h
      _=1*(1+z):=by ring
  apply (eq_div_iff hminus).mpr
  simpa only [mul_comm] using he
theorem d16d (x:ℝ)
    (hden:1-Complex.exp (2*Complex.I*(x:ℂ))≠0):
    (1/(1-Complex.exp (2*Complex.I*(x:ℂ)))).im=Real.cot x/2:=by
  let z:ℂ:=Complex.exp (2*Complex.I*(x:ℂ))
  have hd:1-z≠0:=hden
  have hc:(Real.cot x:ℂ)=(z+1)/(Complex.I*(1-z)):=by
    simpa only [Complex.ofReal_cot] using Complex.cot_eq_exp_ratio (x:ℂ)
  have hC:(1+z)/(1-z)=Complex.I*(Real.cot x:ℂ):=by
    rw [hc]
    field_simp [hd,Complex.I_ne_zero]
    ring
  have he:1/(1-z)=(1+Complex.I*(Real.cot x:ℂ))/2:=by
    rw [←hC]
    field_simp [hd]
    ring
  have hi:=congrArg Complex.im he
  simpa only [Complex.add_im,Complex.one_im,Complex.mul_im,Complex.I_re,
    Complex.I_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,one_mul,
    zero_add,Complex.div_ofNat_im] using hi
end N1b

namespace N20
open Finset N1b
noncomputable def d16e (M a:ℕ):ℝ:=
  Real.pi*(a:ℝ)/((2*(2*M+1):ℕ):ℝ)
theorem d171 (M a:ℕ):
    ((2*M+1:ℕ):ℂ)*(2*Complex.I*(d16e M a:ℂ))=
      (a:ℂ)*((Real.pi:ℂ)*Complex.I):=by
  have hm:(2*(M:ℂ)+1)≠0:=by exact_mod_cast (show 2*M+1≠0 by omega)
  unfold d16e
  push_cast
  field_simp [hm] <;> ring
theorem d16f (M a:ℕ) (ha:Odd a):
    (Complex.exp (2*Complex.I*(d16e M a:ℂ)))^(2*M+1)= -1:=by
  rw [←Complex.exp_nat_mul,d171,Complex.exp_nat_mul,
    Complex.exp_pi_mul_I,ha.neg_one_pow]
theorem d34b (x:ℝ) (M:ℕ)
    (hroot:(Complex.exp (2*Complex.I*(x:ℂ)))^(2*M+1)= -1):
    (∑s∈range M,(Complex.exp (2*Complex.I*(x:ℂ)))^(2*s+1)).im=Real.cot x/2:=by
  let z:ℂ:=Complex.exp (2*Complex.I*(x:ℂ))
  have hz:z^(2*M+1)= -1:=hroot
  have hz1:z≠1:=by intro h;rw [h,one_pow] at hz;norm_num at hz
  by_cases hzm:z= -1
  · have hc:(Real.cot x:ℂ)=0:=by
      rw [Complex.ofReal_cot,Complex.cot_eq_exp_ratio]
      change (z+1)/(Complex.I*(1-z))=0
      simp only [hzm,neg_add_cancel,zero_div]
    have hcR:Real.cot x=0:=Complex.ofReal_injective hc
    have hs:∀s:ℕ,z^(2*s+1)= -1:=by
      intro s
      rw [hzm,pow_add,pow_mul]
      norm_num
    change (∑s∈range M,z^(2*s+1)).im=Real.cot x/2
    simp only [hs,Complex.im_sum,Complex.neg_im,Complex.one_im,neg_zero,
      sum_const_zero,hcR,zero_div]
  · rw [d221 z M hz hz1 hzm]
    exact d16d x (sub_ne_zero.mpr (Ne.symm hz1))
theorem d103 (x:ℝ) (n:ℕ):
    ((Complex.exp (2*Complex.I*(x:ℂ)))^n).im=Real.sin ((n:ℝ)*(2*x)):=by
  rw [←Complex.exp_nat_mul]
  have he:(n:ℂ)*(2*Complex.I*(x:ℂ))=(((n:ℝ)*(2*x):ℝ):ℂ)*Complex.I:=by
    push_cast
    ring
  rw [he,Complex.exp_ofReal_mul_I_im]
theorem d34c (M a:ℕ) (ha:Odd a):
    (∑s∈range M,Real.sin (Real.pi*(a:ℝ)*((2*s+1:ℕ):ℝ)/((2*M+1:ℕ):ℝ)))=
      Real.cot (d16e M a)/2:=by
  have h:=d34b (d16e M a) M (d16f M a ha)
  rw [Complex.im_sum] at h
  simp_rw [d103] at h
  have he:∀s:ℕ,((2*s+1:ℕ):ℝ)*(2*d16e M a)=
      Real.pi*(a:ℝ)*((2*s+1:ℕ):ℝ)/((2*M+1:ℕ):ℝ):=by
    intro s
    unfold d16e
    push_cast
    field_simp <;> ring
  simpa only [he] using h
end N20

namespace N1f
open Finset N1b N20
theorem d78 (x:ℝ)
    (hd:1-Complex.exp (2*Complex.I*(x:ℂ))≠0):
    (1+Complex.exp (2*Complex.I*(x:ℂ)))/(1-Complex.exp (2*Complex.I*(x:ℂ)))=
      Complex.I*(Real.cot x:ℂ):=by
  have hc:(Real.cot x:ℂ)=
      (Complex.exp (2*Complex.I*(x:ℂ))+1)/
        (Complex.I*(1-Complex.exp (2*Complex.I*(x:ℂ)))):=by
    simpa only [Complex.ofReal_cot] using Complex.cot_eq_exp_ratio (x:ℂ)
  rw [hc]
  field_simp [hd,Complex.I_ne_zero]
  ring
theorem d16a (z:ℂ) (N:ℕ) (hz:z≠1):
    (∑r∈range N,z^r)=(1-z^N)/(1-z):=by
  apply (eq_div_iff (sub_ne_zero.mpr (Ne.symm hz))).mpr
  simpa only [mul_comm] using d169 z N
theorem d22c (z:ℂ) (N:ℕ) (hN:0< N)
    (hz:z^N= -1):
    (∑r∈range N,(z⁻¹)^r)-(∑r∈range N,z^r)= -2*(1+z)/(1-z):=by
  have hz0:z≠0:=by intro h;rw [h,zero_pow (Nat.ne_of_gt hN)] at hz;norm_num at hz
  have hz1:z≠1:=by intro h;rw [h,one_pow] at hz;norm_num at hz
  have hi1:z⁻¹≠1:=by
      intro h
      apply hz1
      have hi:=congrArg (fun w:ℂ=> w⁻¹) h
      simpa only [inv_inv,inv_one] using hi
  have hiN:(z⁻¹)^N= -1:=by rw [inv_pow,hz];norm_num
  rw [d16a z⁻¹ N hi1,d16a z N hz1,hiN,hz]
  have hd:1-z≠0:=sub_ne_zero.mpr (Ne.symm hz1)
  have hdi:1-z⁻¹≠0:=sub_ne_zero.mpr (Ne.symm hi1)
  field_simp [hd,hdi,hz0]
  ring
theorem dcd (z:ℂ) (N:ℕ) (hz:z^N=1):
    (∑r∈range N,(z⁻¹)^r)-(∑r∈range N,z^r)=0:=by
  by_cases hz1:z=1
  · simp only [hz1,inv_one,one_pow,sub_self]
  · have hi1:z⁻¹≠1:=by
      intro h
      apply hz1
      have hi:=congrArg (fun w:ℂ=> w⁻¹) h
      simpa only [inv_inv,inv_one] using hi
    have hiN:(z⁻¹)^N=1:=by rw [inv_pow,hz,inv_one]
    rw [d16a z⁻¹ N hi1,d16a z N hz1,hiN,hz]
    simp only [sub_self,zero_div]
theorem d170 (M a:ℕ):
    (Complex.exp (2*Complex.I*(d16e M a:ℂ)))^(2*M+1)=(-1:ℂ)^a:=by
  rw [←Complex.exp_nat_mul,d171,Complex.exp_nat_mul,Complex.exp_pi_mul_I]
theorem d17b (M a:ℕ):
    let z:=Complex.exp (2*Complex.I*(d16e M a:ℂ))
    (∑r∈range (2*M+1),(z⁻¹)^r)-(∑r∈range (2*M+1),z^r)=
      if Odd a then -2*Complex.I*(Real.cot (d16e M a):ℂ) else 0:=by
  dsimp only
  classical
  by_cases ha:Odd a
  · rw [if_pos ha,d22c _ _ (by omega) (d16f M a ha)]
    have hz1:Complex.exp (2*Complex.I*(d16e M a:ℂ))≠1:=by
      intro h
      have hr:=d16f M a ha
      rw [h,one_pow] at hr
      norm_num at hr
    have hc:=d78 (d16e M a) (sub_ne_zero.mpr (Ne.symm hz1))
    calc
      _= -2*((1+Complex.exp (2*Complex.I*(d16e M a:ℂ)))/
          (1-Complex.exp (2*Complex.I*(d16e M a:ℂ)))):=by ring
      _=_:=by rw [hc];ring
  · rw [if_neg ha]
    have he:Even a:=Nat.not_odd_iff_even.mp ha
    apply dcd
    rw [d170,he.neg_one_pow]
end N1f

namespace Ne1
open Finset N3f N4c
open N1f N20
theorem sum_zmod_range {E:Type*} [AddCommMonoid E]
    (q:ℕ) [NeZero q] (f:ZMod q→E):
    (∑s:ZMod q,f s)=∑j∈range q,f (j:ZMod q):=by
  classical
  symm
  refine sum_bij (fun j _=>(j:ZMod q)) ?_ ?_ ?_ ?_
  · intro j hj;exact mem_univ _
  · intro i hi j hj he
    have hv:=congrArg ZMod.val he
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hv
  · intro s hs
    exact ⟨s.val,mem_range.mpr (ZMod.val_lt s),ZMod.natCast_zmod_val s⟩
  · intro j hj;rfl
theorem d34e (M a:ℕ):
    (ZMod.stdAddChar:AddChar (ZMod (2*(2*M+1))) ℂ) (a:ZMod (2*(2*M+1)))=
      Complex.exp (2*Complex.I*(d16e M a:ℂ)):=by
  letI:NeZero (2*(2*M+1)):=⟨by omega⟩
  rw [d34f]
  congr 1
  unfold d16e
  push_cast
  ring
theorem d3b0 (M a:ℕ):
    d151 ZMod.stdAddChar (wave (d1a4 (2*M+1)))
        (a:ZMod (2*(2*M+1)))=
      if Odd a then -2*Complex.I*(Real.cot (d16e M a):ℂ) else 0:=by
  rw [d3af _ (by omega),d34e]
  exact d17b M a
theorem d287 (c θ:ℝ):
    (-2*Complex.I*(c:ℂ)*Complex.exp ((θ:ℂ)*Complex.I)).re=2*c*Real.sin θ:=by
  rw [Complex.exp_ofReal_mul_I]
  simp only [Complex.mul_re,Complex.add_re,Complex.mul_im,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    Complex.neg_re,Complex.neg_im]
  norm_num <;> ring
theorem d357 (q a r:ℕ) [NeZero q]:
    (ZMod.stdAddChar:AddChar (ZMod q) ℂ) ((a:ZMod q)*(r:ZMod q))=
      Complex.exp (((2*Real.pi*(a:ℝ)*(r:ℝ)/(q:ℝ):ℝ):ℂ)*Complex.I):=by
  rw [←Nat.cast_mul,d34f]
  congr 1
  push_cast
  ring
theorem d348 (M r:ℕ):
    ((2*(2*M+1):ℕ):ℝ)*(wave (d1a4 (2*M+1)) (r:ZMod (2*(2*M+1)))).re=
      ∑a∈range (2*(2*M+1)),if Odd a then
        2*Real.cot (d16e M a)*
          Real.sin (2*Real.pi*(a:ℝ)*(r:ℝ)/((2*(2*M+1):ℕ):ℝ)) else 0:=by
  classical
  letI:NeZero (2*(2*M+1)):=⟨by omega⟩
  have hi:=d118 ZMod.stdAddChar
    (ZMod.isPrimitive_stdAddChar (2*(2*M+1)))
    (wave (d1a4 (2*M+1))) (r:ZMod (2*(2*M+1)))
  rw [sum_zmod_range] at hi
  have hterm:∀a:ℕ,
      (d151 ZMod.stdAddChar (wave (d1a4 (2*M+1)))
        (a:ZMod (2*(2*M+1)))*
        ZMod.stdAddChar ((a:ZMod (2*(2*M+1)))*(r:ZMod (2*(2*M+1))))).re=
      if Odd a then 2*Real.cot (d16e M a)*
        Real.sin (2*Real.pi*(a:ℝ)*(r:ℝ)/((2*(2*M+1):ℕ):ℝ)) else 0:=by
    intro a
    rw [d3b0]
    split_ifs with ha
    · rw [d357,d287]
    · simp only [zero_mul,Complex.zero_re]
  have hR:=congrArg Complex.re hi
  rw [Complex.re_sum] at hR
  simp only [hterm,ZMod.card,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at hR
  exact hR.symm
end Ne1

namespace Nf2
open Finset Ne1 N4c N20
theorem d3b1 (M a:ℕ) (ha:Odd a):
    ((2*(2*M+1):ℕ):ℝ)*
      (∑s∈range M,(wave (d1a4 (2*M+1))
        ((a*(2*s+1):ℕ):ZMod (2*(2*M+1)))).re)=
      ∑v∈range (2*(2*M+1)),if Odd v then
        Real.cot (d16e M v)*Real.cot (d16e M (a*v)) else 0:=by
  classical
  calc
    _=∑s∈range M,((2*(2*M+1):ℕ):ℝ)*
        (wave (d1a4 (2*M+1)) ((a*(2*s+1):ℕ):ZMod (2*(2*M+1)))).re:=by
      rw [mul_sum]
    _=∑s∈range M,∑v∈range (2*(2*M+1)),if Odd v then
        2*Real.cot (d16e M v)*Real.sin
          (2*Real.pi*(v:ℝ)*((a*(2*s+1):ℕ):ℝ)/((2*(2*M+1):ℕ):ℝ)) else 0:=by
      apply sum_congr rfl
      intro s hs
      exact d348 M (a*(2*s+1))
    _=∑v∈range (2*(2*M+1)),∑s∈range M,if Odd v then
        2*Real.cot (d16e M v)*Real.sin
          (2*Real.pi*(v:ℝ)*((a*(2*s+1):ℕ):ℝ)/((2*(2*M+1):ℕ):ℝ)) else 0:=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro v hv
      by_cases ho:Odd v
      · simp only [if_pos ho]
        rw [←mul_sum]
        have he:∀s:ℕ,2*Real.pi*(v:ℝ)*((a*(2*s+1):ℕ):ℝ)/((2*(2*M+1):ℕ):ℝ)=
            Real.pi*((a*v:ℕ):ℝ)*((2*s+1:ℕ):ℝ)/((2*M+1:ℕ):ℝ):=by
          intro s
          push_cast
          have hm:2*(M:ℝ)+1≠0:=by positivity
          field_simp [hm] <;> ring
        simp_rw [he]
        rw [d34c M (a*v) (ha.mul ho)]
        ring
      · simp only [if_neg ho,sum_const_zero]
end Nf2

namespace N93
open Finset
theorem d366 {G:Type*} [AddCommMonoid G]
    (M:ℕ) (f:ℕ→G):
    (∑a∈(Ico 1 (2*M+1)).filter Odd,f a)=∑s∈range M,f (2*s+1):=by
  classical
  symm
  refine sum_bij (fun s _=>2*s+1) ?_ ?_ ?_ ?_
  · intro s hs
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by have h:=mem_range.mp hs;omega⟩,?_⟩
    exact ⟨s,by omega⟩
  · intro s hs t ht he
    omega
  · intro a ha
    obtain ⟨haI,haO⟩:=mem_filter.mp ha
    have hpar:=Nat.odd_iff.mp haO
    have hdiv:=Nat.mod_add_div a 2
    refine ⟨a/2,mem_range.mpr (by simp only [mem_Ico] at haI;omega),by omega⟩
  · intro s hs;rfl
end N93

namespace Na
open Finset Nf3 Nf2 N4c
open N20 N93
theorem d7 (p:ℕ) (hp:p.Prime) (ho:Odd p):
    (Nc6.S p:ℝ)=2*
      ∑a∈(Ico 1 p).filter Odd,∑b∈(Ico 1 p).filter Odd,
        (wave (d1a4 p) ((a*b:ℕ):ZMod (2*p))).re:=by
  have h:=Nc6.N7b.d5 p hp ho
  have hR:=congrArg (fun z:ℤ=>(z:ℝ)) h
  push_cast at hR
  rw [hR]
  congr 1
  apply sum_congr rfl
  intro a ha
  apply sum_congr rfl
  intro b hb
  have hnd:¬p∣a*b:=by
    intro hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact (not_le_of_gt (mem_Ico.mp (mem_filter.mp ha).1).2)
        (Nat.le_of_dvd (mem_Ico.mp (mem_filter.mp ha).1).1 h)
    · exact (not_le_of_gt (mem_Ico.mp (mem_filter.mp hb).1).2)
        (Nat.le_of_dvd (mem_Ico.mp (mem_filter.mp hb).1).1 h)
  exact (d3b5 p (a*b) hp.pos hnd).symm
theorem d6 (M:ℕ) (hp:(2*M+1).Prime):
    (Nc6.S (2*M+1):ℝ)=2*
      ∑s∈range M,∑t∈range M,
        (wave (d1a4 (2*M+1)) (((2*s+1)*(2*t+1):ℕ):ZMod (2*(2*M+1)))).re:=by
  rw [d7 _ hp (show Odd (2*M+1) from ⟨M,by omega⟩)]
  rw [d366]
  congr 1
  apply sum_congr rfl
  intro s hs
  exact d366 M _
theorem d9 (M:ℕ) (hp:(2*M+1).Prime):
    ((2*M+1:ℕ):ℝ)*(Nc6.S (2*M+1):ℝ)=
      ∑v∈range (2*(2*M+1)),if Odd v then Real.cot (d16e M v)*
        (∑s∈range M,Real.cot (d16e M ((2*s+1)*v))) else 0:=by
  classical
  rw [d6 M hp]
  calc
    _=∑s∈range M,((2*(2*M+1):ℕ):ℝ)*
        (∑t∈range M,(wave (d1a4 (2*M+1))
          (((2*s+1)*(2*t+1):ℕ):ZMod (2*(2*M+1)))).re):=by
      rw [←mul_sum]
      push_cast
      ring
    _=∑s∈range M,∑v∈range (2*(2*M+1)),if Odd v then
        Real.cot (d16e M v)*Real.cot (d16e M ((2*s+1)*v)) else 0:=by
      apply sum_congr rfl
      intro s hs
      exact d3b1 M (2*s+1) ⟨s,by omega⟩
    _=∑v∈range (2*(2*M+1)),∑s∈range M,if Odd v then
        Real.cot (d16e M v)*Real.cot (d16e M ((2*s+1)*v)) else 0:=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro v hv
      split_ifs with h
      · rw [mul_sum]
      · simp only [sum_const_zero]
end Na

namespace N1e
open MeasureTheory Set
open scoped Interval
def d250 (q r n:ℕ) (x:ℝ):ℝ:=
  x^(q*n+r-1)-x^(q*n+(q-r)-1)
noncomputable def coefficient (q r n:ℕ):ℝ:=
  1/((q:ℝ)*(n:ℝ)+(r:ℝ))-1/((q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ))
noncomputable def d24e (q r:ℕ) (x:ℝ):ℝ:=
  (x^(r-1)-x^(q-r-1))/(1-x^q)
theorem d6f (q r n:ℕ):Continuous (d250 q r n):=
  (continuous_id.pow _).sub (continuous_id.pow _)
theorem d1ad (q r n:ℕ):
    IntervalIntegrable (d250 q r n) volume 0 1:=
  (d6f q r n).intervalIntegrable 0 1
theorem d1a9 (q r n:ℕ) (hr:0< r) (hrq:r< q):
    (∫x in (0:ℝ)..1,d250 q r n x)=coefficient q r n:=by
  have he1:q*n+r-1+1=q*n+r:=by omega
  have he2:q*n+(q-r)-1+1=q*n+(q-r):=by omega
  have h1:((q*n+r-1:ℕ):ℝ)+1=(q:ℝ)*(n:ℝ)+(r:ℝ):=by
    exact_mod_cast he1
  have h2:((q*n+(q-r)-1:ℕ):ℝ)+1=(q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ):=by
    have h:=congrArg (fun t:ℕ=>(t:ℝ)) he2
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub hrq.le] at h
    linarith only [h]
  unfold d250 coefficient
  rw [intervalIntegral.integral_sub
    (f:=fun x:ℝ=> x^(q*n+r-1)) (g:=fun x:ℝ=> x^(q*n+(q-r)-1))
    ((continuous_id.pow _).intervalIntegrable 0 1)
    ((continuous_id.pow _).intervalIntegrable 0 1)]
  simp only [integral_pow,one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
  rw [h1,h2]
theorem d253 (q r n:ℕ) (hrq:r≤ q-r)
    (x:ℝ) (hx:x∈Icc 0 1):0≤ d250 q r n x:=by
  exact sub_nonneg.mpr (pow_le_pow_of_le_one hx.1 hx.2 (by omega))
theorem d254 (q r n:ℕ) (hrq:q-r≤ r)
    (x:ℝ) (hx:x∈Icc 0 1):d250 q r n x≤0:=by
  exact sub_nonpos.mpr (pow_le_pow_of_le_one hx.1 hx.2 (by omega))
theorem d1a8 (q r n:ℕ) (hr:0< r) (hrq:r< q):
    (∫x in (0:ℝ)..1,‖d250 q r n x‖)=‖coefficient q r n‖:=by
  have hi:=d1a9 q r n hr hrq
  rcases le_total r (q-r) with h|h
  · have hn:∀x∈Icc (0:ℝ) 1,0≤ d250 q r n x:=
      fun x hx=> d253 q r n h x hx
    have hc:0≤ coefficient q r n:=by
      rw [←hi]
      exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx=> hn x hx)
    rw [Real.norm_of_nonneg hc,←hi]
    apply intervalIntegral.integral_congr
    intro x hx
    exact Real.norm_of_nonneg (hn x (by simpa only [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using hx))
  · have hn:∀x∈Icc (0:ℝ) 1,d250 q r n x≤0:=
      fun x hx=> d254 q r n h x hx
    have hc:coefficient q r n≤0:=by
      rw [←hi]
      have ht:=intervalIntegral.integral_nonneg (μ:=volume) (a:=(0:ℝ)) (b:=1) (f:=fun x=> -d250 q r n x) (by norm_num) (fun x hx=> neg_nonneg.mpr (hn x hx))
      rw [intervalIntegral.integral_neg] at ht
      linarith only [ht]
    rw [Real.norm_of_nonpos hc,←hi,←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    exact Real.norm_of_nonpos (hn x (by simpa only [uIcc_of_le (by norm_num:(0:ℝ)≤1)] using hx))
theorem d251 (q r n:ℕ) (hr:0< r) (hrq:r< q) (x:ℝ):
    d250 q r n x=(x^(r-1)-x^(q-r-1))*(x^q)^n:=by
  have he1:q*n+r-1=q*n+(r-1):=by omega
  have he2:q*n+(q-r)-1=q*n+(q-r-1):=by omega
  simp only [d250,he1,he2,pow_add,pow_mul]
  ring
theorem d252 (q r:ℕ) (hr:0< r) (hrq:r< q)
    (x:ℝ) (hx:0< x) (hx1:x<1):
    HasSum (fun n=> d250 q r n x) (d24e q r x):=by
  have hq:q≠0:=by omega
  have hn:‖x^q‖<1:=by
    rw [Real.norm_of_nonneg (pow_nonneg hx.le q)]
    exact pow_lt_one₀ hx.le hx1 hq
  have h:=(hasSum_geometric_of_norm_lt_one hn).mul_left (x^(r-1)-x^(q-r-1))
  have he:∀n:ℕ,d250 q r n x=(x^(r-1)-x^(q-r-1))*(x^q)^n:=
    fun n=> d251 q r n hr hrq x
  simpa only [d24e,div_eq_mul_inv] using h.congr_fun he
end N1e

namespace N1c
open MeasureTheory Set Finset N1e
open scoped Interval
def d166 (n:ℕ) (x:ℝ):ℝ:=∑i∈range n,x^i
noncomputable def d106 (q r:ℕ) (x:ℝ):ℝ:=
  (d166 (q-r-1) x-d166 (r-1) x)/d166 q x
theorem d6e (n:ℕ):Continuous (d166 n):=by
  unfold d166
  exact continuous_finset_sum _ (fun i hi=> continuous_id.pow i)
theorem d167 (n:ℕ) (x:ℝ):
    (1-x)*d166 n x=1-x^n:=by
  induction n with
  | zero=> simp [d166]
  | succ n ih=>
    simp only [d166,sum_range_succ] at *
    rw [mul_add,ih,pow_succ]
    ring
theorem d168 (q:ℕ) (hq:0< q) (x:ℝ) (hx:0≤ x):
    0< d166 q x:=by
  have h:(1:ℝ)≤ d166 q x:=by
    simpa only [d166,pow_zero] using
      (single_le_sum (fun i (_:i∈range q)=> pow_nonneg hx i)
        (mem_range.mpr hq):x^0≤∑i∈range q,x^i)
  linarith only [h]
theorem d24f (q r:ℕ) (hr:0< r) (hrq:r< q)
    (x:ℝ) (hx:0< x) (hx1:x<1):
    d24e q r x=d106 q r x:=by
  have hq:0< q:=hr.trans hrq
  have hn:d166 q x≠0:=ne_of_gt (d168 q hq x hx.le)
  have hd:1-x^q≠0:=ne_of_gt (sub_pos.mpr (pow_lt_one₀ hx.le hx1 (Nat.ne_of_gt hq)))
  have hA:=d167 (r-1) x
  have hB:=d167 (q-r-1) x
  have hQ:=d167 q x
  unfold d24e d106
  apply (div_eq_div_iff hd hn).mpr
  have he:x^(r-1)-x^(q-r-1)=
      (1-x)*(d166 (q-r-1) x-d166 (r-1) x):=by
    linarith only [hA,hB]
  rw [he,←hQ]
  ring
theorem d6d (q r:ℕ) (hq:0< q):
    ContinuousOn (d106 q r) (Icc 0 1):=by
  unfold d106
  exact ((d6e (q-r-1)).continuousOn.sub
    (d6e (r-1)).continuousOn).div
      (d6e q).continuousOn
      (fun x hx=> ne_of_gt (d168 q hq x hx.1))
theorem d1ac (q r:ℕ) (hr:0< r) (hrq:r< q):
    IntervalIntegrable (d24e q r) volume 0 1:=by
  have h:= (d6d q r (hr.trans hrq)).intervalIntegrable_of_Icc (μ:=volume)
    (by norm_num:(0:ℝ)≤1)
  apply (intervalIntegrable_congr_uIoo (f:=d106 q r) (g:=d24e q r) ?_).mp h
  intro x hx
  have hx':x∈Ioo (0:ℝ) 1:=by simpa only [uIoo_of_le (by norm_num:(0:ℝ)≤1)] using hx
  exact (d24f q r hr hrq x hx'.1 hx'.2).symm
end N1c

namespace Nc2
open Finset Filter
open scoped Topology
theorem d368 (x:ℝ) (N:ℕ):
    (∑n∈range N,(1/((n:ℝ)+x)-1/((n:ℝ)+1+x)))=1/x-1/((N:ℝ)+x):=by
  induction N with
  | zero=> simp
  | succ N ih=>
    rw [sum_range_succ,ih]
    push_cast
    ring
theorem d18d (x:ℝ) (hx:0< x):
    HasSum (fun n:ℕ=>1/((n:ℝ)+x)-1/((n:ℝ)+1+x)) (1/x):=by
  have hn:∀n:ℕ,0≤1/((n:ℝ)+x)-1/((n:ℝ)+1+x):=by
    intro n
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
      (by linarith:(n:ℝ)+x≤(n:ℝ)+1+x))
  have hNat:Tendsto (fun N:ℕ=>(N:ℝ)+x) atTop atTop:=
    tendsto_atTop_add_const_right atTop x tendsto_natCast_atTop_atTop
  have hInv:Tendsto (fun N:ℕ=>1/((N:ℝ)+x)) atTop (𝓝 0):=hNat.const_div_atTop 1
  have h66:Tendsto (fun N:ℕ=>1/x-1/((N:ℝ)+x)) atTop (𝓝 (1/x)):=by
    simpa only [sub_zero] using
      (tendsto_const_nhds:Tendsto (fun _:ℕ=>1/x) atTop (𝓝 (1/x))).sub hInv
  apply (hasSum_iff_tendsto_nat_of_nonneg hn (1/x)).mpr
  simpa only [d368] using h66
end Nc2

namespace N22
open Finset Filter Nc2
open scoped Topology
theorem d2ab (x:ℝ) (hx:0< x) (hx1:x<1):
    (x:ℂ)∈Complex.integerComplement:=by
  rw [Complex.mem_integerComplement_iff]
  rintro ⟨n,hn⟩
  have hnR:(n:ℝ)=x:=by simpa using congrArg Complex.re hn
  have hn0:(0:ℤ)< n:=by exact_mod_cast (show (0:ℝ)<(n:ℝ) by rw [hnR];exact hx)
  have hn1:n<(1:ℤ):=by exact_mod_cast (show (n:ℝ)<(1:ℝ) by rw [hnR];exact hx1)
  omega
theorem d83 (x:ℝ) (hx:0< x) (hx1:x<1):
    HasSum (fun n:ℕ=>1/((n:ℝ)+x)-1/((n:ℝ)+1-x))
      (Real.pi*Real.cot (Real.pi*x)):=by
  have hz:=d2ab x hx hx1
  have hC:HasSum (cotTerm (x:ℂ))
      ((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*(x:ℂ))-1/(x:ℂ)):=by
    rw [cot_series_rep' hz]
    exact (summable_cotTerm hz).hasSum
  have hcoef:∀n:ℕ,(cotTerm (x:ℂ) n).re=
      1/(x-((n:ℝ)+1))+1/(x+((n:ℝ)+1)):=by
    intro n
    have he:cotTerm (x:ℂ) n=
        ((1/(x-((n:ℝ)+1))+1/(x+((n:ℝ)+1)):ℝ):ℂ):=by
      unfold cotTerm
      push_cast <;> ring
    simpa only [Complex.ofReal_re] using congrArg Complex.re he
  have hval:((Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*(x:ℂ))-1/(x:ℂ)).re=
      Real.pi*Real.cot (Real.pi*x)-1/x:=by
    have he:((Real.pi*Real.cot (Real.pi*x)-1/x:ℝ):ℂ)=
        (Real.pi:ℂ)*Complex.cot ((Real.pi:ℂ)*(x:ℂ))-1/(x:ℂ):=by
      simp only [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_div,
        Complex.ofReal_one,Complex.ofReal_cot]
    have h:=congrArg Complex.re he
    simpa only [Complex.ofReal_re] using h.symm
  have hR:=Complex.hasSum_re hC
  simp only [hcoef,hval] at hR
  have hAdd:=hR.add (d18d x hx)
  have hfun:∀n:ℕ,
      (1/(x-((n:ℝ)+1))+1/(x+((n:ℝ)+1)))+
        (1/((n:ℝ)+x)-1/((n:ℝ)+1+x))=
      1/((n:ℝ)+x)-1/((n:ℝ)+1-x):=by
    intro n
    have he1:x-((n:ℝ)+1)=-((n:ℝ)+1-x):=by ring
    have he2:x+((n:ℝ)+1)=(n:ℝ)+1+x:=by ring
    rw [he1,he2]
    simp only [div_neg]
    ring
  simpa only [sub_add_cancel] using hAdd.congr_fun (fun n=> (hfun n).symm)
theorem d84 (q r:ℕ) (hr:0< r) (hrq:r< q):
    HasSum (fun n:ℕ=>1/((q:ℝ)*(n:ℝ)+(r:ℝ))-
      1/((q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ)))
      ((Real.pi/(q:ℝ))*Real.cot (Real.pi*(r:ℝ)/(q:ℝ))):=by
  have hq:0< q:=hr.trans hrq
  have hqR:0<(q:ℝ):=by exact_mod_cast hq
  have hrR:0<(r:ℝ):=by exact_mod_cast hr
  let x:ℝ:=(r:ℝ)/(q:ℝ)
  have hx:0< x:=div_pos hrR hqR
  have hx1:x<1:=(div_lt_one hqR).mpr (by exact_mod_cast hrq)
  have h:=(d83 x hx hx1).mul_left (1/(q:ℝ))
  have hfun:∀n:ℕ,(1/(q:ℝ))*(1/((n:ℝ)+x)-1/((n:ℝ)+1-x))=
      1/((q:ℝ)*(n:ℝ)+(r:ℝ))-1/((q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ)):=by
    intro n
    have hD1:(q:ℝ)*((n:ℝ)+x)=(q:ℝ)*(n:ℝ)+(r:ℝ):=by
      dsimp [x]
      field_simp [ne_of_gt hqR] <;> ring
    have hD2:(q:ℝ)*((n:ℝ)+1-x)=(q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ):=by
      dsimp [x]
      field_simp [ne_of_gt hqR] <;> ring
    calc
      _=1/((q:ℝ)*((n:ℝ)+x))-1/((q:ℝ)*((n:ℝ)+1-x)):=by
        simp only [one_div,mul_inv_rev]
        ring
      _=_:=by rw [hD1,hD2]
  have hArg:Real.pi*x=Real.pi*(r:ℝ)/(q:ℝ):=by dsimp [x];ring
  have hval:(1/(q:ℝ))*(Real.pi*Real.cot (Real.pi*x))=
      (Real.pi/(q:ℝ))*Real.cot (Real.pi*(r:ℝ)/(q:ℝ)):=by rw [hArg];ring
  simpa only [hval] using h.congr_fun (fun n=> (hfun n).symm)
end N22

namespace N1d
open MeasureTheory Set N1e N1c
open N22
open scoped Interval
theorem d85 (q r:ℕ) (hr:0< r) (hrq:r< q):
    (∫x in (0:ℝ)..1,d24e q r x)=
      (Real.pi/(q:ℝ))*Real.cot (Real.pi*(r:ℝ)/(q:ℝ)):=by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 1)
  have hab:(0:ℝ)≤1:=by norm_num
  have hF:∀n:ℕ,Integrable (d250 q r n) μ:=
    fun n=>(d1ad q r n).1
  have hI:∀n:ℕ,(∫x,d250 q r n x ∂μ)=coefficient q r n:=by
    intro n
    rw [show (∫x,d250 q r n x ∂μ)=
      (∫x in (0:ℝ)..1,d250 q r n x) from
        (intervalIntegral.integral_of_le hab).symm]
    exact d1a9 q r n hr hrq
  have hN:∀n:ℕ,(∫x,‖d250 q r n x‖ ∂μ)=‖coefficient q r n‖:=by
    intro n
    rw [show (∫x,‖d250 q r n x‖ ∂μ)=
      (∫x in (0:ℝ)..1,‖d250 q r n x‖) from
        (intervalIntegral.integral_of_le hab).symm]
    exact d1a8 q r n hr hrq
  have h94:HasSum (coefficient q r)
      ((Real.pi/(q:ℝ))*Real.cot (Real.pi*(r:ℝ)/(q:ℝ))):=by
    change HasSum (fun n:ℕ=>1/((q:ℝ)*(n:ℝ)+(r:ℝ))-
      1/((q:ℝ)*(n:ℝ)+(q:ℝ)-(r:ℝ))) _
    exact d84 q r hr hrq
  have h74:Summable (fun n:ℕ=>∫x,‖d250 q r n x‖ ∂μ):=by
    simpa only [hN] using h94.summable.norm
  have h58:=hasSum_integral_of_summable_integral_norm hF h74
  have h25:HasSum (coefficient q r)
      (∫x,(∑'n:ℕ,d250 q r n x) ∂μ):=
    h58.congr_fun (fun n=>(hI n).symm)
  calc
    (∫x in (0:ℝ)..1,d24e q r x)=
        ∫x in (0:ℝ)..1,(∑'n:ℕ,d250 q r n x):=by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro x hx
      exact (d252 q r hr hrq x hx.1 hx.2).tsum_eq.symm
    _=(∫x,(∑'n:ℕ,d250 q r n x) ∂μ):=
      intervalIntegral.integral_of_le hab
    _=_:=h25.unique h94
end N1d

namespace N7f
def residue (m k b s:ℕ):ℕ:=(k*s+b)%m
def quotient (m k b s:ℕ):ℕ:=(k*s+b)/m
theorem d2c2 (m k b s:ℕ) (hm:0< m):residue m k b s< m:=Nat.mod_lt _ hm
theorem d2c4 (m k b s:ℕ) (hm:0< m) (hk:k< m):
    residue m k b (s+1)=
      if m≤ residue m k b s+k then residue m k b s+k-m else residue m k b s+k:=by
  have he:residue m k b (s+1)=(residue m k b s+k)%m:=by
    unfold residue
    rw [show k*(s+1)+b=(k*s+b)+k by ring,Nat.add_mod,Nat.mod_eq_of_lt hk]
  have hr:=d2c2 m k b s hm
  rw [he]
  split_ifs with hw
  · have hsmall:residue m k b s+k-m< m:=by omega
    rw [Nat.mod_eq_sub_mod hw,Nat.mod_eq_of_lt hsmall]
  · exact Nat.mod_eq_of_lt (by omega)
theorem d290 (m k b s:ℕ) (hm:0< m) (hk:k< m):
    quotient m k b (s+1)=quotient m k b s+
      if m≤ residue m k b s+k then 1 else 0:=by
  unfold quotient
  rw [show k*(s+1)+b=(k*s+b)+k by ring]
  split_ifs with hw
  · have hcond:m≤(k*s+b)%m+k%m:=by
      simpa only [residue,Nat.mod_eq_of_lt hk] using hw
    rw [Nat.add_div_eq_of_le_mod_add_mod hcond hm,Nat.div_eq_of_lt hk]
  · have hcond:(k*s+b)%m+k%m< m:=by
      simp only [Nat.mod_eq_of_lt hk]
      change residue m k b s+k< m
      omega
    rw [Nat.add_div_eq_of_add_mod_lt hcond,Nat.div_eq_of_lt hk]
theorem d293 (m k b:ℕ) (hm:0< m) (hk:k< m) (s:ℕ):
    quotient m k b (s+1)=quotient m k b s ∨
      quotient m k b (s+1)=quotient m k b s+1:=by
  rw [d290 m k b s hm hk]
  by_cases hw:m≤ residue m k b s+k <;> simp [hw]
theorem d3d7 (m k b s:ℕ) (hm:0< m) (hk:k< m):
    m≤ residue m k b s+k ↔ quotient m k b s< quotient m k b (s+1):=by
  rw [d290 m k b s hm hk]
  by_cases hw:m≤ residue m k b s+k <;> simp [hw]
theorem d3d9 (m k b s:ℕ) (hm:0< m) (hk:k< m)
    (hw:m≤ residue m k b s+k):residue m k b (s+1)< k:=by
  have hr:=d2c2 m k b s hm
  rw [d2c4 m k b s hm hk,if_pos hw]
  omega
theorem d3d6 (m k b s:ℕ) (hm:0< m) (hk:k< m)
    (hw:m≤ residue m k b s+k):
    m-1-residue m k b s=k-1-residue m k b (s+1):=by
  have hr:=d2c2 m k b s hm
  rw [d2c4 m k b s hm hk,if_pos hw]
  omega
theorem d2c3 (m k b s:ℕ):
    residue m k b s+m*quotient m k b s=k*s+b:=Nat.mod_add_div _ _
end N7f

namespace Ncf
open Finset N7f
variable {R:Type*} [CommRing R]
def d14b (x:R) (m k b N:ℕ):R:=∑s∈range N,x^(residue m k b s)
def d2cd (x:R) (m k b N:ℕ):R:=∑s∈range N,x^(m-1-residue m k b s)
def d3d0 (x:R) (m k b N:ℕ):R:=
  ∑s∈range N,if m≤ residue m k b s+k then x^(residue m k b (s+1)) else 0
def d3d3 (x:R) (m k b N:ℕ):R:=
  ∑s∈range N,if m≤ residue m k b s+k then x^(m-1-residue m k b s) else 0
theorem d14d (x:R) (m k b s:ℕ) (hm:0< m) (hk:k< m):
    x^(residue m k b s)*(1-x^k)=
      x^(residue m k b s)-x^(residue m k b (s+1))+
        (1-x^m)*(if m≤ residue m k b s+k then x^(residue m k b (s+1)) else 0):=by
  by_cases hw:m≤ residue m k b s+k
  · rw [if_pos hw]
    have he:residue m k b s+k=m+residue m k b (s+1):=by
      rw [d2c4 m k b s hm hk,if_pos hw]
      omega
    have hp:x^(residue m k b s)*x^k=x^m*x^(residue m k b (s+1)):=by
      rw [←pow_add,he,pow_add]
    calc
      _=x^(residue m k b s)-x^(residue m k b s)*x^k:=by ring
      _=x^(residue m k b s)-x^m*x^(residue m k b (s+1)):=by rw [hp]
      _=x^(residue m k b s)-x^(residue m k b (s+1))+
        (1-x^m)*x^(residue m k b (s+1)):=by ring
  · rw [if_neg hw,mul_zero,add_zero,d2c4 m k b s hm hk,if_neg hw,pow_add]
    ring
theorem d2cf (x:R) (m k b s:ℕ) (hm:0< m) (hk:k< m):
    x^(m-1-residue m k b s)-x^k*x^(m-1-residue m k b (s+1))=
      (1-x^m)*(if m≤ residue m k b s+k then x^(m-1-residue m k b s) else 0):=by
  have hr:=d2c2 m k b s hm
  have hnext:=d2c4 m k b s hm hk
  by_cases hw:m≤ residue m k b s+k
  · rw [if_pos hw] at hnext
    have he:k+(m-1-residue m k b (s+1))=m+(m-1-residue m k b s):=by omega
    have hp:x^k*x^(m-1-residue m k b (s+1))=x^m*x^(m-1-residue m k b s):=by
      rw [←pow_add,he,pow_add]
    rw [if_pos hw,hp] <;> ring
  · rw [if_neg hw] at hnext
    have he:k+(m-1-residue m k b (s+1))=m-1-residue m k b s:=by omega
    have hp:x^k*x^(m-1-residue m k b (s+1))=x^(m-1-residue m k b s):=by
      rw [←pow_add,he]
    rw [if_neg hw,hp] <;> ring
lemma d14c (x:R) (m k b N:ℕ):
    d14b x m k b (N+1)=d14b x m k b N+x^(residue m k b N):=
  sum_range_succ _ _
lemma d2ce (x:R) (m k b N:ℕ):
    d2cd x m k b (N+1)=d2cd x m k b N+x^(m-1-residue m k b N):=
  sum_range_succ _ _
lemma d3d2 (x:R) (m k b N:ℕ):
    d3d0 x m k b (N+1)=d3d0 x m k b N+
      if m≤ residue m k b N+k then x^(residue m k b (N+1)) else 0:=sum_range_succ _ _
lemma d3d5 (x:R) (m k b N:ℕ):
    d3d3 x m k b (N+1)=d3d3 x m k b N+
      if m≤ residue m k b N+k then x^(m-1-residue m k b N) else 0:=sum_range_succ _ _
theorem d14e (x:R) (m k b:ℕ) (hm:0< m) (hk:k< m) (N:ℕ):
    d14b x m k b N*(1-x^k)=
      x^(residue m k b 0)-x^(residue m k b N)+(1-x^m)*d3d0 x m k b N:=by
  induction N with
  | zero=> simp [d14b,d3d0]
  | succ N ih=>
    rw [d14c,d3d2]
    calc
      _=d14b x m k b N*(1-x^k)+x^(residue m k b N)*(1-x^k):=by ring
      _=(x^(residue m k b 0)-x^(residue m k b N)+(1-x^m)*d3d0 x m k b N)+
          (x^(residue m k b N)-x^(residue m k b (N+1))+
            (1-x^m)*(if m≤ residue m k b N+k then x^(residue m k b (N+1)) else 0)):=by
        rw [ih,d14d x m k b N hm hk]
      _=x^(residue m k b 0)-x^(residue m k b (N+1))+
          (1-x^m)*(d3d0 x m k b N+
            if m≤ residue m k b N+k then x^(residue m k b (N+1)) else 0):=by ring
theorem d2d0 (x:R) (m k b:ℕ) (hm:0< m) (hk:k< m) (N:ℕ):
    d2cd x m k b N*(1-x^k)=
      x^k*(x^(m-1-residue m k b N)-x^(m-1-residue m k b 0))+
        (1-x^m)*d3d3 x m k b N:=by
  induction N with
  | zero=> simp [d2cd,d3d3]
  | succ N ih=>
    have hs:x^(m-1-residue m k b N)*(1-x^k)=
        x^k*(x^(m-1-residue m k b (N+1))-x^(m-1-residue m k b N))+
          (1-x^m)*(if m≤ residue m k b N+k then x^(m-1-residue m k b N) else 0):=by
      rw [←d2cf x m k b N hm hk]
      ring
    rw [d2ce,d3d5]
    calc
      _=d2cd x m k b N*(1-x^k)+x^(m-1-residue m k b N)*(1-x^k):=by ring
      _=(x^k*(x^(m-1-residue m k b N)-x^(m-1-residue m k b 0))+
          (1-x^m)*d3d3 x m k b N)+
          (x^k*(x^(m-1-residue m k b (N+1))-x^(m-1-residue m k b N))+
            (1-x^m)*(if m≤ residue m k b N+k then x^(m-1-residue m k b N) else 0)):=by rw [ih,hs]
      _=x^k*(x^(m-1-residue m k b (N+1))-x^(m-1-residue m k b 0))+
          (1-x^m)*(d3d3 x m k b N+
            if m≤ residue m k b N+k then x^(m-1-residue m k b N) else 0):=by ring
end Ncf

namespace Nf1
open Finset
theorem d3a9 {G:Type*} [AddCommMonoid G]
    (f:ℕ→ℕ) (h0:f 0=0)
    (hstep:∀s:ℕ,f (s+1)=f s ∨ f (s+1)=f s+1) (H:ℕ→G) (N:ℕ):
    (∑s∈range N,if f s< f (s+1) then H (f (s+1)) else 0)=
      ∑j∈range (f N),H (j+1):=by
  classical
  induction N with
  | zero=> simp only [sum_range_zero,h0]
  | succ N ih=>
    rw [sum_range_succ,ih]
    rcases hstep N with hs|hs
    · rw [hs]
      simp
    · rw [hs,sum_range_succ]
      simp
end Nf1

namespace Nce
open Finset N7f Ncf Nf1
variable {R:Type*} [CommRing R]
theorem d3d8 (m K s:ℕ) (hm:0< m) (hk:2*K+1< m)
    (hw:m≤ residue m (2*K+1) K s+(2*K+1)):
    residue m (2*K+1) K (s+1)=
      (2*K+1)-1-((m*quotient m (2*K+1) K (s+1)+K)%(2*K+1)):=by
  let k:=2*K+1
  let j:=quotient m k K (s+1)
  let r:=residue m k K (s+1)
  let u:=(m*j+K)%k
  let t:=k-1-u
  have hk0:0< k:=by dsimp [k];omega
  have hr:r< k:=d3d9 m k K s hm hk hw
  have hu:u< k:=Nat.mod_lt _ hk0
  have hphase:r+m*j=k*(s+1)+K:=d2c3 m k K (s+1)
  have h1:r+m*j≡K [MOD k]:=by
    rw [hphase]
    simp only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod]
  have h2:m*j+K≡u [MOD k]:=by
    change (m*j+K)%k=((m*j+K)%k)%k
    exact (Nat.mod_mod _ _).symm
  have h3:r+u≡K+K [MOD k]:=by
    calc
      r+u≡r+(m*j+K) [MOD k]:=(Nat.ModEq.add_left r h2).symm
      _≡K+K [MOD k]:=by
        simpa only [Nat.add_assoc] using Nat.ModEq.add_right K h1
  have ht:t+u=K+K:=by dsimp [t,k] at *;omega
  have htLt:t< k:=by dsimp [t];omega
  have h27:r≡t [MOD k]:=by
    apply Nat.ModEq.add_right_cancel' u
    simpa only [ht] using h3
  exact Nat.ModEq.eq_of_lt_of_lt h27 hr htLt
theorem d3da (m K s:ℕ) (hm:0< m) (hk:2*K+1< m)
    (hw:m≤ residue m (2*K+1) K s+(2*K+1)):
    m-1-residue m (2*K+1) K s=
      (m*quotient m (2*K+1) K (s+1)+K)%(2*K+1):=by
  have hcomp:=d3d6 m (2*K+1) K s hm hk hw
  have hphase:=d3d8 m K s hm hk hw
  have hrem:(m*quotient m (2*K+1) K (s+1)+K)%(2*K+1)<2*K+1:=
    Nat.mod_lt _ (by omega)
  omega
theorem d3d1 (x:R) (m K:ℕ) (hm:0< m) (hk:2*K+1< m) (N:ℕ):
    d3d0 x m (2*K+1) K N=
      ∑j∈range (quotient m (2*K+1) K N),
        x^((2*K+1)-1-((m*(j+1)+K)%(2*K+1))):=by
  classical
  have h0:quotient m (2*K+1) K 0=0:=by
    unfold quotient
    simp only [Nat.mul_zero,Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have hsum:=d3a9 (quotient m (2*K+1) K) h0
    (d293 m (2*K+1) K hm hk)
    (fun j=> x^((2*K+1)-1-((m*j+K)%(2*K+1)))) N
  rw [←hsum]
  apply sum_congr rfl
  intro s hs
  by_cases hw:m≤ residue m (2*K+1) K s+(2*K+1)
  · rw [if_pos hw,if_pos ((d3d7 m (2*K+1) K s hm hk).mp hw),
      d3d8 m K s hm hk hw]
  · have hnot:¬quotient m (2*K+1) K s< quotient m (2*K+1) K (s+1):=
      fun h=> hw ((d3d7 m (2*K+1) K s hm hk).mpr h)
    rw [if_neg hw,if_neg hnot]
theorem d3d4 (x:R) (m K:ℕ) (hm:0< m) (hk:2*K+1< m) (N:ℕ):
    d3d3 x m (2*K+1) K N=
      ∑j∈range (quotient m (2*K+1) K N),x^((m*(j+1)+K)%(2*K+1)):=by
  classical
  have h0:quotient m (2*K+1) K 0=0:=by
    unfold quotient
    simp only [Nat.mul_zero,Nat.zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have hsum:=d3a9 (quotient m (2*K+1) K) h0
    (d293 m (2*K+1) K hm hk)
    (fun j=> x^((m*j+K)%(2*K+1))) N
  rw [←hsum]
  apply sum_congr rfl
  intro s hs
  by_cases hw:m≤ residue m (2*K+1) K s+(2*K+1)
  · rw [if_pos hw,if_pos ((d3d7 m (2*K+1) K s hm hk).mp hw),
      d3da m K s hm hk hw]
  · have hnot:¬quotient m (2*K+1) K s< quotient m (2*K+1) K (s+1):=
      fun h=> hw ((d3d7 m (2*K+1) K s hm hk).mpr h)
    rw [if_neg hw,if_neg hnot]
end Nce

namespace N5f
open Finset N7f Ncf Nce
variable {R:Type*} [CommRing R]
theorem d17f (M K:ℕ) (hKM:K< M):
    residue (2*M+1) (2*K+1) K 0=K ∧
    residue (2*M+1) (2*K+1) K M=M ∧
    quotient (2*M+1) (2*K+1) K 0=0 ∧
    quotient (2*M+1) (2*K+1) K M=K:=by
  have hK:K<2*M+1:=by omega
  have hM:M<2*M+1:=by omega
  have hm:0<2*M+1:=by omega
  have he:(2*K+1)*M+K=(2*M+1)*K+M:=by ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold residue
    simp only [Nat.mul_zero,Nat.zero_add,Nat.mod_eq_of_lt hK]
  · unfold residue
    rw [he]
    simp [Nat.add_mod,Nat.mod_eq_of_lt hM]
  · unfold quotient
    simp only [Nat.mul_zero,Nat.zero_add,Nat.div_eq_of_lt hK]
  · unfold quotient
    rw [he,Nat.mul_add_div hm,Nat.div_eq_of_lt hM,Nat.add_zero]
theorem d181 (x:R) (M K:ℕ) (hKM:K< M):
    let m:=2*M+1
    let k:=2*K+1
    (d14b x m k K M-d2cd x m k K M)*(1-x^k)+
      (∑j∈range K,(x^((m*(j+1)+K)%k)-x^(k-1-((m*(j+1)+K)%k))))*(1-x^m)=
        x^K-x^M-x^(M+k)+x^(m+K):=by
  dsimp only
  let m:=2*M+1
  let k:=2*K+1
  have hm:0< m:=by dsimp [m];omega
  have hk:k< m:=by dsimp [m,k];omega
  obtain ⟨hr0,hrM,hq0,hqM⟩:=d17f M K hKM
  have hP:=d14e x m k K hm hk M
  have hQ:=d2d0 x m k K hm hk M
  have hW:=d3d1 x m K hm hk M
  have hV:=d3d4 x m K hm hk M
  rw [hqM] at hW hV
  have hB:(∑j∈range K,(x^((m*(j+1)+K)%k)-x^(k-1-((m*(j+1)+K)%k))))=
      d3d3 x m k K M-d3d0 x m k K M:=by
    rw [hV,hW,sum_sub_distrib]
  have h26:m-1-M=M:=by dsimp [m];omega
  have hExp:k+(m-1-K)=m+K:=by dsimp [m,k];omega
  have hPow:x^k*x^(m-1-K)=x^(m+K):=by rw [←pow_add,hExp]
  have h7b:x^k*x^M=x^(M+k):=by rw [←pow_add,Nat.add_comm k M]
  rw [hr0,hrM] at hP
  rw [hr0,hrM,h26] at hQ
  have hQ':d2cd x m k K M*(1-x^k)=
      x^(M+k)-x^(m+K)+(1-x^m)*d3d3 x m k K M:=by
    calc
      _=x^k*(x^M-x^(m-1-K))+(1-x^m)*d3d3 x m k K M:=hQ
      _=x^(M+k)-x^(m+K)+(1-x^m)*d3d3 x m k K M:=by
        rw [mul_sub,h7b,hPow]
  rw [sub_mul,hP,hQ',hB]
  ring
theorem d150 (x:R) (M K:ℕ) (hKM:K≤ M):
    x^K-x^M-x^(M+(2*K+1))+x^((2*M+1)+K)=
      x^K*(1-x^(M-K))*(1-x^(M+K+1)):=by
  have h1:x^K*x^(M-K)=x^M:=by rw [←pow_add];congr 1;omega
  have h2:x^K*x^(M+K+1)=x^(M+(2*K+1)):=by rw [←pow_add];congr 1;omega
  have h3:x^M*x^(M+K+1)=x^((2*M+1)+K):=by rw [←pow_add];congr 1;omega
  calc
    _=x^K-x^K*x^(M-K)-x^K*x^(M+K+1)+(x^K*x^(M-K))*x^(M+K+1):=by
      rw [h1,h2,h3]
    _=x^K*(1-x^(M-K))*(1-x^(M+K+1)):=by ring
theorem d180 (x:R) (M K:ℕ) (hKM:K< M):
    let m:=2*M+1
    let k:=2*K+1
    (d14b x m k K M-d2cd x m k K M)*(1-x^k)+
      (∑j∈range K,(x^((m*(j+1)+K)%k)-x^(k-1-((m*(j+1)+K)%k))))*(1-x^m)=
        x^K*(1-x^(M-K))*(1-x^(M+K+1)):=by
  exact (d181 x M K hKM).trans (d150 x M K hKM.le)
end N5f

namespace N5b
open Finset N1e N7f
open Ncf N5f
noncomputable def d12c (M K:ℕ) (x:ℝ):ℝ:=
  ∑s∈range M,d24e (2*(2*M+1)) (2*residue (2*M+1) (2*K+1) K s+1) x
noncomputable def d2ef (M K:ℕ) (x:ℝ):ℝ:=
  ∑j∈range K,d24e (2*(2*K+1)) (2*(((2*M+1)*(j+1)+K)%(2*K+1))+1) x
theorem d228 (m t:ℕ) (ht:t< m) (x:ℝ):
    d24e (2*m) (2*t+1) x=
      ((x^2)^t-(x^2)^(m-1-t))/(1-(x^2)^m):=by
  have he1:2*t+1-1=2*t:=by omega
  have he2:2*m-(2*t+1)-1=2*(m-1-t):=by omega
  simp only [d24e,he1,he2,pow_mul]
theorem d12d (M K:ℕ) (x:ℝ):
    d12c M K x=
      (d14b (x^2) (2*M+1) (2*K+1) K M-
        d2cd (x^2) (2*M+1) (2*K+1) K M)/(1-(x^2)^(2*M+1)):=by
  unfold d12c d14b d2cd
  simp_rw [d228 (2*M+1) _ (d2c2 (2*M+1) (2*K+1) K _ (by omega))]
  rw [←sum_div,sum_sub_distrib]
theorem d2f0 (M K:ℕ) (x:ℝ):
    d2ef M K x=
      (∑j∈range K,((x^2)^(((2*M+1)*(j+1)+K)%(2*K+1))-
        (x^2)^(2*K+1-1-(((2*M+1)*(j+1)+K)%(2*K+1)))))/(1-(x^2)^(2*K+1)):=by
  unfold d2ef
  simp_rw [d228 (2*K+1) _ (Nat.mod_lt _ (by omega:0<2*K+1))]
  rw [←sum_div]
theorem d17e (M K:ℕ) (hKM:K< M)
    (x:ℝ) (hx:0< x) (hx1:x<1):
    d12c M K x+d2ef M K x=
      (x^2)^K*(1-(x^2)^(M-K))*(1-(x^2)^(M+K+1))/
        ((1-(x^2)^(2*M+1))*(1-(x^2)^(2*K+1))):=by
  have hx2:0≤ x^2:=sq_nonneg x
  have hx21:x^2<1:=by nlinarith
  have hdM:1-(x^2)^(2*M+1)≠0:=
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ hx2 hx21 (by omega)))
  have hdK:1-(x^2)^(2*K+1)≠0:=
    ne_of_gt (sub_pos.mpr (pow_lt_one₀ hx2 hx21 (by omega)))
  have hp:=d180 (x^2) M K hKM
  dsimp only at hp
  rw [d12d,d2f0]
  apply (eq_div_iff (mul_ne_zero hdM hdK)).mpr
  field_simp [hdM,hdK]
  nlinarith only [hp]
theorem d17d (M K:ℕ) (hKM:K< M)
    (x:ℝ) (hx:0< x) (hx1:x<1):
    0≤ d12c M K x+d2ef M K x:=by
  rw [d17e M K hKM x hx hx1]
  have hx2:0≤ x^2:=sq_nonneg x
  have hx21:x^2≤1:=by nlinarith
  apply div_nonneg
  · exact mul_nonneg (mul_nonneg (pow_nonneg hx2 K)
      (sub_nonneg.mpr (pow_le_one₀ hx2 hx21)))
      (sub_nonneg.mpr (pow_le_one₀ hx2 hx21))
  · exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hx2 hx21))
      (sub_nonneg.mpr (pow_le_one₀ hx2 hx21))
end N5b

namespace N23
theorem d75 (x:ℝ) (n:ℕ):
    Real.cot (x+(n:ℝ)*Real.pi)=Real.cot x:=by
  rw [←Real.tan_inv_eq_cot,Real.tan_add_nat_mul_pi,Real.tan_inv_eq_cot]
theorem d76 (x:ℝ):
    Real.cot (x+Real.pi/2)= -Real.tan x:=by
  rw [Real.cot_eq_cos_div_sin,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,
    Real.tan_eq_sin_div_cos,neg_div]
theorem d7e (N q:ℕ) (hq:0< q):
    Real.cot (Real.pi*(N:ℝ)/(q:ℝ))=
      Real.cot (Real.pi*((N%q:ℕ):ℝ)/(q:ℝ)):=by
  have hqR:(q:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt hq)
  have hcast:(N:ℝ)=((N%q:ℕ):ℝ)+(q:ℝ)*((N/q:ℕ):ℝ):=by
    exact_mod_cast (Nat.mod_add_div N q).symm
  have hangle:Real.pi*(N:ℝ)/(q:ℝ)=
      Real.pi*((N%q:ℕ):ℝ)/(q:ℝ)+((N/q:ℕ):ℝ)*Real.pi:=by
    calc
      _=Real.pi*(((N%q:ℕ):ℝ)+(q:ℝ)*((N/q:ℕ):ℝ))/(q:ℝ):=by rw [hcast]
      _=_:=by field_simp [hqR] <;> ring
  rw [hangle,d75]
theorem d227 (v m:ℕ) (hm:0< m):
    (2*v+1)%(2*m)=2*(v%m)+1:=by
  have hr:v%m< m:=Nat.mod_lt v hm
  have he:2*v+1=(2*(v%m)+1)+(2*m)*(v/m):=by
    calc
      _=2*(v%m+m*(v/m))+1:=by rw [Nat.mod_add_div]
      _=_:=by ring
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
theorem d22b (M K s:ℕ):
    ((2*K+1)*(2*s+1))%(2*(2*M+1))=
      2*(((2*K+1)*s+K)%(2*M+1))+1:=by
  have he:(2*K+1)*(2*s+1)=2*((2*K+1)*s+K)+1:=by ring
  rw [he,d227 _ _ (by omega)]
theorem d304 (M K j:ℕ):
    (2*(2*M+1)*(j+1)+(2*K+1))%(2*(2*K+1))=
      2*(((2*M+1)*(j+1)+K)%(2*K+1))+1:=by
  have he:2*(2*M+1)*(j+1)+(2*K+1)=2*((2*M+1)*(j+1)+K)+1:=by ring
  rw [he,d227 _ _ (by omega)]
end N23

namespace N5c
open MeasureTheory Set Finset N1e N1c
open N1d N5b N23
open N7f
open scoped Interval
noncomputable def d172 (M K:ℕ):ℝ:=
  ∑s∈range M,Real.cot (Real.pi*(((2*K+1)*(2*s+1):ℕ):ℝ)/((2*(2*M+1):ℕ):ℝ))
noncomputable def d17a (M K:ℕ):ℝ:=
  ∑j∈range K,Real.tan (Real.pi*((2*M+1:ℕ):ℝ)*((j+1:ℕ):ℝ)/((2*K+1:ℕ):ℝ))
theorem d12e (M K:ℕ):
    IntervalIntegrable (d12c M K) volume 0 1:=by
  have h:∀s∈range M,IntervalIntegrable
      (d24e (2*(2*M+1)) (2*residue (2*M+1) (2*K+1) K s+1)) volume 0 1:=by
    intro s hs
    apply d1ac
    · omega
    · have hr:=d2c2 (2*M+1) (2*K+1) K s (by omega)
      omega
  have he:d12c M K=∑s∈range M,
      d24e (2*(2*M+1)) (2*residue (2*M+1) (2*K+1) K s+1):=by
    funext x
    simp only [d12c,Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum (range M) h
theorem d2f1 (M K:ℕ):
    IntervalIntegrable (d2ef M K) volume 0 1:=by
  have h:∀j∈range K,IntervalIntegrable
      (d24e (2*(2*K+1)) (2*(((2*M+1)*(j+1)+K)%(2*K+1))+1)) volume 0 1:=by
    intro j hj
    apply d1ac
    · omega
    · have hr:=Nat.mod_lt ((2*M+1)*(j+1)+K) (by omega:0<2*K+1)
      omega
  have he:d2ef M K=∑j∈range K,
      d24e (2*(2*K+1)) (2*(((2*M+1)*(j+1)+K)%(2*K+1))+1):=by
    funext x
    simp only [d2ef,Finset.sum_apply]
  rw [he]
  exact IntervalIntegrable.sum (range K) h
theorem d1a7 (M K:ℕ):
    (∫x in (0:ℝ)..1,d12c M K x)=
      (Real.pi/((2*(2*M+1):ℕ):ℝ))*d172 M K:=by
  unfold d12c d172
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    rw [d85 _ _ (by omega)
      (by have h:=d2c2 (2*M+1) (2*K+1) K s (by omega);omega)]
    have hc:=d7e ((2*K+1)*(2*s+1)) (2*(2*M+1)) (by omega)
    rw [d22b] at hc
    exact congrArg (fun t:ℝ=>(Real.pi/((2*(2*M+1):ℕ):ℝ))*t) hc.symm
  · intro s hs
    apply d1ac
    · omega
    · have h:=d2c2 (2*M+1) (2*K+1) K s (by omega)
      omega
theorem d1aa (M K:ℕ):
    (∫x in (0:ℝ)..1,d2ef M K x)=
      -(Real.pi/((2*(2*K+1):ℕ):ℝ))*d17a M K:=by
  unfold d2ef d17a
  rw [intervalIntegral.integral_finsetSum]
  · rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [d85 _ _ (by omega)
      (by have h:=Nat.mod_lt ((2*M+1)*(j+1)+K) (by omega:0<2*K+1);omega)]
    have hc:=d7e (2*(2*M+1)*(j+1)+(2*K+1)) (2*(2*K+1)) (by omega)
    rw [d304] at hc
    rw [←hc]
    have hkR:((2*K+1:ℕ):ℝ)≠0:=by positivity
    have hangle:Real.pi*((2*(2*M+1)*(j+1)+(2*K+1):ℕ):ℝ)/((2*(2*K+1):ℕ):ℝ)=
        Real.pi*((2*M+1:ℕ):ℝ)*((j+1:ℕ):ℝ)/((2*K+1:ℕ):ℝ)+Real.pi/2:=by
      push_cast
      field_simp <;> ring
    rw [hangle,d76]
    ring
  · intro j hj
    apply d1ac
    · omega
    · have h:=Nat.mod_lt ((2*M+1)*(j+1)+K) (by omega:0<2*K+1)
      omega
theorem d17c (M K:ℕ) (hKM:K< M):
    (((2*M+1:ℕ):ℝ)/((2*K+1:ℕ):ℝ))*d17a M K≤ d172 M K:=by
  have hab:(0:ℝ)≤1:=by norm_num
  have hnonneg:0≤∫x in (0:ℝ)..1,(d12c M K x+d2ef M K x):=by
    calc
      0≤∫x in (0:ℝ)..1,
          (if x∈Ioo (0:ℝ) 1 then d12c M K x+d2ef M K x else 0):=by
        apply intervalIntegral.integral_nonneg_of_forall hab
        intro x
        split_ifs with h
        · exact d17d M K hKM x h.1 h.2
        · exact le_rfl
      _=_:=by
        apply intervalIntegral.integral_congr_Ioo_of_le hab
        intro x hx
        exact if_pos hx
  rw [intervalIntegral.integral_add (d12e M K)
    (d2f1 M K),d1a7,d1aa] at hnonneg
  have hcoef:0< Real.pi/((2*(2*M+1):ℕ):ℝ):=by positivity
  have he:(Real.pi/((2*(2*M+1):ℕ):ℝ))*
      (d172 M K-(((2*M+1:ℕ):ℝ)/((2*K+1:ℕ):ℝ))*d17a M K)=
      (Real.pi/((2*(2*M+1):ℕ):ℝ))*d172 M K+
        -(Real.pi/((2*(2*K+1):ℕ):ℝ))*d17a M K:=by
    push_cast
    field_simp <;> ring
  have hm:0≤(Real.pi/((2*(2*M+1):ℕ):ℝ))*
      (d172 M K-(((2*M+1:ℕ):ℝ)/((2*K+1:ℕ):ℝ))*d17a M K):=by
    rw [he]
    exact hnonneg
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hcoef).mp hm)
end N5c

namespace N5d
open Finset N23 N20
noncomputable def dbc (M a:ℕ):ℝ:=
  Real.cot (d16e M a)*(∑s∈range M,Real.cot (d16e M ((2*s+1)*a)))
noncomputable def d216 (M a:ℕ):ℝ:=
  if Odd a then dbc M a else 0
theorem d79 (M n a:ℕ) (ha:a≤2*(2*M+1)):
    Real.cot (d16e M (n*(2*(2*M+1)-a)))=
      -Real.cot (d16e M (n*a)):=by
  have he:d16e M (n*(2*(2*M+1)-a))=
      -d16e M (n*a)+(n:ℝ)*Real.pi:=by
    unfold d16e
    simp only [Nat.cast_mul,Nat.cast_sub ha]
    have hq:((2*(2*M+1):ℕ):ℝ)≠0:=by positivity
    field_simp [hq]
    ring
  rw [he,d75]
  rw [Real.cot_eq_cos_div_sin,Real.cos_neg,Real.sin_neg,div_neg,
    Real.cot_eq_cos_div_sin]
theorem dbe (M a:ℕ) (ha:a≤2*(2*M+1)):
    dbc M (2*(2*M+1)-a)=dbc M a:=by
  have h1:=d79 M 1 a ha
  simp only [Nat.one_mul] at h1
  unfold dbc
  rw [h1]
  simp_rw [d79 M _ a ha]
  rw [sum_neg_distrib,neg_mul_neg]
theorem d218 (M a:ℕ) (ha:a≤2*(2*M+1)):
    d216 M (2*(2*M+1)-a)=d216 M a:=by
  have hodd:Odd (2*(2*M+1)-a)↔Odd a:=by
    rw [Nat.odd_iff,Nat.odd_iff]
    omega
  unfold d216
  simp only [hodd,dbe M a ha]
theorem d219 (M:ℕ):d216 M 0=0:=by
  simp only [d216,Nat.not_odd_zero,if_false]
theorem d217 (M:ℕ):d216 M (2*M+1)=0:=by
  have he:d16e M (2*M+1)=Real.pi/2:=by
    unfold d16e
    have hm:((2*M+1:ℕ):ℝ)≠0:=by positivity
    push_cast at *
    field_simp [hm]
  have hc:Real.cot (d16e M (2*M+1))=0:=by
    rw [he,Real.cot_eq_cos_div_sin,Real.cos_pi_div_two,zero_div]
  unfold d216 dbc
  simp only [hc,zero_mul,ite_self]
theorem d36a (p:ℕ) (hp:0< p) (f:ℕ→ℝ)
    (h0:f 0=0) (hmid:f p=0)
    (hreflect:∀a∈Ico 1 p,f (2*p-a)=f a):
    (∑a∈range (2*p),f a)=2*(∑a∈Ico 1 p,f a):=by
  have hA:=sum_range_add_sum_Ico f (show 1≤ p by omega)
  simp only [sum_range_one,h0,zero_add] at hA
  have hB:=sum_range_add_sum_Ico f (show p≤2*p by omega)
  have hC:=sum_Ico_consecutive f (show p≤ p+1 by omega) (show p+1≤2*p by omega)
  simp only [Nat.Ico_succ_singleton,sum_singleton,hmid,zero_add] at hC
  have hD:=sum_Ico_reflect f 1 (m:=p) (n:=2*p) (by omega)
  have he1:2*p+1-p=p+1:=by omega
  have he2:2*p+1-1=2*p:=by omega
  rw [he1,he2] at hD
  have hE:(∑a∈Ico 1 p,f (2*p-a))=∑a∈Ico 1 p,f a:=sum_congr rfl hreflect
  linarith only [hA,hB,hC,hD,hE]
theorem d363 (M:ℕ):
    (∑a∈range (2*(2*M+1)),d216 M a)=
      2*(∑a∈Ico 1 (2*M+1),d216 M a):=by
  apply d36a (2*M+1) (by omega) (d216 M)
    (d219 M) (d217 M)
  intro a ha
  exact d218 M a (by have h:a<2*M+1:=(mem_Ico.mp ha).2;omega)
end N5d

namespace Nb
open Finset Na N5d
open N5c N20 N93
theorem dbd (M K:ℕ):
    dbc M (2*K+1)=Real.cot (d16e M (2*K+1))*d172 M K:=by
  unfold dbc d172 d16e
  congr 1
  apply sum_congr rfl
  intro s hs
  rw [Nat.mul_comm (2*s+1) (2*K+1)]
theorem da (M:ℕ) (hp:(2*M+1).Prime):
    (Nc6.S (2*M+1):ℝ)=
      (2/((2*M+1:ℕ):ℝ))*(∑K∈range M,
        Real.cot (d16e M (2*K+1))*d172 M K):=by
  have h:=d9 M hp
  change ((2*M+1:ℕ):ℝ)*(Nc6.S (2*M+1):ℝ)=
    ∑v∈range (2*(2*M+1)),d216 M v at h
  rw [d363] at h
  have hsum:(∑a∈Ico 1 (2*M+1),d216 M a)=
      ∑K∈range M,Real.cot (d16e M (2*K+1))*d172 M K:=by
    unfold d216
    rw [←sum_filter,d366]
    simp only [dbd]
  rw [hsum] at h
  have hpR:((2*M+1:ℕ):ℝ)≠0:=by positivity
  calc
    (Nc6.S (2*M+1):ℝ)=
        (((2*M+1:ℕ):ℝ)*(Nc6.S (2*M+1):ℝ))/((2*M+1:ℕ):ℝ):=by field_simp [hpR]
    _=(2*(∑K∈range M,Real.cot (d16e M (2*K+1))*d172 M K))/((2*M+1:ℕ):ℝ):=by rw [h]
    _=_:=by ring
end Nb

namespace N21
open Finset
noncomputable def d21d (N:ℕ):ℝ:=∑s∈range N,1/(2*(s:ℝ)+1)
theorem d7c (x:ℝ) (hx:0< x) (hx1:x≤ Real.pi/3):
    1/(2*x)≤ Real.cot x:=by
  have hp:=Real.pi_pos
  have hxpi:x< Real.pi:=by linarith
  have hs:0< Real.sin x:=Real.sin_pos_of_pos_of_lt_pi hx hxpi
  have hc:(1/2:ℝ)≤ Real.cos x:=by
    have h:=Real.cos_le_cos_of_nonneg_of_le_pi hx.le
      (show Real.pi/3≤ Real.pi by linarith) hx1
    simpa only [Real.cos_pi_div_three] using h
  rw [Real.cot_eq_cos_div_sin]
  calc
    1/(2*x)=(1/2:ℝ)/x:=by ring
    _≤ Real.cos x/x:=div_le_div_of_nonneg_right hc hx.le
    _≤ Real.cos x/Real.sin x:=div_le_div_of_nonneg_left
      (by linarith only [hc]) hs (Real.sin_le hx.le)
theorem d80 (x:ℝ) (hx:0< x) (hx1:x< Real.pi/2):
    0≤ Real.cot x:=by
  have hs:0< Real.sin x:=Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hc:0≤ Real.cos x:=le_of_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hx1⟩)
  rw [Real.cot_eq_cos_div_sin]
  exact div_nonneg hc hs.le
theorem d21e (N:ℕ):
    (1/2:ℝ)*Real.log ((N:ℝ)+1)≤ d21d N:=by
  have hh:(harmonic N:ℝ)=∑s∈range N,1/((s:ℝ)+1):=by
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,Nat.cast_add,
      Nat.cast_one,one_div]
  calc
    (1/2:ℝ)*Real.log ((N:ℝ)+1)≤(1/2:ℝ)*(harmonic N:ℝ):=by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      simpa only [Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic N
    _=∑s∈range N,(1/2:ℝ)*(1/((s:ℝ)+1)):=by rw [hh,mul_sum]
    _≤ d21d N:=by
      apply sum_le_sum
      intro s hs
      change (1/2:ℝ)*(1/((s:ℝ)+1))≤1/(2*(s:ℝ)+1)
      calc
        _=1/(2*((s:ℝ)+1)):=by simp only [one_div,mul_inv_rev];ring
        _≤ _:=one_div_le_one_div_of_le (by positivity) (by linarith)
theorem d81 (m r:ℕ) (hm:0< m) (hr:0< r) (hsize:3*r≤2*m):
    (m:ℝ)/(Real.pi*(r:ℝ))≤ Real.cot (Real.pi*(r:ℝ)/(2*(m:ℝ))):=by
  have hmR:0<(m:ℝ):=by exact_mod_cast hm
  have hrR:0<(r:ℝ):=by exact_mod_cast hr
  have hsR:3*(r:ℝ)≤2*(m:ℝ):=by exact_mod_cast hsize
  have hx:0< Real.pi*(r:ℝ)/(2*(m:ℝ)):=by positivity
  have hx1:Real.pi*(r:ℝ)/(2*(m:ℝ))≤ Real.pi/3:=by
    apply (div_le_iff₀ (by positivity:(0:ℝ)<2*(m:ℝ))).mpr
    have h:=mul_le_mul_of_nonneg_left hsR Real.pi_pos.le
    nlinarith only [h]
  have h:=d7c _ hx hx1
  have he:1/(2*(Real.pi*(r:ℝ)/(2*(m:ℝ))))=(m:ℝ)/(Real.pi*(r:ℝ)):=by
    field_simp [ne_of_gt hmR,ne_of_gt hrR,Real.pi_ne_zero]
  rwa [he] at h
end N21

namespace N24
open Set N21
theorem d82 (x:ℝ) (hx:0< x) (hx1:x< Real.pi/2):
    Real.cot x≤1/x:=by
  have h:=Real.le_tan hx.le hx1
  have ht:0< Real.tan x:=hx.trans_le h
  rw [←Real.tan_inv_eq_cot,←one_div]
  exact one_div_le_one_div_of_le hx h
theorem d18b (x:ℝ) (hs:Real.sin x≠0):
    HasDerivAt Real.cot (-1/(Real.sin x)^2) x:=by
  have h:=(Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs
  have he:((-Real.sin x)*Real.sin x-Real.cos x*Real.cos x)/(Real.sin x)^2=
      -1/(Real.sin x)^2:=by
    congr 1
    nlinarith only [Real.sin_sq_add_cos_sq x]
  rw [he] at h
  have hf:Real.cot=(fun y:ℝ=> Real.cos y/Real.sin y):=by
    funext y
    exact Real.cot_eq_cos_div_sin y
  rw [hf]
  exact h
theorem d18c (x:ℝ) (hs:Real.sin x≠0):
    HasDerivAt (fun y:ℝ=> y*Real.cot y)
      ((Real.cos x*Real.sin x-x)/(Real.sin x)^2) x:=by
  have h:=(hasDerivAt_id x).mul (d18b x hs)
  change HasDerivAt (fun y:ℝ=> y*Real.cot y) (1*Real.cot x+x*(-1/(Real.sin x)^2)) x at h
  have he:1*Real.cot x+x*(-1/(Real.sin x)^2)=
      (Real.cos x*Real.sin x-x)/(Real.sin x)^2:=by
    rw [Real.cot_eq_cos_div_sin]
    field_simp [hs]
    ring
  rw [he] at h
  exact h
theorem d201:
    AntitoneOn (fun x:ℝ=> x*Real.cot x) (Ioo 0 (Real.pi/2)):=by
  have hd:∀x∈Ioo (0:ℝ) (Real.pi/2),
      HasDerivAt (fun y:ℝ=> y*Real.cot y)
        ((Real.cos x*Real.sin x-x)/(Real.sin x)^2) x:=by
    intro x hx
    apply d18c
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos]))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo (0:ℝ) (Real.pi/2))
    (f':=fun x=>(Real.cos x*Real.sin x-x)/(Real.sin x)^2)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    have hx':x∈Ioo (0:ℝ) (Real.pi/2):=interior_subset hx
    have h:=Real.sin_le (show 0≤2*x by linarith [hx'.1])
    rw [Real.sin_two_mul] at h
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith only [h]) (sq_nonneg _)
end N24

namespace N95
open Set N24 N21
noncomputable def d23a (P x:ℝ):ℝ:=
  (Real.pi*x/(2*P))*Real.cot (Real.pi*x/(2*P))
noncomputable def d234 (P x:ℝ):ℝ:=
  (Real.pi/(2*P))*Real.cot (Real.pi*x/(2*P))
theorem d77:AntitoneOn Real.cot (Ioc 0 (Real.pi/2)):=by
  have hd:∀x∈Ioc (0:ℝ) (Real.pi/2),HasDerivAt Real.cot (-1/(Real.sin x)^2) x:=by
    intro x hx
    apply d18b
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2,Real.pi_pos]))
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (0:ℝ) (Real.pi/2))
    (f':=fun x=> -1/(Real.sin x)^2)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).hasDerivWithinAt
  · intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
theorem d7f (x:ℝ) (hx:0< x) (hx1:x≤ Real.pi/2):
    0≤ Real.cot x:=by
  rcases lt_or_eq_of_le hx1 with h|h
  · exact d80 x hx h
  · rw [h,Real.cot_eq_cos_div_sin,Real.cos_pi_div_two,zero_div]
theorem d23c (P x:ℝ) (hP:0< P) (hx:0< x) (hxP:x≤ P):
    Real.pi*x/(2*P)∈Ioc 0 (Real.pi/2):=by
  refine ⟨by positivity,?_⟩
  apply (div_le_iff₀ (by positivity:(0:ℝ)<2*P)).mpr
  have h:=mul_le_mul_of_nonneg_left hxP Real.pi_pos.le
  nlinarith only [h]
theorem d239 (P x:ℝ) (hP:0< P) (hx:0< x) (hxP:x≤ P):
    0≤ d234 P x:=by
  have ha:=d23c P x hP hx hxP
  exact mul_nonneg (by positivity) (d7f _ ha.1 ha.2)
theorem d23b (P x:ℝ) (hP:0< P) (hx:0< x) (hxP:x< P):
    0≤ d23a P x ∧ d23a P x≤1:=by
  have ha:=d23c P x hP hx hxP.le
  have ha':Real.pi*x/(2*P)< Real.pi/2:=by
    apply (div_lt_iff₀ (by positivity:(0:ℝ)<2*P)).mpr
    have h:=mul_lt_mul_of_pos_left hxP Real.pi_pos
    nlinarith only [h]
  refine ⟨mul_nonneg ha.1.le (d80 _ ha.1 ha'),?_⟩
  have h:=mul_le_mul_of_nonneg_left (d82 _ ha.1 ha') ha.1.le
  have he:(Real.pi*x/(2*P))*(1/(Real.pi*x/(2*P)))=1:=by
    simpa only [one_div] using mul_inv_cancel₀ (ne_of_gt ha.1)
  change (Real.pi*x/(2*P))*Real.cot (Real.pi*x/(2*P))≤1
  rwa [he] at h
theorem d237 (P x:ℝ) (hx:x≠0):
    d234 P x=d23a P x/x:=by
  unfold d234 d23a
  by_cases hP:P=0
  · simp only [hP,mul_zero,div_zero,zero_mul,zero_div]
  · field_simp [hx,hP] <;> ring
theorem d238 (P x:ℝ) (hP:0< P) (hx:0< x) (hxP:x< P):
    d234 P x≤1/x:=by
  rw [d237 P x (ne_of_gt hx)]
  exact div_le_div_of_nonneg_right (d23b P x hP hx hxP).2 hx.le
theorem d235 (P K:ℝ) (hP:0< P) (hK:0< K):
    Antitone (fun j:ℕ=> d234 P (min (K+(j:ℝ)) P)):=by
  intro i j hij
  have hi:0< min (K+(i:ℝ)) P:=lt_min (by positivity) hP
  have hj:0< min (K+(j:ℝ)) P:=lt_min (by positivity) hP
  have hijR:(i:ℝ)≤(j:ℝ):=by exact_mod_cast hij
  have hmin:min (K+(i:ℝ)) P≤ min (K+(j:ℝ)) P:=
    min_le_min (add_le_add le_rfl hijR) (le_refl P)
  have hai:=d23c P _ hP hi (min_le_right _ _)
  have haj:=d23c P _ hP hj (min_le_right _ _)
  have harg:Real.pi*min (K+(i:ℝ)) P/(2*P)≤ Real.pi*min (K+(j:ℝ)) P/(2*P):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin Real.pi_pos.le) (by positivity)
  exact mul_le_mul_of_nonneg_left (d77 hai haj harg) (by positivity)
theorem d236 (P K:ℝ) (hP:0< P) (hK:0< K) (j:ℕ):
    0≤ d234 P (min (K+(j:ℝ)) P):=
  d239 P _ hP (lt_min (by positivity) hP) (min_le_right _ _)
end N95

namespace N50
open Finset N21
noncomputable def d212 (M:ℕ):ℝ:=
  ∑s∈range M,Real.cot (Real.pi*(2*(s:ℝ)+1)/(2*(2*(M:ℝ)+1)))
theorem d21f (M s:ℕ) (hs:s< M):
    0≤ Real.cot (Real.pi*(2*(s:ℝ)+1)/(2*(2*(M:ℝ)+1))):=by
  apply d80
  · positivity
  · apply (div_lt_iff₀ (by positivity:(0:ℝ)<2*(2*(M:ℝ)+1))).mpr
    have hsR:(s:ℝ)<(M:ℝ):=by exact_mod_cast hs
    nlinarith [mul_pos Real.pi_pos (sub_pos.mpr hsR)]
theorem d215 (M:ℕ):
    ((2*(M:ℝ)+1)/Real.pi)*d21d (M/2)≤ d212 M:=by
  have hNM:M/2≤ M:=Nat.div_le_self _ _
  calc
    _=∑s∈range (M/2),((2*(M:ℝ)+1)/Real.pi)*(1/(2*(s:ℝ)+1)):=by
      unfold d21d
      rw [mul_sum]
    _≤∑s∈range (M/2),Real.cot (Real.pi*(2*(s:ℝ)+1)/(2*(2*(M:ℝ)+1))):=by
      apply sum_le_sum
      intro s hs
      have hsN:s< M/2:=mem_range.mp hs
      have hsize:3*(2*s+1)≤2*(2*M+1):=by omega
      have h:=d81 (2*M+1) (2*s+1) (by omega) (by omega) hsize
      push_cast at h
      calc
        _=(2*(M:ℝ)+1)/(Real.pi*(2*(s:ℝ)+1)):=by simp only [div_eq_mul_inv,mul_inv_rev];ring
        _≤ _:=h
    _≤ d212 M:=by
      apply sum_le_sum_of_subset_of_nonneg (range_mono hNM)
      intro s hs hnot
      exact d21f M s (mem_range.mp hs)
theorem d213 (M:ℕ):
    ((2*(M:ℝ)+1)/Real.pi)*((1/2:ℝ)*Real.log (((M/2:ℕ):ℝ)+1))≤ d212 M:=by
  exact (mul_le_mul_of_nonneg_left (d21e (M/2))
    (by positivity)).trans (d215 M)
theorem d13b (M:ℕ) (hM:1≤ M):
    ((2*(M:ℝ)+1)/Real.pi^2)*Real.log (((M/2:ℕ):ℝ)+1)≤
      (2/(2*(M:ℝ)+1))*Real.cot (Real.pi/(2*(2*(M:ℝ)+1)))*d212 M:=by
  have hCot:=d81 (2*M+1) 1 (by omega) (by omega) (by omega)
  push_cast at hCot
  simp only [mul_one] at hCot
  have hC:=d213 M
  have hlog:0≤ Real.log (((M/2:ℕ):ℝ)+1):=Real.log_nonneg (by have h:0≤((M/2:ℕ):ℝ):=Nat.cast_nonneg _;linarith)
  have hLC:0≤((2*(M:ℝ)+1)/Real.pi)*((1/2:ℝ)*Real.log (((M/2:ℕ):ℝ)+1)):=
    mul_nonneg (by positivity) (mul_nonneg (by norm_num) hlog)
  have h2a:0≤ Real.cot (Real.pi/(2*(2*(M:ℝ)+1))):=
    (by positivity:0≤(2*(M:ℝ)+1)/Real.pi).trans hCot
  have hprod:=mul_le_mul hCot hC hLC h2a
  have h:=mul_le_mul_of_nonneg_left hprod (show 0≤2/(2*(M:ℝ)+1) by positivity)
  have he:(2/(2*(M:ℝ)+1))*(((2*(M:ℝ)+1)/Real.pi)*
      (((2*(M:ℝ)+1)/Real.pi)*((1/2:ℝ)*Real.log (((M/2:ℕ):ℝ)+1))))=
      ((2*(M:ℝ)+1)/Real.pi^2)*Real.log (((M/2:ℕ):ℝ)+1):=by
    field_simp [Real.pi_ne_zero,show 2*(M:ℝ)+1≠0 by positivity] <;> ring
  rw [he] at h
  simpa only [mul_assoc] using h
end N50

namespace N55
open Finset Nb N5c
open N95 N20 N50
noncomputable def d130 (M:ℕ):ℝ:=
  (2/((2*M+1:ℕ):ℝ))*Real.cot (d16e M 1)*d172 M 0
noncomputable def d3c0 (M:ℕ):ℝ:=
  ∑K∈Ico 1 M,d23a ((2*M+1:ℕ):ℝ) ((2*K+1:ℕ):ℝ)*
    d17a M K/((2*K+1:ℕ):ℝ)^2
theorem d173 (M:ℕ):d172 M 0=d212 M:=by
  unfold d172 d212
  simp only [Nat.mul_zero,Nat.zero_add,Nat.one_mul]
  push_cast
  rfl
theorem d131 (M:ℕ) (hM:1≤ M):
    (((2*M+1:ℕ):ℝ)/Real.pi^2)*Real.log (((M/2:ℕ):ℝ)+1)≤ d130 M:=by
  unfold d130
  rw [d173]
  simpa only [d16e,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,mul_one]
    using d13b M hM
theorem d8 (M:ℕ) (hp:(2*M+1).Prime):
    (Nc6.S (2*M+1):ℝ)=d130 M+
      ∑K∈Ico 1 M,(2/((2*M+1:ℕ):ℝ))*
        Real.cot (d16e M (2*K+1))*d172 M K:=by
  have hM:1≤ M:=by have h:=hp.two_le;omega
  let f:ℕ→ℝ:=fun K=> Real.cot (d16e M (2*K+1))*d172 M K
  have h85:(∑K∈range M,f K)=f 0+∑K∈Ico 1 M,f K:=by
    have h:=sum_range_add_sum_Ico f hM
    simpa only [sum_range_one] using h.symm
  rw [da M hp]
  change (2/((2*M+1:ℕ):ℝ))*(∑K∈range M,f K)=_
  rw [h85,mul_add,mul_sum]
  dsimp [f,d130]
  ring
theorem S_ge_first_plus_full_weight (M:ℕ) (hp:(2*M+1).Prime):
    d130 M+(4*((2*M+1:ℕ):ℝ)/Real.pi)*d3c0 M≤
      (Nc6.S (2*M+1):ℝ):=by
  have hP:0<((2*M+1:ℕ):ℝ):=by positivity
  have h79:∀K∈Ico 1 M,
      (4*((2*M+1:ℕ):ℝ)/Real.pi)*
        (d23a ((2*M+1:ℕ):ℝ) ((2*K+1:ℕ):ℝ)*d17a M K/((2*K+1:ℕ):ℝ)^2)≤
      (2/((2*M+1:ℕ):ℝ))*Real.cot (d16e M (2*K+1))*d172 M K:=by
    intro K hK
    have hKM:K< M:=(mem_Ico.mp hK).2
    have hk:0<((2*K+1:ℕ):ℝ):=by positivity
    have hkP:((2*K+1:ℕ):ℝ)<((2*M+1:ℕ):ℝ):=by exact_mod_cast (show 2*K+1<2*M+1 by omega)
    have h9:d16e M (2*K+1)=Real.pi*((2*K+1:ℕ):ℝ)/(2*((2*M+1:ℕ):ℝ)):=by
      simp only [d16e,Nat.cast_mul,Nat.cast_ofNat]
    have ha:=d23c _ _ hP hk hkP.le
    have hCot:0≤ Real.cot (d16e M (2*K+1)):=by
      rw [h9]
      exact d7f _ ha.1 ha.2
    have hRec:=d17c M K hKM
    have hMul:=mul_le_mul_of_nonneg_left hRec
      (mul_nonneg (by positivity:0≤2/((2*M+1:ℕ):ℝ)) hCot)
    have he:(4*((2*M+1:ℕ):ℝ)/Real.pi)*
        (d23a ((2*M+1:ℕ):ℝ) ((2*K+1:ℕ):ℝ)*d17a M K/((2*K+1:ℕ):ℝ)^2)=
        ((2/((2*M+1:ℕ):ℝ))*Real.cot (d16e M (2*K+1)))*
          ((((2*M+1:ℕ):ℝ)/((2*K+1:ℕ):ℝ))*d17a M K):=by
      unfold d23a
      rw [h9]
      field_simp [ne_of_gt hP,ne_of_gt hk,Real.pi_ne_zero] <;> ring
    rw [he]
    simpa only [mul_assoc] using hMul
  rw [d8 M hp]
  apply add_le_add le_rfl
  unfold d3c0
  rw [mul_sum]
  exact sum_le_sum h79
end N55

namespace N6d
end N6d

namespace N6c
end N6c

namespace N6f
open Finset
open scoped BigOperators
open N6c
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
lemma d1d0 (ψ:AddChar F ℂ) (hψ:ψ≠1) (A:F):
    (∑a:F,ψ (a*A))=if A=0 then (Fintype.card F:ℂ) else 0:= by
  classical
  by_cases hA:A=0
  · simp [hA]
  · have hs:ψ.mulShift A≠0:= by
      change ψ.mulShift A≠1
      intro h
      exact hψ ((AddChar.mulShift_unit_eq_one_iff ψ (isUnit_iff_ne_zero.mpr hA)).mp h)
    have hz:=AddChar.sum_eq_ite (ψ.mulShift A)
    rw [if_neg hs] at hz
    rw [if_neg hA]
    simpa only [AddChar.mulShift_apply,mul_comm] using hz
end N6f

namespace N6b
end N6b

namespace N71
end N71

namespace N72
end N72

namespace N70
end N70

namespace N7c
open Finset N6f
variable {F:Type*} [CommRing F] [Fintype F] [DecidableEq F]
def d1d8 (ψ:AddChar F ℂ) (J:Finset F) (s:F):ℂ:=
  ∑y∈J,ψ (s*y)
theorem d1dc (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive)
    (J:Finset F) (q:F):
    (∑s:F,d1d8 ψ J s*ψ (-s*q))=
      (Fintype.card F:ℂ)*(if q∈J then (1:ℂ) else 0):=by
  classical
  unfold d1d8
  simp only [sum_mul]
  calc
    _=∑y∈J,∑s:F,ψ (s*y)*ψ (-s*q):=sum_comm
    _=∑y∈J,∑s:F,ψ (s*(y-q)):=by
      apply sum_congr rfl
      intro y hy
      apply sum_congr rfl
      intro s hs
      rw [←AddChar.map_add_eq_mul]
      congr 1
      ring
    _=∑y∈J,if y-q=0 then (Fintype.card F:ℂ) else 0:=by
      simp_rw [AddChar.sum_mulShift _ hψ,Nat.cast_ite,Nat.cast_zero]
    _=(Fintype.card F:ℂ)*(if q∈J then (1:ℂ) else 0):=by
      simp [sub_eq_zero]
lemma d20c (z:ℂ) (E:ℝ) (hE:0≤ E) (hz:‖z‖≤ E):
    ‖z/(E:ℂ)‖≤1:=by
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hE]
  by_cases h0:E=0
  · simp [h0]
  · exact (div_le_one (lt_of_le_of_ne hE (Ne.symm h0))).mpr hz
lemma d2ba (z:ℂ) (E:ℝ) (hE:0≤ E) (hz:‖z‖≤ E):
    (E:ℂ)*(z/(E:ℂ))=z:=by
  by_cases h0:E=0
  · have hz0:z=0:=norm_eq_zero.mp (le_antisymm (h0 ▸ hz) (norm_nonneg _))
    simp [h0,hz0]
  · have hEC:(E:ℂ)≠0:=by exact_mod_cast h0
    field_simp [hEC]
variable {A B:Type*} [Fintype A] [Fintype B]
def d1de (K:A→B→ℂ) (alpha:A→ℂ) (beta:B→ℂ):ℂ:=
  ∑x,∑y,alpha x*beta y*K x y
def d8a (K:A→B→ℂ) (alpha:A→ℂ) (beta:B→ℂ)
    (v:B→F) (J:A→Finset F):ℂ:=
  ∑x,∑y,if v y∈J x then alpha x*beta y*K x y else 0
theorem d8b (K:A→B→ℂ) (alpha:A→ℂ) (beta:B→ℂ)
    (v:B→F) (J:A→Finset F) (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive):
    (∑s:F,d1de K (fun x=> alpha x*d1d8 ψ (J x) s)
      (fun y=> beta y*ψ (-s*v y)))=
        (Fintype.card F:ℂ)*d8a K alpha beta v J:=by
  classical
  unfold d1de
  calc
    _=∑x:A,∑s:F,∑y:B,(alpha x*d1d8 ψ (J x) s)*
        (beta y*ψ (-s*v y))*K x y:=sum_comm
    _=∑x:A,∑y:B,∑s:F,(alpha x*d1d8 ψ (J x) s)*
        (beta y*ψ (-s*v y))*K x y:=by
      apply sum_congr rfl
      intro x hx
      exact sum_comm
    _=∑x:A,∑y:B,(alpha x*beta y*K x y)*
        (∑s:F,d1d8 ψ (J x) s*ψ (-s*v y)):=by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      rw [mul_sum]
      apply sum_congr rfl
      intro s hs
      ring
    _=∑x:A,∑y:B,(alpha x*beta y*K x y)*
        ((Fintype.card F:ℂ)*(if v y∈J x then (1:ℂ) else 0)):=by
      simp_rw [d1dc ψ hψ]
    _=(Fintype.card F:ℂ)*d8a K alpha beta v J:=by
      simp only [d8a,mul_sum]
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      split_ifs <;> ring
end N7c

namespace N41
end N41

namespace N48
open Finset
def d300 {X G:Type*} [DecidableEq G] (S:Finset X) (g:X→G):ℕ:=
  ∑x∈S,∑y∈S,if g x=g y then 1 else 0
lemma d114 {X G:Type*} [DecidableEq G] (S:Finset X) (g:X→G) (z:G):
    (S.filter (fun x=> g x=z)).card=∑x∈S,if g x=z then 1 else 0:=by
  rw [card_eq_sum_ones,sum_filter]
lemma d19e {X G:Type*} [DecidableEq G] (S:Finset X) (g:X→G)
    (x:X) (hx:x∈S) (y:X) (hy:y∈S):
    (∑z∈S.image g,(if g x=z then 1 else 0)*(if g y=z then 1 else 0):ℕ)=
      if g x=g y then 1 else 0:=by
  rw [sum_eq_single (g x)]
  · by_cases h:g x=g y
    · simp [h]
    · simp [h,Ne.symm h]
  · intro z hz hzx
    simp [Ne.symm hzx]
  · intro hn
    exact (hn (mem_image_of_mem g hx)).elim
theorem d302 {X G:Type*} [DecidableEq G] (S:Finset X) (g:X→G):
    (∑z∈S.image g,((S.filter (fun x=> g x=z)).card)^2)=d300 S g:=by
  unfold d300
  calc
    (∑z∈S.image g,((S.filter (fun x=> g x=z)).card)^2)=
        ∑z∈S.image g,∑x∈S,∑y∈S,(if g x=z then 1 else 0)*(if g y=z then 1 else 0):=by
      apply sum_congr rfl
      intro z hz
      rw [d114,pow_two,sum_mul_sum]
    _=∑x∈S,∑y∈S,∑z∈S.image g,(if g x=z then 1 else 0)*(if g y=z then 1 else 0):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]
    _=∑x∈S,∑y∈S,if g x=g y then 1 else 0:=by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      exact d19e S g x hx y hy
theorem d301 {X G:Type*} [DecidableEq G] (S:Finset X) (g:X→G):
    (S.card:ℝ)^2≤((S.image g).card:ℝ)*(d300 S g:ℝ):=by
  have h:=sum_mul_sq_le_sq_mul_sq (S.image g) (fun _=>(1:ℝ))
    (fun z=>((S.filter (fun x=> g x=z)).card:ℝ))
  have hsum:(∑z∈S.image g,((S.filter (fun x=> g x=z)).card:ℝ))=(S.card:ℝ):=by
    exact_mod_cast (card_eq_sum_card_image g S).symm
  have hsq:(∑z∈S.image g,((S.filter (fun x=> g x=z)).card:ℝ)^2)=(d300 S g:ℝ):=by
    exact_mod_cast d302 S g
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hsum,hsq] using h
theorem d303 {X G H:Type*} [DecidableEq G] [DecidableEq H]
    (S:Finset X) (g:X→G) (r:X→H) (hrel:∀x∈S,∀y∈S,g x=g y → r x=r y):
    d300 S g≤ d300 S r:=by
  unfold d300
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro y hy
  by_cases h:g x=g y
  · simpa only [if_pos h,if_pos (hrel x hx y hy h)] using (le_refl (1:ℕ))
  · simpa only [if_neg h] using (Nat.zero_le (if r x=r y then 1 else 0))
end N48

namespace N10
open Finset
open scoped BigOperators
open N6f N48
variable {F X:Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def d3c7 (S:Finset X) (v:X→F) (w:X→ℂ)
    (ψ:AddChar F ℂ) (a:F):ℂ:= ∑x∈S,w x*ψ (a*v x)
lemma d209 (z:ℂ):
    ((‖z‖^2:ℝ):ℂ)=z*((starRingEnd ℂ) z):=by
  rw [RCLike.mul_conj]
  push_cast
  rfl
lemma d255 (ψ:AddChar F ℂ) (a u v:F):
    ψ (a*u)*((starRingEnd ℂ) (ψ (a*v)))=ψ (a*(u-v)):=by
  rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul]
  congr 1
  ring
theorem d3cc (S:Finset X) (v:X→F) (w:X→ℂ)
    (ψ:AddChar F ℂ) (a:F):
    ((‖d3c7 S v w ψ a‖^2:ℝ):ℂ)=
      ∑x∈S,∑y∈S,(w x*((starRingEnd ℂ) (w y)))*ψ (a*(v x-v y)):=by
  rw [d209]
  simp only [d3c7,map_sum,sum_mul_sum]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [map_mul (starRingEnd ℂ) (w y) (ψ (a*v y))]
  calc
    (w x*ψ (a*v x))*(((starRingEnd ℂ) (w y))*((starRingEnd ℂ) (ψ (a*v y))))=
        (w x*((starRingEnd ℂ) (w y)))*(ψ (a*v x)*((starRingEnd ℂ) (ψ (a*v y)))):=by ring
    _=(w x*((starRingEnd ℂ) (w y)))*ψ (a*(v x-v y)):=by rw [d255]
theorem d3cb (S:Finset X) (v:X→F) (w:X→ℂ)
    (ψ:AddChar F ℂ) (hψ:ψ≠1):
    (∑a:F,((‖d3c7 S v w ψ a‖^2:ℝ):ℂ))=
      (Fintype.card F:ℂ)*∑x∈S,∑y∈S,
        if v x=v y then w x*((starRingEnd ℂ) (w y)) else 0:=by
  classical
  simp_rw [d3cc]
  calc
    (∑a:F,∑x∈S,∑y∈S,(w x*((starRingEnd ℂ) (w y)))*ψ (a*(v x-v y)))=
        ∑x∈S,∑y∈S,∑a:F,(w x*((starRingEnd ℂ) (w y)))*ψ (a*(v x-v y)):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]
    _=∑x∈S,∑y∈S,(Fintype.card F:ℂ)*
        (if v x=v y then w x*((starRingEnd ℂ) (w y)) else 0):=by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      rw [←mul_sum,d1d0 ψ hψ]
      by_cases h:v x=v y
      · simp [h,mul_comm]
      · simp [sub_ne_zero.mpr h,h]
    _=(Fintype.card F:ℂ)*∑x∈S,∑y∈S,
        if v x=v y then w x*((starRingEnd ℂ) (w y)) else 0:=by
      simp only [mul_sum]
lemma d3bd (wx wy:ℂ) (hx:‖wx‖≤1) (hy:‖wy‖≤1):
    (wx*((starRingEnd ℂ) wy)).re≤1:=by
  calc
    (wx*((starRingEnd ℂ) wy)).re≤‖wx*((starRingEnd ℂ) wy)‖:=Complex.re_le_norm _
    _=‖wx‖*‖wy‖:=by rw [norm_mul,RCLike.norm_conj]
    _≤1*1:=mul_le_mul hx hy (norm_nonneg _) (by norm_num)
    _=1:=by ring
theorem d3ca (S:Finset X) (v:X→F) (w:X→ℂ)
    (ψ:AddChar F ℂ) (hψ:ψ≠1) (hw:∀x∈S,‖w x‖≤1):
    (∑a:F,‖d3c7 S v w ψ a‖^2)≤
      (Fintype.card F:ℝ)*(d300 S v:ℝ):=by
  classical
  have he:=congrArg Complex.re (d3cb S v w ψ hψ)
  have hreal:(∑a:F,‖d3c7 S v w ψ a‖^2)=
      (Fintype.card F:ℝ)*∑x∈S,∑y∈S,
        if v x=v y then (w x*((starRingEnd ℂ) (w y))).re else 0:=by
    simpa only [Complex.re_sum,Complex.ofReal_re,Complex.mul_re,
      Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
      apply_ite,Complex.zero_re] using he
  rw [hreal]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  simp only [d300,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  apply sum_le_sum
  intro x hx
  apply sum_le_sum
  intro y hy
  by_cases h:v x=v y
  · simp only [if_pos h]
    exact d3bd (w x) (w y) (hw x hx) (hw y hy)
  · simp only [if_neg h]
    exact le_refl _
end N10

namespace N67
open Finset N7c N10
variable {F:Type*} [CommRing F] [Fintype F] [DecidableEq F]
theorem d1a1 (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive)
    (E:Finset F):
    (∑s:F,((‖d1d8 ψ E s‖^2:ℝ):ℂ))=
      (Fintype.card F:ℂ)*(E.card:ℂ):=by
  classical
  have hpair:∀s x y:F,ψ (s*x)*((starRingEnd ℂ) (ψ (s*y)))=ψ (s*(x-y)):=by
    intro s x y
    rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul]
    congr 1
    ring
  calc
    _=∑s:F,d1d8 ψ E s*((starRingEnd ℂ) (d1d8 ψ E s)):=by
      simp_rw [d209]
    _=∑s:F,∑x∈E,∑y∈E,ψ (s*x)*((starRingEnd ℂ) (ψ (s*y))):=by
      simp only [d1d8,map_sum,sum_mul_sum]
    _=∑x∈E,∑y∈E,∑s:F,ψ (s*(x-y)):=by
      simp_rw [hpair]
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      exact sum_comm
    _=∑x∈E,∑y∈E,if x-y=0 then (Fintype.card F:ℂ) else 0:=by
      simp_rw [AddChar.sum_mulShift _ hψ,Nat.cast_ite,Nat.cast_zero]
    _=(Fintype.card F:ℂ)*(E.card:ℂ):=by
      simp [sub_eq_zero,mul_comm]
theorem d1a0 (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive) (E:Finset F):
    (∑s:F,‖d1d8 ψ E s‖^2)=(Fintype.card F:ℝ)*(E.card:ℝ):=by
  have h:=congrArg Complex.re (d1a1 ψ hψ E)
  simpa only [Complex.re_sum,Complex.ofReal_re,Complex.mul_re,Complex.natCast_re,
    Complex.natCast_im,zero_mul,sub_zero] using h
lemma d1db (ψ:AddChar F ℂ) (E:Finset F) (s:F):
    ‖d1d8 ψ E (-s)‖=‖d1d8 ψ E s‖:=by
  have he:d1d8 ψ E (-s)=(starRingEnd ℂ) (d1d8 ψ E s):=by
    simp only [d1d8,map_sum]
    apply sum_congr rfl
    intro x hx
    simpa only [neg_mul] using AddChar.map_neg_eq_conj ψ (s*x)
  rw [he,RCLike.norm_conj]
theorem d154 (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive)
    (E W:Finset F):
    (∑s:F,‖d1d8 ψ E s‖*‖d1d8 ψ W s‖)^2≤
      (Fintype.card F:ℝ)^2*(E.card:ℝ)*(W.card:ℝ):=by
  have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset F)
    (fun s=>‖d1d8 ψ E s‖) (fun s=>‖d1d8 ψ W s‖)
  rw [d1a0 ψ hψ E,d1a0 ψ hψ W] at h
  calc
    _≤((Fintype.card F:ℝ)*(E.card:ℝ))*((Fintype.card F:ℝ)*(W.card:ℝ)):=h
    _=(Fintype.card F:ℝ)^2*(E.card:ℝ)*(W.card:ℝ):=by ring
theorem d153 (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive)
    (E W:Finset F):
    (∑s:F,‖d1d8 ψ E s‖*‖d1d8 ψ W s‖)≤
      (Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ)):=by
  have hprod:0≤(E.card:ℝ)*(W.card:ℝ):=by positivity
  have hL:0≤∑s:F,‖d1d8 ψ E s‖*‖d1d8 ψ W s‖:=
    sum_nonneg (fun s hs=> mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hR:0≤(Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ)):=by positivity
  apply (pow_le_pow_iff_left₀ hL hR (by decide:(2:ℕ)≠0)).mp
  rw [mul_pow,Real.sq_sqrt hprod]
  calc
    _≤(Fintype.card F:ℝ)^2*(E.card:ℝ)*(W.card:ℝ):=d154 ψ hψ E W
    _=(Fintype.card F:ℝ)^2*((E.card:ℝ)*(W.card:ℝ)):=by ring
end N67

namespace Ndf
open Finset N7c N67
variable {F A:Type*} [CommRing F] [Fintype F] [DecidableEq F]
def d2e4 (X:Finset A) (v:A→F) (ψ:AddChar F ℂ) (s:F):ℂ:=
  ∑x∈X,ψ (s*v x)
def d33a (X:Finset A) (v:A→F) (E W:Finset F):ℂ:=
  ∑x∈X,∑w∈W,if v x+w∈E then (1:ℂ) else 0
noncomputable def d33c (X:Finset A) (v:A→F) (E W:Finset F):ℝ:=
  ∑x∈X,∑w∈W,if v x+w∈E then (1:ℝ) else 0
lemma d33b (X:Finset A) (v:A→F) (E W:Finset F):
    (d33a X v E W).re=d33c X v E W:=by
  simp only [d33a,d33c,Complex.re_sum,apply_ite,
    Complex.one_re,Complex.zero_re]
theorem d33f (X:Finset A) (v:A→F) (E W:Finset F)
    (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive):
    (∑s:F,d1d8 ψ E s*d1d8 ψ W (-s)*d2e4 X v ψ (-s))=
      (Fintype.card F:ℂ)*d33a X v E W:=by
  classical
  change (∑s:F,d1d8 ψ E s*(∑w∈W,ψ ((-s)*w))*(∑x∈X,ψ ((-s)*v x)))=_
  simp only [mul_sum,sum_mul]
  calc
    _=∑s:F,∑w∈W,∑x∈X,(d1d8 ψ E s*ψ ((-s)*w))*ψ ((-s)*v x):=by
      apply sum_congr rfl
      intro s hs
      exact sum_comm
    _=∑w∈W,∑s:F,∑x∈X,(d1d8 ψ E s*ψ ((-s)*w))*ψ ((-s)*v x):=sum_comm
    _=∑w∈W,∑x∈X,∑s:F,(d1d8 ψ E s*ψ ((-s)*w))*ψ ((-s)*v x):=by
      apply sum_congr rfl
      intro w hw
      exact sum_comm
    _=∑w∈W,∑x∈X,∑s:F,d1d8 ψ E s*ψ (-s*(v x+w)):=by
      apply sum_congr rfl
      intro w hw
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro s hs
      rw [mul_assoc,←AddChar.map_add_eq_mul]
      congr 2
      ring
    _=∑w∈W,∑x∈X,(Fintype.card F:ℂ)*(if v x+w∈E then (1:ℂ) else 0):=by
      simp_rw [d1dc ψ hψ]
    _=(Fintype.card F:ℂ)*d33a X v E W:=by
      rw [sum_comm]
      simp only [d33a,mul_sum]
end Ndf

namespace Ne0
open Finset Ndf
variable {F A:Type*} [CommRing F] [Fintype F] [DecidableEq F]
theorem d267 (X:Finset A) (v:A→F) (I E W:Finset F)
    (hcover:∀i∈I,∀w∈W,i+w∈E):
    (W.card:ℝ)*((X.filter (fun x=> v x∈I)).card:ℝ)≤ d33c X v E W:=by
  classical
  have hcard:((X.filter (fun x=> v x∈I)).card:ℝ)=
      ∑x∈X,if v x∈I then (1:ℝ) else 0:=by
    simp only [card_eq_sum_ones,sum_filter,Nat.cast_sum,Nat.cast_ite,
      Nat.cast_one,Nat.cast_zero]
  rw [hcard,mul_sum]
  apply sum_le_sum
  intro x hx
  by_cases hi:v x∈I
  · simp only [if_pos hi,mul_one]
    calc
      (W.card:ℝ)=∑w∈W,(1:ℝ):=by simp
      _≤∑w∈W,if v x+w∈E then (1:ℝ) else 0:=by
        apply sum_le_sum
        intro w hw
        simp only [if_pos (hcover (v x) hi w hw),le_refl]
  · simp only [if_neg hi,mul_zero]
    apply sum_nonneg
    intro w hw
    split_ifs <;> norm_num
end Ne0

namespace N2c
open Finset Ndf Ne0
def d8f (P M:ℕ):Finset (ZMod P):=
  (range M).image (fun j:ℕ=>(j:ZMod P))
lemma d99 (P W:ℕ) (hW:0< W):(d8f P W).Nonempty:=by
  exact ⟨0,mem_image.mpr ⟨0,mem_range.mpr hW,by simp⟩⟩
lemma d91 (P M:ℕ) [NeZero P] (hM:M≤ P):
    (d8f P M).card=M:=by
  classical
  rw [d8f,card_image_of_injOn,card_range]
  intro i hi j hj he
  have hiP:i< P:=(mem_range.mp hi).trans_le hM
  have hjP:j< P:=(mem_range.mp hj).trans_le hM
  have hv:=congrArg ZMod.val he
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hiP,Nat.mod_eq_of_lt hjP] using hv
lemma d90 (P K W:ℕ) (i w:ZMod P)
    (hi:i∈d8f P K) (hw:w∈d8f P W):
    i+w∈d8f P (K+W):=by
  obtain ⟨a,ha,heA⟩:=mem_image.mp hi
  obtain ⟨b,hb,heB⟩:=mem_image.mp hw
  refine mem_image.mpr ⟨a+b,mem_range.mpr (Nat.add_lt_add (mem_range.mp ha) (mem_range.mp hb)),?_⟩
  rw [Nat.cast_add,heA,heB]
variable {A:Type*}
end N2c

namespace N26
open Finset N2c Ndf
lemma d98 (P K:ℕ) [NeZero P] (hK:K≤ P) (x:ZMod P):
    x∈d8f P K ↔ x.val< K:=by
  constructor
  · intro h
    obtain ⟨i,hi,he⟩:=mem_image.mp h
    have hiK:i< K:=mem_range.mp hi
    have hiP:i< P:=hiK.trans_le hK
    have hv:=congrArg ZMod.val he
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hiP] at hv
    omega
  · intro h
    exact mem_image.mpr ⟨x.val,mem_range.mpr h,ZMod.natCast_zmod_val x⟩
lemma d9a (P K:ℕ) [NeZero P] (hK:K≤ P) (x:ZMod P):
    ¬x∈d8f P K ↔ x-(K:ZMod P)∈d8f P (P-K):=by
  constructor
  · intro hnot
    have hval:K≤ x.val:=by
      have hn:¬x.val< K:=fun h=> hnot ((d98 P K hK x).mpr h)
      omega
    have hxP:x.val< P:=ZMod.val_lt x
    refine mem_image.mpr ⟨x.val-K,mem_range.mpr (by omega),?_⟩
    rw [Nat.cast_sub hval,ZMod.natCast_zmod_val]
  · intro h
    obtain ⟨j,hj,he⟩:=mem_image.mp h
    have hjK:j< P-K:=mem_range.mp hj
    have hKj:K+j< P:=by omega
    have he':((K+j:ℕ):ZMod P)=x:=by rw [Nat.cast_add,he];ring
    have hv:=congrArg ZMod.val he'
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hKj] at hv
    intro hx
    have hl:=(d98 P K hK x).mp hx
    omega
lemma d2e6 {F A:Type*} [CommRing F] [Fintype F]
    (X:Finset A) (v:A→F) (ψ:AddChar F ℂ) (a s:F):
    ‖d2e4 X (fun x=> v x-a) ψ s‖=‖d2e4 X v ψ s‖:=by
  have he:d2e4 X (fun x=> v x-a) ψ s=
      ψ (-s*a)*d2e4 X v ψ s:=by
    unfold d2e4
    rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [←AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [he,norm_mul,AddChar.norm_apply,one_mul]
theorem d62 {A:Type*} (P K:ℕ) [NeZero P] (hK:K≤ P)
    (X:Finset A) (v:A→ZMod P):
    ((X.filter (fun x=> v x∈d8f P K)).card:ℝ)+
      ((X.filter (fun x=> v x-(K:ZMod P)∈d8f P (P-K))).card:ℝ)=
        (X.card:ℝ):=by
  classical
  simp only [card_eq_sum_ones,sum_filter,Nat.cast_sum,Nat.cast_ite,
    Nat.cast_one,Nat.cast_zero,←sum_add_distrib]
  apply sum_congr rfl
  intro x hx
  by_cases hi:v x∈d8f P K
  · have hn:¬v x-(K:ZMod P)∈d8f P (P-K):=by
      intro h
      exact ((d9a P K hK (v x)).mpr h) hi
    simp [hi,hn]
  · have hc:v x-(K:ZMod P)∈d8f P (P-K):=
      (d9a P K hK (v x)).mp hi
    simp [hi,hc]
end N26

namespace N5e
open Finset Set N26 N2c
noncomputable def d174 (k:ℕ) (x:ZMod k):ℝ:=
  if x=0 then 0 else if x.val≤ k/2 then 1 else -1
theorem d178 (k:ℕ) [NeZero k] (hk:Odd k) (x:ZMod k):
    d174 k (-x)= -d174 k x:=by
  by_cases hx:x=0
  · simp [d174,hx]
  · letI:NeZero x:=⟨hx⟩
    have hn:(-x:ZMod k)≠0:=neg_ne_zero.mpr hx
    have hv:=ZMod.val_lt x
    have hz:0< x.val:=ZMod.val_pos.mpr hx
    have hp:=Nat.odd_iff.mp hk
    have hneg:(-x).val=k-x.val:=ZMod.val_neg_of_ne_zero x
    by_cases hs:x.val≤ k/2
    · have hns:¬k-x.val≤ k/2:=by omega
      simp only [d174,if_neg hx,if_neg hn,hneg,if_pos hs,if_neg hns]
    · have hns:k-x.val≤ k/2:=by omega
      simp only [d174,if_neg hx,if_neg hn,hneg,if_neg hs,if_pos hns,neg_neg]
theorem d176 (k:ℕ) [NeZero k] (x:ZMod k) (hx:x≠0):
    d174 k x=2*(if x∈d8f k (k/2) then (1:ℝ) else 0)-1+
      2*(if x.val=k/2 then (1:ℝ) else 0):=by
  simp only [d98 k (k/2) (Nat.div_le_self _ _)]
  unfold d174
  rw [if_neg hx]
  by_cases hlt:x.val< k/2
  · have hle:x.val≤ k/2:=hlt.le
    have hne:x.val≠k/2:=ne_of_lt hlt
    simp only [if_pos hlt,if_pos hle,if_neg hne]
    norm_num
  · by_cases he:x.val=k/2
    · have hle:x.val≤ k/2:=he.le
      simp only [if_neg hlt,if_pos he,if_pos hle]
      norm_num
    · have hn:¬x.val≤ k/2:=by omega
      simp only [if_neg hlt,if_neg he,if_neg hn]
      norm_num
theorem d179 {A:Type*} (k:ℕ) [NeZero k]
    (X:Finset A) (v:A→ZMod k) (hnz:∀x∈X,v x≠0):
    (∑x∈X,d174 k (v x))=
      2*((X.filter (fun x=> v x∈d8f k (k/2))).card:ℝ)-
        (X.card:ℝ)+2*((X.filter (fun x=>(v x).val=k/2)).card:ℝ):=by
  classical
  have h1:((X.filter (fun x=> v x∈d8f k (k/2))).card:ℝ)=
      ∑x∈X,if v x∈d8f k (k/2) then (1:ℝ) else 0:=by
    simp only [card_eq_sum_ones,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have h2:((X.filter (fun x=>(v x).val=k/2)).card:ℝ)=
      ∑x∈X,if (v x).val=k/2 then (1:ℝ) else 0:=by
    simp only [card_eq_sum_ones,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rw [h1,h2]
  calc
    _=∑x∈X,(2*(if v x∈d8f k (k/2) then (1:ℝ) else 0)-1+
        2*(if (v x).val=k/2 then (1:ℝ) else 0)):=
      sum_congr rfl (fun x hx=> d176 k (v x) (hnz x hx))
    _=_:=by
      simp only [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
theorem d2f {A:Type*} (k:ℕ) [NeZero k]
    (X:Finset A) (v:A→ZMod k) (hi:Set.InjOn v X):
    (X.filter (fun x=>(v x).val=k/2)).card≤1:=by
  classical
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hxX,hxv⟩:=mem_filter.mp hx
  obtain ⟨hyX,hyv⟩:=mem_filter.mp hy
  exact hi hxX hyX (ZMod.val_injective k (hxv.trans hyv.symm))
end N5e

namespace N92
open Finset Ne1
theorem d36b (K:ℕ) (f:ℕ→ℝ) (h0:f 0=0)
    (hr:∀j∈Ico 1 (K+1),f (2*K+1-j)=f j):
    (∑j∈range (2*K+1),f j)=2*(∑j∈Ico 1 (K+1),f j):=by
  have hA:=sum_range_add_sum_Ico f (show 1≤ K+1 by omega)
  simp only [sum_range_one,h0,zero_add] at hA
  have hB:=sum_range_add_sum_Ico f (show K+1≤2*K+1 by omega)
  have hC:=sum_Ico_reflect f 1 (m:=K+1) (n:=2*K+1) (by omega)
  have he1:2*K+1+1-(K+1)=K+1:=by omega
  have he2:2*K+1+1-1=2*K+1:=by omega
  rw [he1,he2] at hC
  have hD:(∑j∈Ico 1 (K+1),f (2*K+1-j))=∑j∈Ico 1 (K+1),f j:=sum_congr rfl hr
  linarith only [hA,hB,hC,hD]
theorem d361 (K:ℕ) (f:ZMod (2*K+1)→ℝ) (h0:f 0=0)
    (hr:∀x,f (-x)=f x):
    (∑x:ZMod (2*K+1),f x)=2*(∑j∈Ico 1 (K+1),f (j:ZMod (2*K+1))):=by
  rw [sum_zmod_range]
  apply d36b K (fun j=> f (j:ZMod (2*K+1)))
    (by simpa only [Nat.cast_zero] using h0)
  intro j hj
  have hjk:j≤2*K+1:=by have h:j< K+1:=(mem_Ico.mp hj).2;omega
  rw [Nat.cast_sub hjk,ZMod.natCast_self,zero_sub,hr]
theorem d3ce {R:Type*} [CommRing R] [Fintype R] [DecidableEq R]
    (U:Rˣ) (f g:R→ℝ):
    (∑x:R,f ((U:R)*x)*g x)=∑x:R,f x*g ((↑(U⁻¹):R)*x):=by
  classical
  calc
    _=∑x:R,(fun y:R=> f y*g ((↑(U⁻¹):R)*y)) (U.mulLeft x):=by
      apply sum_congr rfl
      intro x hx
      change f ((U:R)*x)*g x=f ((U:R)*x)*g ((↑(U⁻¹):R)*((U:R)*x))
      rw [U.inv_mul_cancel_left]
    _=_:=Equiv.sum_comp U.mulLeft (fun y:R=> f y*g ((↑(U⁻¹):R)*y))
theorem d22a (K:ℕ) (U:(ZMod (2*K+1))ˣ)
    (f g:ZMod (2*K+1)→ℝ) (hf:∀x,f (-x)= -f x) (hg:∀x,g (-x)= -g x):
    (∑j∈Ico 1 (K+1),f ((U:ZMod (2*K+1))*(j:ZMod (2*K+1)))*g (j:ZMod (2*K+1)))=
      ∑j∈Ico 1 (K+1),f (j:ZMod (2*K+1))*g ((↑(U⁻¹):ZMod (2*K+1))*(j:ZMod (2*K+1))):=by
  have hg0:g 0=0:=by have h:=hg 0;rw [neg_zero] at h;linarith
  have hA:=d361 K (fun x=> f ((U:ZMod (2*K+1))*x)*g x)
    (by rw [mul_zero,hg0,mul_zero])
    (fun x=> by rw [mul_neg,hf,hg,neg_mul_neg])
  have hB:=d361 K (fun x=> f x*g ((↑(U⁻¹):ZMod (2*K+1))*x))
    (by rw [mul_zero,hg0,mul_zero])
    (fun x=> by rw [mul_neg,hf,hg,neg_mul_neg])
  have hP:=d3ce U f g
  linarith only [hA,hB,hP]
end N92

namespace Nea
open Finset N92 N5e N23
open N20
noncomputable def d378 (k:ℕ) (x:ZMod k):ℝ:=
  Real.tan (Real.pi*(x.val:ℝ)/(k:ℝ))
theorem d37b (k N:ℕ) (hk:0< k):
    Real.tan (Real.pi*(N:ℝ)/(k:ℝ))=
      Real.tan (Real.pi*((N%k:ℕ):ℝ)/(k:ℝ)):=by
  have h:=congrArg (fun z:ℝ=> z⁻¹) (d7e N k hk)
  simpa only [Real.cot_inv_eq_tan] using h
theorem d379 (k N:ℕ) [NeZero k]:
    d378 k (N:ZMod k)=Real.tan (Real.pi*(N:ℝ)/(k:ℝ)):=by
  unfold d378
  rw [ZMod.val_natCast]
  exact (d37b k N (Nat.pos_of_ne_zero (NeZero.ne k))).symm
theorem d37a (k:ℕ) [NeZero k] (x:ZMod k):
    d378 k (-x)= -d378 k x:=by
  by_cases hx:x=0
  · simp [d378,hx]
  · letI:NeZero x:=⟨hx⟩
    have hv:=ZMod.val_lt x
    have hneg:(-x).val=k-x.val:=ZMod.val_neg_of_ne_zero x
    have hkR:(k:ℝ)≠0:=by exact_mod_cast (NeZero.ne k)
    have he:Real.pi*((k-x.val:ℕ):ℝ)/(k:ℝ)=
        Real.pi-Real.pi*(x.val:ℝ)/(k:ℝ):=by
      rw [Nat.cast_sub hv.le]
      field_simp [hkR] <;> ring
    unfold d378
    rw [hneg,he,Real.tan_pi_sub]
theorem d177 (K j:ℕ) (hj:j∈Ico 1 (K+1)):
    d174 (2*K+1) (j:ZMod (2*K+1))=1:=by
  have hj0:0< j:=by have h:1≤ j:=(mem_Ico.mp hj).1;omega
  have hjk:j<2*K+1:=by have h:j< K+1:=(mem_Ico.mp hj).2;omega
  have hv:(j:ZMod (2*K+1)).val=j:=ZMod.val_natCast_of_lt hjk
  have hz:(j:ZMod (2*K+1))≠0:=by
    intro h
    have ht:=congrArg ZMod.val h
    rw [hv,ZMod.val_zero] at ht
    omega
  have hhalf:j≤(2*K+1)/2:=by have h:j< K+1:=(mem_Ico.mp hj).2;omega
  simp only [d174,if_neg hz,hv,if_pos hhalf]
theorem d380 (K:ℕ) (U:(ZMod (2*K+1))ˣ):
    (∑j∈Ico 1 (K+1),d378 (2*K+1) ((U:ZMod (2*K+1))*(j:ZMod (2*K+1))))=
      ∑j∈Ico 1 (K+1),d378 (2*K+1) (j:ZMod (2*K+1))*
        d174 (2*K+1) ((↑(U⁻¹):ZMod (2*K+1))*(j:ZMod (2*K+1))):=by
  calc
    _=∑j∈Ico 1 (K+1),d378 (2*K+1) ((U:ZMod (2*K+1))*(j:ZMod (2*K+1)))*
        d174 (2*K+1) (j:ZMod (2*K+1)):=by
      apply sum_congr rfl
      intro j hj
      rw [d177 K j hj,mul_one]
    _=_:=d22a K U (d378 (2*K+1)) (d174 (2*K+1))
      (d37a (2*K+1)) (d178 (2*K+1) ⟨K,by omega⟩)
theorem d37c (K s:ℕ) (hs:s< K):
    d378 (2*K+1) ((K-s:ℕ):ZMod (2*K+1))=
      Real.cot (d16e K (2*s+1)):=by
  have hNat:2*(K-s)+(2*s+1)=2*K+1:=by omega
  have hR:2*((K-s:ℕ):ℝ)+((2*s+1:ℕ):ℝ)=((2*K+1:ℕ):ℝ):=by exact_mod_cast hNat
  have hVal:((K-s:ℕ):ℝ)=(((2*K+1:ℕ):ℝ)-((2*s+1:ℕ):ℝ))/2:=by linarith only [hR]
  have hkR:((2*K+1:ℕ):ℝ)≠0:=by positivity
  have he:Real.pi*((K-s:ℕ):ℝ)/((2*K+1:ℕ):ℝ)=Real.pi/2-d16e K (2*s+1):=by
    rw [hVal]
    simp only [d16e,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [hkR] <;> ring
  rw [d379,he,Real.tan_pi_div_two_sub,Real.tan_inv_eq_cot]
end Nea

namespace Neb
open Finset Nea N92 N5e
open N20 N5c
theorem d37f (M K:ℕ) (u:ZMod (2*K+1))
    (hu:(((2*(2*M+1):ℕ):ZMod (2*K+1)))*u=1):
    d17a M K= -(∑s∈range K,Real.cot (d16e K (2*s+1))*
      d174 (2*K+1) (u*((2*s+1:ℕ):ZMod (2*K+1)))):=by
  have hP:((2*M+1:ℕ):ZMod (2*K+1))*(2*u)=1:=by
    calc
      _=(((2*(2*M+1):ℕ):ZMod (2*K+1)))*u:=by push_cast;ring
      _=1:=hu
  let U:(ZMod (2*K+1))ˣ:=⟨((2*M+1:ℕ):ZMod (2*K+1)),2*u,hP,(mul_comm _ _).trans hP⟩
  have hUv:(U:ZMod (2*K+1))=((2*M+1:ℕ):ZMod (2*K+1)):=rfl
  have hUi:(↑(U⁻¹):ZMod (2*K+1))=2*u:=rfl
  have htan:∀j:ℕ,Real.tan (Real.pi*((2*M+1:ℕ):ℝ)*(j:ℝ)/((2*K+1:ℕ):ℝ))=
      d378 (2*K+1) (((2*M+1:ℕ):ZMod (2*K+1))*(j:ZMod (2*K+1))):=by
    intro j
    rw [←Nat.cast_mul,d379]
    push_cast
    congr 1
    ring
  have h95:=sum_Ico_add'
    (fun j:ℕ=> d378 (2*K+1) (((2*M+1:ℕ):ZMod (2*K+1))*(j:ZMod (2*K+1)))) 0 K 1
  have h8a:=sum_Ico_reflect
    (fun j:ℕ=> d378 (2*K+1) (j:ZMod (2*K+1))*
      d174 (2*K+1) ((2*u)*(j:ZMod (2*K+1)))) 0 (m:=K) (n:=K) (by omega)
  have h65:K+1-K=1:=by omega
  calc
    d17a M K=∑j∈range K,d378 (2*K+1)
        (((2*M+1:ℕ):ZMod (2*K+1))*((j+1:ℕ):ZMod (2*K+1))):=by
      unfold d17a
      apply sum_congr rfl
      intro j hj
      exact htan (j+1)
    _=∑j∈Ico 1 (K+1),d378 (2*K+1)
        (((2*M+1:ℕ):ZMod (2*K+1))*(j:ZMod (2*K+1))):=by
      simpa only [Nat.Ico_zero_eq_range,Nat.zero_add] using h95
    _=∑j∈Ico 1 (K+1),d378 (2*K+1) (j:ZMod (2*K+1))*
        d174 (2*K+1) ((2*u)*(j:ZMod (2*K+1))):=by
      simpa only [hUv,hUi] using d380 K U
    _=∑s∈range K,d378 (2*K+1) ((K-s:ℕ):ZMod (2*K+1))*
        d174 (2*K+1) ((2*u)*((K-s:ℕ):ZMod (2*K+1))):=by
      simpa only [Nat.Ico_zero_eq_range,h65,Nat.sub_zero] using h8a.symm
    _=∑s∈range K,-(Real.cot (d16e K (2*s+1))*
        d174 (2*K+1) (u*((2*s+1:ℕ):ZMod (2*K+1)))):=by
      apply sum_congr rfl
      intro s hs
      have hsK:s< K:=mem_range.mp hs
      have hNat:2*(K-s)+(2*s+1)=2*K+1:=by omega
      have h24:(2:ZMod (2*K+1))*((K-s:ℕ):ZMod (2*K+1))+
          ((2*s+1:ℕ):ZMod (2*K+1))=0:=by
        have h:=congrArg (fun n:ℕ=>(n:ZMod (2*K+1))) hNat
        rw [ZMod.natCast_self] at h
        simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using h
      have h2j:(2:ZMod (2*K+1))*((K-s:ℕ):ZMod (2*K+1))=
          -((2*s+1:ℕ):ZMod (2*K+1)):=by linear_combination h24
      have hp:(2*u)*((K-s:ℕ):ZMod (2*K+1))=
          -(u*((2*s+1:ℕ):ZMod (2*K+1))):=by
        calc
          _=u*((2:ZMod (2*K+1))*((K-s:ℕ):ZMod (2*K+1))):=by ring
          _=_:=by rw [h2j,mul_neg]
      rw [d37c K s hsK,hp,d178 (2*K+1) ⟨K,by omega⟩,mul_neg]
    _=_:=sum_neg_distrib (fun s=> Real.cot (d16e K (2*s+1))*
      d174 (2*K+1) (u*((2*s+1:ℕ):ZMod (2*K+1))))
end Neb

namespace N6e
open N5e Nf3 N4c
theorem d1bd (P K n v:ℕ) (u:ZMod (2*K+1))
    (hn0:0< n) (hnk:n<2*K+1) (hkP:2*K+1< P)
    (hu:(((2*P:ℕ):ZMod (2*K+1)))*u=1)
    (hv:((2*K+1:ℕ):ZMod (2*P))*(v:ZMod (2*P))=1):
    (wave (d1a4 P) ((n*v:ℕ):ZMod (2*P))).re=
      -d174 (2*K+1) (u*(n:ZMod (2*K+1))):=by
  have hP0:0< P:=by omega
  letI:NeZero (2*P):=⟨by omega⟩
  let w:ℕ:=(n*v)%(2*P)
  let j:ℕ:=((2*K+1)*w)/(2*P)
  have hwlt:w<2*P:=Nat.mod_lt _ (by omega)
  have hW:(w:ZMod (2*P))=((n*v:ℕ):ZMod (2*P)):=by
    dsimp [w]
    simp only [ZMod.natCast_mod]
  have hkw:(((2*K+1)*w:ℕ):ZMod (2*P))=(n:ZMod (2*P)):=by
    rw [Nat.cast_mul,hW,Nat.cast_mul]
    calc
      _=(n:ZMod (2*P))*(((2*K+1:ℕ):ZMod (2*P))*(v:ZMod (2*P))):=by ring
      _=n:=by rw [hv,mul_one]
  have hmod:((2*K+1)*w)%(2*P)=n:=by
    have h:=congrArg ZMod.val hkw
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (show n<2*P by omega)] using h
  have hw0:0< w:=by
    by_contra h
    have hz:w=0:=by omega
    rw [hz,Nat.mul_zero,Nat.zero_mod] at hmod
    omega
  have hEq:n+(2*P)*j=(2*K+1)*w:=by
    have h:=Nat.mod_add_div ((2*K+1)*w) (2*P)
    rw [hmod] at h
    exact h
  have hj0:0< j:=by
    have hkw1:2*K+1≤(2*K+1)*w:=by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*K+1) (show 1≤ w by omega)
    by_contra h
    have hz:j=0:=Nat.eq_zero_of_not_pos h
    rw [hz,Nat.mul_zero,Nat.add_zero] at hEq
    nlinarith only [hEq,hkw1,hnk]
  have hjlt:j<2*K+1:=by
    have hkw2:(2*K+1)*w<(2*K+1)*(2*P):=
      Nat.mul_lt_mul_of_pos_left hwlt (by omega)
    by_contra h
    have hle:2*K+1≤ j:=by omega
    have hm:=Nat.mul_le_mul_left (2*P) hle
    nlinarith only [hEq,hkw2,hm]
  have hE:(n:ZMod (2*K+1))+((2*P:ℕ):ZMod (2*K+1))*(j:ZMod (2*K+1))=0:=by
    have h:=congrArg (fun a:ℕ=>(a:ZMod (2*K+1))) hEq
    have hz:(((2*K+1)*w:ℕ):ZMod (2*K+1))=0:=by
      rw [Nat.cast_mul,ZMod.natCast_self,zero_mul]
    rw [hz] at h
    simpa only [Nat.cast_add,Nat.cast_mul] using h
  have hphase:(j:ZMod (2*K+1))= -(u*(n:ZMod (2*K+1))):=by
    linear_combination u*hE-(j:ZMod (2*K+1))*hu
  have h97:d174 (2*K+1) (j:ZMod (2*K+1))=
      -d174 (2*K+1) (u*(n:ZMod (2*K+1))):=by
    rw [hphase,d178 (2*K+1) ⟨K,by omega⟩]
  rw [←h97]
  have hjval:(j:ZMod (2*K+1)).val=j:=ZMod.val_natCast_of_lt hjlt
  have hjnz:(j:ZMod (2*K+1))≠0:=by
    intro h
    have hv0:=congrArg ZMod.val h
    rw [hjval,ZMod.val_zero] at hv0
    omega
  have hkhalf:(2*K+1)/2=K:=by omega
  have hnP:n< P:=hnk.trans hkP
  by_cases hs:j≤ K
  · have hm:2*P*j≤2*P*K:=Nat.mul_le_mul_left (2*P) hs
    have hkwP:(2*K+1)*w<(2*K+1)*P:=by nlinarith only [hEq,hm,hnP]
    have hwP:w< P:=Nat.lt_of_mul_lt_mul_left hkwP
    have ha5:=d3b3 P hP0 ((n*v:ℕ):ZMod (2*P))
      (by simpa only [ZMod.val_natCast] using hw0)
      (by simpa only [ZMod.val_natCast] using hwP)
    simp only [d174,if_neg hjnz,hjval,hkhalf,if_pos hs]
    simpa only [Complex.one_re] using congrArg Complex.re ha5
  · have hs':K+1≤ j:=by omega
    have hm:=Nat.mul_le_mul_left (2*P) hs'
    have hkwP:(2*K+1)*P<(2*K+1)*w:=by nlinarith only [hEq,hm,hP0,hn0]
    have hwP:P< w:=Nat.lt_of_mul_lt_mul_left hkwP
    have ha5:=d3b2 P hP0 ((n*v:ℕ):ZMod (2*P))
      (by simpa only [ZMod.val_natCast] using hwP)
    simp only [d174,if_neg hjnz,hjval,hkhalf,if_neg hs]
    simpa only [Complex.neg_re,Complex.one_re] using congrArg Complex.re ha5
end N6e

namespace N8c
open N3f
theorem d34d (P N:ℕ) [NeZero P] (hOdd:Odd P):
    (ZMod.stdAddChar:AddChar (ZMod (2*P)) ℂ) (N:ZMod (2*P))=
      (-1:ℂ)^N*(ZMod.stdAddChar:AddChar (ZMod P) ℂ)
        ((((P+1)/2)*N:ℕ):ZMod P):=by
  have hP0:0< P:=Nat.pos_of_ne_zero (NeZero.ne P)
  have hq:2*((P+1)/2)=P+1:=by have ho:=Nat.odd_iff.mp hOdd;omega
  have hQC:(((P+1)/2:ℕ):ℂ)=((P:ℂ)+1)/2:=by
    have h:=congrArg (fun n:ℕ=>(n:ℂ)) hq
    push_cast at h
    linear_combination h/2
  have hPC:(P:ℂ)≠0:=by exact_mod_cast (NeZero.ne P)
  have he:2*(Real.pi:ℂ)*Complex.I*((((P+1)/2)*N:ℕ):ℂ)/(P:ℂ)=
      (N:ℂ)*((Real.pi:ℂ)*Complex.I)+
        2*(Real.pi:ℂ)*Complex.I*(N:ℂ)/((2*P:ℕ):ℂ):=by
    rw [Nat.cast_mul,hQC]
    push_cast
    field_simp [hPC] <;> ring
  have hphase:(ZMod.stdAddChar:AddChar (ZMod P) ℂ)
      ((((P+1)/2)*N:ℕ):ZMod P)=
      (-1:ℂ)^N*(ZMod.stdAddChar:AddChar (ZMod (2*P)) ℂ) (N:ZMod (2*P)):=by
    rw [d34f,he,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_pi_mul_I,
      d34f]
  have hsq:(-1:ℂ)^N*(-1:ℂ)^N=1:=by rw [←mul_pow];norm_num
  calc
    _=(-1:ℂ)^N*((-1:ℂ)^N*
        (ZMod.stdAddChar:AddChar (ZMod (2*P)) ℂ) (N:ZMod (2*P))):=by
      rw [←mul_assoc,hsq,one_mul]
    _=_:=by rw [←hphase]
theorem d1b8 (P k v s:ℕ) [Fact P.Prime]
    (hOdd:Odd P) (hvOdd:Odd v) (hkv:(k:ZMod P)*(v:ZMod P)=1):
    (ZMod.stdAddChar:AddChar (ZMod (2*P)) ℂ) ((s*v:ℕ):ZMod (2*P))=
      (-1:ℂ)^s*(ZMod.stdAddChar:AddChar (ZMod P) ℂ)
        (((s:ZMod P)*(((P+1)/2:ℕ):ZMod P))*(k:ZMod P)⁻¹):=by
  have hk0:(k:ZMod P)≠0:=by intro h;rw [h,zero_mul] at hkv;exact zero_ne_one hkv
  have hv:(v:ZMod P)=(k:ZMod P)⁻¹:=by
    apply mul_left_cancel₀ hk0
    rw [hkv,mul_inv_cancel₀ hk0]
  have hsg:(-1:ℂ)^(s*v)=(-1:ℂ)^s:=by
    rw [Nat.mul_comm s v,pow_mul,hvOdd.neg_one_pow]
  rw [d34d P (s*v) hOdd,hsg]
  apply congrArg (fun z:ℂ=>(-1:ℂ)^s*z)
  apply congrArg (ZMod.stdAddChar:AddChar (ZMod P) ℂ)
  push_cast
  rw [hv]
  ring
end N8c

namespace N91
open N8c
theorem d100 (P k:ℕ) [Fact P.Prime]
    (hk0:0< k) (hkP:k< P) (hkOdd:Odd k):
    ∃v:ℕ,0< v ∧ v<2*P ∧ Odd v ∧
      (k:ZMod P)*(v:ZMod P)=1 ∧ (k:ZMod (2*P))*(v:ZMod (2*P))=1:=by
  have hp:P.Prime:=Fact.out
  have hkC:k.Coprime P:=(hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hk0 hkP)).symm
  have h2not:¬2∣k:=by
    rw [←even_iff_two_dvd,Nat.not_even_iff_odd]
    exact hkOdd
  have hk2:k.Coprime 2:=(Nat.prime_two.coprime_iff_not_dvd.mpr h2not).symm
  have hC:k.Coprime (2*P):=hk2.mul_right hkC
  let v:ℕ:=((k:ZMod (2*P))⁻¹).val
  have hvlt:v<2*P:=ZMod.val_lt _
  have hunit:(k:ZMod (2*P))*(v:ZMod (2*P))=1:=by
    simpa only [Nat.cast_mul] using (ZMod.mul_val_inv hC)
  have hmod:(k*v)%(2*P)=1:=by
    have h:=congrArg ZMod.val hunit
    simpa only [←Nat.cast_mul,ZMod.val_natCast,ZMod.val_one_eq_one_mod,
      Nat.mod_eq_of_lt (show 1<2*P by have h:=hp.two_le;omega)] using h
  have hv0:0< v:=by
    by_contra h
    have hv:v=0:=by omega
    rw [hv,Nat.mul_zero,Nat.zero_mod] at hmod
    omega
  have hmod2:(k*v)%2=1:=by
    calc
      _=((k*v)%(2*P))%2:=(Nat.mod_mod_of_dvd _ (dvd_mul_right 2 P)).symm
      _=1:=by rw [hmod]
  have hOdd:Odd v:=by
    rw [Nat.mul_mod,Nat.odd_iff.mp hkOdd,one_mul,Nat.mod_mod] at hmod2
    exact Nat.odd_iff.mpr hmod2
  have hmodP:(k*v)%P=1:=by
    calc
      _=((k*v)%(2*P))%P:=(Nat.mod_mod_of_dvd _ (dvd_mul_left P 2)).symm
      _=1:=by rw [hmod,Nat.mod_eq_of_lt hp.one_lt]
  have hunitP:(k:ZMod P)*(v:ZMod P)=1:=by
    have h:=congrArg (fun n:ℕ=>(n:ZMod P)) hmodP
    simpa only [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_one] using h
  exact ⟨v,hv0,hvlt,hOdd,hunitP,hunit⟩
end N91

namespace Ncd
theorem d39b (P k:ℕ) [Fact P.Prime]
    (hk0:0< k) (hkP:k< P) (hkOdd:Odd k):(2*P).Coprime k:=by
  have hp:P.Prime:=Fact.out
  have hPk:P.Coprime k:=hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkP)
  have h2not:¬2∣k:=by
    rw [←even_iff_two_dvd,Nat.not_even_iff_odd]
    exact hkOdd
  have h2k:(2:ℕ).Coprime k:=Nat.prime_two.coprime_iff_not_dvd.mpr h2not
  exact h2k.mul_left hPk
theorem d37e (P k:ℕ) [Fact P.Prime]
    (hk0:0< k) (hkP:k< P) (hkOdd:Odd k):
    ((2*P:ℕ):ZMod k)*(((2*P:ℕ):ZMod k)⁻¹)=1:=
  ZMod.coe_mul_inv_eq_one (2*P) (d39b P k hk0 hkP hkOdd)
end Ncd

namespace Nec
open Finset Neb N6e
open Ncd N91 N4c
open N20 N5c
theorem d381 (M K:ℕ) (hp:(2*M+1).Prime) (hKM:K< M):
    d17a M K=∑s∈range K,Real.cot (d16e K (2*s+1))*
      (wave (d1a4 (2*M+1))
        (((2*s+1:ℕ):ZMod (2*(2*M+1)))*((2*K+1:ℕ):ZMod (2*(2*M+1)))⁻¹)).re:=by
  letI:Fact (2*M+1).Prime:=⟨hp⟩
  have hk0:0<2*K+1:=by omega
  have hkP:2*K+1<2*M+1:=by omega
  have hkOdd:Odd (2*K+1):=⟨K,by omega⟩
  let u:ZMod (2*K+1):=(((2*(2*M+1):ℕ):ZMod (2*K+1))⁻¹)
  have hu:(((2*(2*M+1):ℕ):ZMod (2*K+1)))*u=1:=
    d37e (2*M+1) (2*K+1) hk0 hkP hkOdd
  obtain ⟨v,hv0,hvlt,hvOdd,hvP,hv2P⟩:=
    d100 (2*M+1) (2*K+1) hk0 hkP hkOdd
  have hinv:((2*K+1:ℕ):ZMod (2*(2*M+1)))⁻¹=(v:ZMod (2*(2*M+1))):=
    ZMod.inv_eq_of_mul_eq_one _ _ _ hv2P
  calc
    d17a M K=∑s∈range K,-(Real.cot (d16e K (2*s+1))*
        N5e.d174 (2*K+1) (u*((2*s+1:ℕ):ZMod (2*K+1)))):=by
      rw [d37f M K u hu,sum_neg_distrib]
    _=_:=by
      apply sum_congr rfl
      intro s hs
      have hsK:s< K:=mem_range.mp hs
      have ha5:=d1bd (2*M+1) K (2*s+1) v u
        (by omega) (by omega) hkP hu hv2P
      rw [hinv]
      have ha6:(wave (d1a4 (2*M+1))
          (((2*s+1:ℕ):ZMod (2*(2*M+1)))*(v:ZMod (2*(2*M+1))))).re=
          -N5e.d174 (2*K+1) (u*((2*s+1:ℕ):ZMod (2*K+1))):=by
        simpa only [Nat.cast_mul] using ha5
      rw [ha6]
      ring
end Nec

namespace N1a
open Finset N95 N24
noncomputable def d73 (k n:ℕ):ℝ:=
  Real.cot (Real.pi*(n:ℝ)/(2*(k:ℝ)))/(k:ℝ)
theorem d74 (k n:ℕ) (hn0:0< n) (hnk:n< k):
    0≤ d73 k n ∧ d73 k n≤2/(Real.pi*(n:ℝ)):=by
  have hk:0<(k:ℝ):=by exact_mod_cast (show 0< k by omega)
  have hn:0<(n:ℝ):=by exact_mod_cast hn0
  have hnkR:(n:ℝ)<(k:ℝ):=by exact_mod_cast hnk
  have ha:=d23c (k:ℝ) (n:ℝ) hk hn hnkR.le
  have ha':Real.pi*(n:ℝ)/(2*(k:ℝ))< Real.pi/2:=by
    apply (div_lt_iff₀ (by positivity:(0:ℝ)<2*(k:ℝ))).mpr
    nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hnkR)]
  refine ⟨div_nonneg (d7f _ ha.1 ha.2) hk.le,?_⟩
  have h:=div_le_div_of_nonneg_right (d82 _ ha.1 ha') hk.le
  apply h.trans_eq
  field_simp [ne_of_gt hk,ne_of_gt hn,Real.pi_ne_zero] <;> ring
theorem d7d (k N:ℕ) (A:Finset ℕ)
    (hA:∀n∈A,0< n ∧ n≤ N ∧ n< k):
    (∑n∈A,|d73 k n|)≤(2/Real.pi)*(1+Real.log (N:ℝ)):=by
  calc
    _≤∑n∈A,2/(Real.pi*(n:ℝ)):=by
      apply sum_le_sum
      intro n hn
      have h:=d74 k n (hA n hn).1 (hA n hn).2.2
      simpa only [abs_of_nonneg h.1] using h.2
    _=(2/Real.pi)*(∑n∈A,1/(n:ℝ)):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro n hn
      ring
    _≤(2/Real.pi)*(∑n∈Icc 1 N,1/(n:ℝ)):=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn
        exact mem_Icc.mpr ⟨(hA n hn).1,(hA n hn).2.1⟩
      · intro n hn hnot;positivity
    _=(2/Real.pi)*(harmonic N:ℝ):=by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    _≤ _:=mul_le_mul_of_nonneg_left (harmonic_le_one_add_log N) (by positivity)
end N1a

namespace N8e
open Finset
theorem d365 {G:Type*} [AddCommMonoid G] (N t:ℕ) (f:ℕ→G):
    (∑n∈(Ioc N t).filter Odd,f n)=
      ∑r∈Ico ((N+1)/2) ((t+1)/2),f (2*r+1):=by
  classical
  symm
  refine sum_bij (fun r _=>2*r+1) ?_ ?_ ?_ ?_
  · intro r hr
    obtain ⟨hr0,hrt⟩:=mem_Ico.mp hr
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,⟨r,by omega⟩⟩
  · intro r hr s hs he
    omega
  · intro n hn
    obtain ⟨hnI,hnO⟩:=mem_filter.mp hn
    have hpar:=Nat.odd_iff.mp hnO
    have hdiv:=Nat.mod_add_div n 2
    obtain ⟨hnN,hnt⟩:=mem_Ioc.mp hnI
    exact ⟨n/2,mem_Ico.mpr ⟨by omega,by omega⟩,by omega⟩
  · intro r hr;rfl
end N8e

namespace N7e
open Finset N55 Nec N1a
open N8e N4c N95
open N5c N20
noncomputable def d2d8 (P k n:ℕ):ℝ:=
  (wave (d1a4 P) ((n:ZMod (2*P))*(k:ZMod (2*P))⁻¹)).re
noncomputable def d3cf (P k:ℕ):ℝ:=
  ∑n∈(Ioc 0 (k-1)).filter Odd,d73 k n*d2d8 P k n
noncomputable def d192 (P k H:ℕ):ℝ:=
  ∑n∈(Ioc 0 (min H (k-1))).filter Odd,d73 k n*d2d8 P k n
noncomputable def d371 (P k H:ℕ):ℝ:=
  ∑n∈(Ioc H (k-1)).filter Odd,d73 k n*d2d8 P k n
theorem d2de (P k H:ℕ):d3cf P k=d192 P k H+d371 P k H:=by
  classical
  by_cases hH:H≤ k-1
  · have h:=sum_Ioc_consecutive
      (fun n:ℕ=> if Odd n then d73 k n*d2d8 P k n else 0) (Nat.zero_le H) hH
    simpa only [d3cf,d192,d371,sum_filter,min_eq_left hH] using h.symm
  · have h3b:Ioc H (k-1)=∅:=Ioc_eq_empty_of_le (by omega)
    simp only [d3cf,d192,d371,min_eq_right (by omega:k-1≤ H),
      h3b,filter_empty,sum_empty,add_zero]
theorem d37d (M K:ℕ) (hp:(2*M+1).Prime) (hKM:K< M):
    d17a M K/((2*K+1:ℕ):ℝ)=d3cf (2*M+1) (2*K+1):=by
  have ha5:=d381 M K hp hKM
  rw [ha5,sum_div]
  unfold d3cf
  have hsub:2*K+1-1=2*K:=by omega
  rw [hsub,d365]
  have h0:(0+1)/2=0:=by decide
  have hK:(2*K+1)/2=K:=by omega
  rw [h0,hK,Nat.Ico_zero_eq_range]
  apply sum_congr rfl
  intro s hs
  unfold d73 d2d8 d16e
  push_cast
  ring
theorem d3c1 (M:ℕ) (hp:(2*M+1).Prime):
    d3c0 M=
      ∑k∈(Ioc 1 (2*M)).filter Odd,
        d234 ((2*M+1:ℕ):ℝ) (k:ℝ)*d3cf (2*M+1) k:=by
  rw [d365]
  have h1:(1+1)/2=1:=by decide
  have hM:(2*M+1)/2=M:=by omega
  rw [h1,hM]
  unfold d3c0
  apply sum_congr rfl
  intro K hK
  have hKM:K< M:=(mem_Ico.mp hK).2
  have hk:0<((2*K+1:ℕ):ℝ):=by positivity
  rw [←d37d M K hp hKM,
    d237 _ _ (ne_of_gt hk)]
  field_simp [ne_of_gt hk] <;> ring
end N7e

namespace N49
open Finset N5e N4c N1a
theorem d3b6 {F:Type*} [CommRing F] [DecidableEq F]
    (J:Finset F) (x:F):|(wave J x).re|≤1:=by
  classical
  unfold wave
  split_ifs <;> norm_num
theorem d31 (k N:ℕ) (A:Finset ℕ) (f:ℕ→ℝ)
    (hA:∀n∈A,0< n ∧ n≤ N ∧ n< k) (hf:∀n∈A,|f n|≤1):
    |∑n∈A,d73 k n*f n|≤(2/Real.pi)*(1+Real.log (N:ℝ)):=by
  calc
    _≤∑n∈A,|d73 k n*f n|:=abs_sum_le_sum_abs _ _
    _≤∑n∈A,|d73 k n|:=by
      apply sum_le_sum
      intro n hn
      rw [abs_mul]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf n hn) (abs_nonneg (d73 k n))
    _≤ _:=d7d k N A hA
end N49

namespace N47
open Finset
theorem d122 (N:ℕ) (A:Finset ℕ)
    (hA:∀n∈A,0< n ∧ n≤ N):
    (∑n∈A,1/(n:ℝ))≤1+Real.log (N:ℝ):=by
  calc
    _≤∑n∈Icc 1 N,1/(n:ℝ):=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro n hn;exact mem_Icc.mpr (hA n hn)
      · intro n hn hnot;positivity
    _=(harmonic N:ℝ):=by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
    _≤ _:=harmonic_le_one_add_log N
end N47

namespace N3e
open Finset
def d25a (z:ℕ→ℂ) (N:ℕ):ℂ:=∑j∈range N,z j
theorem d25b (z:ℕ→ℂ) (N:ℕ):
    d25a z (N+1)=d25a z N+z N:=sum_range_succ z N
theorem d36e (w z:ℕ→ℂ) (N:ℕ):
    (∑j∈range N,w j*z j)=w N*d25a z N+
      ∑j∈range N,(w j-w (j+1))*d25a z (j+1):=by
  induction N with
  | zero=> simp [d25a]
  | succ N ih=>
    rw [sum_range_succ,ih,sum_range_succ]
    simp only [d25b]
    ring
theorem d3cd (w:ℕ→ℝ) (z:ℕ→ℂ) (N:ℕ) (B:ℝ)
    (hB:∀n≤ N,‖d25a z n‖≤ B):
    ‖∑j∈range N,(w j:ℂ)*z j‖≤
      (|w N|+∑j∈range N,|w j-w (j+1)|)*B:=by
  rw [d36e]
  have hEnd:‖(w N:ℂ)*d25a z N‖=|w N| *‖d25a z N‖:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h9f:∀j:ℕ,‖((w j:ℂ)-(w (j+1):ℂ))*d25a z (j+1)‖=
      |w j-w (j+1)| *‖d25a z (j+1)‖:=by
    intro j
    rw [norm_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  calc
    _≤‖(w N:ℂ)*d25a z N‖+
        ‖∑j∈range N,((w j:ℂ)-(w (j+1):ℂ))*d25a z (j+1)‖:=norm_add_le _ _
    _≤‖(w N:ℂ)*d25a z N‖+
        ∑j∈range N,‖((w j:ℂ)-(w (j+1):ℂ))*d25a z (j+1)‖:=
      add_le_add le_rfl (norm_sum_le _ _)
    _=|w N| *‖d25a z N‖+
        ∑j∈range N,|w j-w (j+1)| *‖d25a z (j+1)‖:=by
      simp only [hEnd,h9f]
    _≤|w N| *B+∑j∈range N,|w j-w (j+1)| *B:=by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hB N le_rfl) (abs_nonneg _)
      · apply sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (hB (j+1) (by have h:=mem_range.mp hj;omega))
          (abs_nonneg _)
    _=_:=by rw [←sum_mul];ring
theorem d362 (f:ℕ→ℝ) (N:ℕ):
    (∑j∈range N,(f (j+1)-f j))=f N-f 0:=by
  induction N with
  | zero=> simp
  | succ N ih=> rw [sum_range_succ,ih];ring
end N3e

namespace N4
open Finset N3e
theorem d1f (w:ℕ→ℝ) (N:ℕ) (hw:Antitone w) (hN:0≤ w N):
    |w N|+(∑j∈range N,|w j-w (j+1)|)=w 0:=by
  have hAbs:∀j:ℕ,|w j-w (j+1)|=w j-w (j+1):=fun j=>
    abs_of_nonneg (sub_nonneg.mpr (hw (Nat.le_succ j)))
  have hsum:(∑j∈range N,(w j-w (j+1)))=w 0-w N:=by
    calc
      _= -(∑j∈range N,(w (j+1)-w j)):=by
        rw [←sum_neg_distrib]
        apply sum_congr rfl
        intro j hj
        ring
      _=_:=by rw [d362];ring
  rw [abs_of_nonneg hN]
  simp_rw [hAbs]
  rw [hsum]
  ring
theorem d20 (w:ℕ→ℝ) (z:ℕ→ℂ) (N:ℕ) (B:ℝ)
    (hw:Antitone w) (hN:0≤ w N) (hB:∀m≤ N,‖d25a z m‖≤ B):
    ‖∑j∈range N,(w j:ℂ)*z j‖≤ w 0*B:=by
  have h:=d3cd w z N B hB
  rwa [d1f w N hw hN] at h
end N4

namespace N69
open Finset N3e N4
theorem d35c {G:Type*} [AddCommMonoid G] (R N:ℕ) (f:ℕ→G):
    (∑n∈Ioc R (R+N),f n)=∑j∈range N,f (R+1+j):=by
  symm
  refine sum_bij (fun j _=> R+1+j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_Ioc.mpr ⟨by omega,by have h:=mem_range.mp hj;omega⟩
  · intro i hi j hj he
    omega
  · intro n hn
    have h:=mem_Ioc.mp hn
    exact ⟨n-(R+1),mem_range.mpr (by omega),by omega⟩
  · intro j hj;rfl
theorem d1ae (R N:ℕ) (w:ℕ→ℝ) (z:ℕ→ℂ)
    (B:ℝ) (hw:Antitone (fun j:ℕ=> w (R+1+j))) (hN:0≤ w (R+1+N))
    (hB:∀m≤ N,‖∑n∈Ioc R (R+m),z n‖≤ B):
    ‖∑n∈Ioc R (R+N),(w n:ℂ)*z n‖≤ w (R+1)*B:=by
  rw [d35c]
  have h:=d20 (fun j:ℕ=> w (R+1+j))
    (fun j:ℕ=> z (R+1+j)) N B hw hN (by
      intro m hm
      simpa only [d25a,←d35c] using hB m hm)
  simpa only [Nat.add_zero] using h
end N69

namespace N94
open Finset N69 N3e
noncomputable def d21c (f:ℕ→ℝ) (n:ℕ):ℂ:=
  if Odd n then (f n:ℂ) else 0
theorem d22f (X:Finset ℕ) (f:ℕ→ℝ):
    (∑n∈X,d21c f n)=((∑n∈X.filter Odd,f n:ℝ):ℂ):=by
  classical
  simp only [d21c,sum_filter,Complex.ofReal_sum]
  apply sum_congr rfl
  intro n hn
  split_ifs <;> rfl
theorem d22e (R N:ℕ) (f:ℕ→ℝ):
    ‖d25a (fun j:ℕ=> d21c f (R+1+j)) N‖=
      |∑n∈(Ioc R (R+N)).filter Odd,f n|:=by
  rw [d25a,←d35c,d22f,Complex.norm_real,Real.norm_eq_abs]
theorem d230 (X:Finset ℕ) (w f:ℕ→ℝ):
    (∑n∈X,(w n:ℂ)*d21c f n)=
      ((∑n∈X.filter Odd,w n*f n:ℝ):ℂ):=by
  classical
  simp only [d21c,sum_filter,Complex.ofReal_sum,Complex.ofReal_mul]
  apply sum_congr rfl
  intro n hn
  by_cases h:Odd n
  · simp only [if_pos h,Complex.ofReal_mul]
  · simp only [if_neg h,mul_zero,Complex.ofReal_zero]
end N94

namespace N80
open Finset N3e
theorem de (a b c d:ℝ) (ha:0≤ a) (hab:a≤ b)
    (hd:0≤ d) (hdc:d≤ c):
    |a*c-b*d|≤ c*(b-a)+b*(c-d):=by
  have hc:0≤ c:=hd.trans hdc
  have hb:0≤ b:=ha.trans hab
  have h1:=mul_nonneg hc (sub_nonneg.mpr hab)
  have h2:=mul_nonneg hb (sub_nonneg.mpr hdc)
  apply abs_le.mpr
  constructor <;> nlinarith only [h1,h2]
theorem d35d (f:ℕ→ℝ) (N:ℕ):
    (∑j∈range N,(f j-f (j+1)))=f 0-f N:=by
  induction N with
  | zero=> simp
  | succ N ih=> rw [sum_range_succ,ih];ring
theorem d1fe (c d:ℕ→ℝ) (N:ℕ) (C:ℝ)
    (hc:Monotone c) (hd:Antitone d) (hc0:0≤ c 0) (hdN:0≤ d N)
    (hC:c N≤ C):
    |c N*d N|+(∑j∈range N,|c j*d j-c (j+1)*d (j+1)|)≤3*C*d 0:=by
  have hcN:0≤ c N:=hc0.trans (hc (Nat.zero_le N))
  have hC0:0≤ C:=hcN.trans hC
  have hd0:0≤ d 0:=hdN.trans (hd (Nat.zero_le N))
  have h79:∀j∈range N,|c j*d j-c (j+1)*d (j+1)|≤
      d 0*(c (j+1)-c j)+C*(d j-d (j+1)):=by
    intro j hj
    have hjN:j≤ N:=by have h:=mem_range.mp hj;omega
    have hj1N:j+1≤ N:=by have h:=mem_range.mp hj;omega
    have hcj:0≤ c j:=hc0.trans (hc (Nat.zero_le j))
    have hdj:0≤ d (j+1):=hdN.trans (hd hj1N)
    have hdc:0≤ c (j+1)-c j:=sub_nonneg.mpr (hc (Nat.le_succ j))
    have hdd:0≤ d j-d (j+1):=sub_nonneg.mpr (hd (Nat.le_succ j))
    exact (de _ _ _ _ hcj (hc (Nat.le_succ j)) hdj
      (hd (Nat.le_succ j))).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hd (Nat.zero_le j)) hdc)
        (mul_le_mul_of_nonneg_right ((hc hj1N).trans hC) hdd))
  have hSum:(∑j∈range N,|c j*d j-c (j+1)*d (j+1)|)≤
      d 0*(c N-c 0)+C*(d 0-d N):=by
    calc
      _≤∑j∈range N,(d 0*(c (j+1)-c j)+C*(d j-d (j+1))):=sum_le_sum h79
      _=d 0*(∑j∈range N,(c (j+1)-c j))+C*(∑j∈range N,(d j-d (j+1))):=by
        rw [sum_add_distrib,mul_sum,mul_sum]
      _=_:=by rw [d362,d35d]
  have hEnd:|c N*d N|≤ C*d 0:=by
    rw [abs_of_nonneg (mul_nonneg hcN hdN)]
    exact mul_le_mul hC (hd (Nat.zero_le N)) hdN hC0
  have h36:=mul_nonneg hd0 hc0
  have h37:=mul_nonneg hC0 hdN
  have h19:=mul_le_mul_of_nonneg_left hC hd0
  nlinarith only [hSum,hEnd,h36,h37,h19]
theorem d3c9 (c d:ℕ→ℝ) (z:ℕ→ℂ) (N:ℕ) (C B:ℝ)
    (hc:Monotone c) (hd:Antitone d) (hc0:0≤ c 0) (hdN:0≤ d N)
    (hC:c N≤ C) (hB0:0≤ B) (hB:∀n≤ N,‖d25a z n‖≤ B):
    ‖∑j∈range N,((c j*d j:ℝ):ℂ)*z j‖≤(3*C*d 0)*B:=by
  exact (d3cd (fun j=> c j*d j) z N B hB).trans
    (mul_le_mul_of_nonneg_right (d1fe c d N C hc hd hc0 hdN hC) hB0)
end N80

namespace N25
open Set N24 N21
theorem d2eb (c x y:ℝ) (hc:0< c) (hx:0< x)
    (hxy:x≤ y) (hangle:c/x< Real.pi/2):
    Real.cot (c/x)/x≤ Real.cot (c/y)/y:=by
  have hy:0< y:=hx.trans_le hxy
  have harg:c/y≤ c/x:=div_le_div_of_nonneg_left hc.le hx hxy
  have hmono:=d201 ⟨div_pos hc hy,harg.trans_lt hangle⟩
    ⟨div_pos hc hx,hangle⟩ harg
  have hdiv:=div_le_div_of_nonneg_right hmono hc.le
  have heX:((c/x)*Real.cot (c/x))/c=Real.cot (c/x)/x:=by
    field_simp [ne_of_gt hc,ne_of_gt hx]
  have heY:((c/y)*Real.cot (c/y))/c=Real.cot (c/y)/y:=by
    field_simp [ne_of_gt hc,ne_of_gt hy]
  rwa [heX,heY] at hdiv
theorem d2ea (c x:ℝ) (hc:0< c) (hx:0< x)
    (hangle:c/x< Real.pi/2):
    0≤ Real.cot (c/x)/x ∧ Real.cot (c/x)/x≤1/c:=by
  have harg:0< c/x:=div_pos hc hx
  refine ⟨div_nonneg (d80 _ harg hangle) hx.le,?_⟩
  have h:=div_le_div_of_nonneg_right (d82 _ harg hangle) hx.le
  have he:(1/(c/x))/x=1/c:=by field_simp [ne_of_gt hx,ne_of_gt hc]
  rwa [he] at h
end N25

namespace N52
open Finset N3e N80
open N25 N95
theorem d15f (P c K:ℝ) (hP:0< P) (hc:0< c)
    (hK:0< K) (hKP:K< P) (hangle:c/K< Real.pi/2)
    (z:ℕ→ℂ) (N:ℕ) (hEnd:K+(N:ℝ)≤ P) (B:ℝ) (hB0:0≤ B)
    (hB:∀m≤ N,‖d25a z m‖≤ B):
    ‖∑j∈range N,(((Real.cot (c/(K+(j:ℝ)))/(K+(j:ℝ)))*
      d234 P (K+(j:ℝ)):ℝ):ℂ)*z j‖≤(3/(c*K))*B:=by
  let C:ℕ→ℝ:=fun j=> Real.cot (c/(K+(j:ℝ)))/(K+(j:ℝ))
  let D:ℕ→ℝ:=fun j=> d234 P (min (K+(j:ℝ)) P)
  have hArg:∀j:ℕ,c/(K+(j:ℝ))< Real.pi/2:=by
    intro j
    exact (div_le_div_of_nonneg_left hc.le hK
      (le_add_of_nonneg_right (Nat.cast_nonneg j))).trans_lt hangle
  have hC:Monotone C:=by
    intro i j hij
    exact d2eb c (K+(i:ℝ)) (K+(j:ℝ)) hc (by positivity)
      (add_le_add le_rfl (show (i:ℝ)≤(j:ℝ) by exact_mod_cast hij)) (hArg i)
  have hD:Antitone D:=d235 P K hP hK
  have hC0:0≤ C 0:=by
    simpa only [C,Nat.cast_zero,add_zero] using (d2ea c K hc hK hangle).1
  have hDN:0≤ D N:=d236 P K hP hK N
  have hCN:C N≤1/c:=
    (d2ea c (K+(N:ℝ)) hc (by positivity) (hArg N)).2
  have h:=d3c9 C D z N (1/c) B hC hD hC0 hDN hCN hB0 hB
  have hD0:D 0≤1/K:=by
    dsimp [D]
    simp only [Nat.cast_zero,add_zero,min_eq_left hKP.le]
    exact d238 P K hP hK hKP
  have heq:(∑j∈range N,((C j*D j:ℝ):ℂ)*z j)=
      ∑j∈range N,(((Real.cot (c/(K+(j:ℝ)))/(K+(j:ℝ)))*
        d234 P (K+(j:ℝ)):ℝ):ℂ)*z j:=by
    apply sum_congr rfl
    intro j hj
    have hjN:(j:ℝ)≤(N:ℝ):=by exact_mod_cast (Nat.le_of_lt (mem_range.mp hj))
    have hle:K+(j:ℝ)≤ P:=(add_le_add le_rfl hjN).trans hEnd
    simp only [C,D,min_eq_left hle]
  rw [heq] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hB0
  calc
    3*(1/c)*D 0≤3*(1/c)*(1/K):=mul_le_mul_of_nonneg_left hD0 (by positivity)
    _=3/(c*K):=by simp only [one_div,div_eq_mul_inv,mul_inv_rev];ring
end N52

namespace N60
open Finset N94 N69 N52
open N95 N3e
noncomputable def d194 (P n k:ℕ):ℝ:=
  (Real.cot ((Real.pi*(n:ℝ)/2)/(k:ℝ))/(k:ℝ))*d234 (P:ℝ) (k:ℝ)
theorem d196 (P n R N:ℕ) (hn0:0< n) (hnR:n≤ R)
    (hUP:R+N< P) (f:ℕ→ℝ) (B:ℝ) (hB0:0≤ B)
    (h7d:∀m≤ N,|∑k∈(Ioc R (R+m)).filter Odd,f k|≤ B):
    |∑k∈(Ioc R (R+N)).filter Odd,d194 P n k*f k|≤
      (6/(Real.pi*(n:ℝ)*((R+1:ℕ):ℝ)))*B:=by
  have hP:0<(P:ℝ):=by exact_mod_cast (show 0< P by omega)
  have hn:0<(n:ℝ):=by exact_mod_cast hn0
  have hR:0<((R+1:ℕ):ℝ):=by positivity
  have hRP:((R+1:ℕ):ℝ)<(P:ℝ) ∨ N=0:=by
    by_cases h:N=0
    · exact Or.inr h
    · exact Or.inl (by exact_mod_cast (show R+1< P by omega))
  rcases hRP with hRP|had
  · have hangle:(Real.pi*(n:ℝ)/2)/((R+1:ℕ):ℝ)< Real.pi/2:=by
      apply (div_lt_iff₀ hR).mpr
      have hnR':(n:ℝ)<((R+1:ℕ):ℝ):=by exact_mod_cast (show n< R+1 by omega)
      nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hnR')]
    have hEnd:((R+1:ℕ):ℝ)+(N:ℝ)≤(P:ℝ):=by
      exact_mod_cast (show R+1+N≤ P by omega)
    have h:=d15f (P:ℝ) (Real.pi*(n:ℝ)/2)
      ((R+1:ℕ):ℝ) hP (by positivity) hR hRP hangle
      (fun j:ℕ=> d21c f (R+1+j)) N hEnd B hB0 (by
        intro m hm
        rw [d22e]
        exact h7d m hm)
    have hSum:(∑j∈range N,
        (((Real.cot ((Real.pi*(n:ℝ)/2)/(((R+1:ℕ):ℝ)+(j:ℝ)))/
          (((R+1:ℕ):ℝ)+(j:ℝ)))*d234 (P:ℝ) (((R+1:ℕ):ℝ)+(j:ℝ)):ℝ):ℂ)*
          d21c f (R+1+j))=
        ((∑k∈(Ioc R (R+N)).filter Odd,d194 P n k*f k:ℝ):ℂ):=by
      have h95:=d35c R N
        (fun k:ℕ=>(d194 P n k:ℂ)*d21c f k)
      rw [d230] at h95
      simpa only [d194,Nat.cast_add] using h95.symm
    rw [hSum,Complex.norm_real,Real.norm_eq_abs] at h
    have hc:3/((Real.pi*(n:ℝ)/2)*((R+1:ℕ):ℝ))=
        6/(Real.pi*(n:ℝ)*((R+1:ℕ):ℝ)):=by ring
    rwa [hc] at h
  · subst N
    simp only [Nat.add_zero,Ioc_self,filter_empty,sum_empty,abs_zero]
    positivity
end N60

namespace N62
open Finset N7e N49 N47
open N1a N95 N60 N55
noncomputable def d3be (P H:ℕ) (B:Finset ℕ):ℝ:=
  ∑k∈B,d234 (P:ℝ) (k:ℝ)*d192 P k H
noncomputable def d3c3 (P H:ℕ) (B:Finset ℕ):ℝ:=
  ∑k∈B,d234 (P:ℝ) (k:ℝ)*d371 P k H
theorem d3c2 (M H:ℕ) (hp:(2*M+1).Prime):
    d3c0 M=d3be (2*M+1) H ((Ioc 1 (2*M)).filter Odd)+
      d3c3 (2*M+1) H ((Ioc 1 (2*M)).filter Odd):=by
  rw [d3c1 M hp]
  unfold d3be d3c3
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro k hk
  rw [d2de,mul_add]
theorem d193 (P k H:ℕ) (hk:0< k):
    |d192 P k H|≤(2/Real.pi)*(1+Real.log (H:ℝ)):=by
  unfold d192
  apply d31 k H _ (d2d8 P k)
  · intro n hn
    have h:=mem_Ioc.mp (mem_filter.mp hn).1
    exact ⟨h.1,h.2.trans (min_le_left _ _),by
      have hnk:n≤ k-1:=h.2.trans (min_le_right _ _)
      omega⟩
  · intro n hn
    exact d3b6 _ _
theorem d32d (P H K:ℕ) (B:Finset ℕ)
    (hB:∀k∈B,0< k ∧ k< P ∧ k≤ K):
    |d3be P H B|≤(2/Real.pi)*(1+Real.log (H:ℝ))*(1+Real.log (K:ℝ)):=by
  have hC:0≤(2/Real.pi)*(1+Real.log (H:ℝ)):=by
    apply mul_nonneg (by positivity)
    linarith only [Real.log_natCast_nonneg H]
  unfold d3be
  calc
    _≤∑k∈B,|d234 (P:ℝ) (k:ℝ)*d192 P k H|:=abs_sum_le_sum_abs _ _
    _≤∑k∈B,((2/Real.pi)*(1+Real.log (H:ℝ)))*(1/(k:ℝ)):=by
      apply sum_le_sum
      intro k hk
      have hkR:0<(k:ℝ):=by exact_mod_cast (hB k hk).1
      have hP:0<(P:ℝ):=by exact_mod_cast ((hB k hk).1.trans (hB k hk).2.1)
      have hkP:(k:ℝ)<(P:ℝ):=by exact_mod_cast (hB k hk).2.1
      have hd:=d239 (P:ℝ) (k:ℝ) hP hkR hkP.le
      have hu:=d238 (P:ℝ) (k:ℝ) hP hkR hkP
      rw [abs_mul,abs_of_nonneg hd]
      calc
        _≤ d234 (P:ℝ) (k:ℝ)*((2/Real.pi)*(1+Real.log (H:ℝ))):=
          mul_le_mul_of_nonneg_left (d193 P k H (hB k hk).1) hd
        _≤(1/(k:ℝ))*((2/Real.pi)*(1+Real.log (H:ℝ))):=mul_le_mul_of_nonneg_right hu hC
        _=_:=mul_comm _ _
    _=((2/Real.pi)*(1+Real.log (H:ℝ)))*(∑k∈B,1/(k:ℝ)):=by rw [mul_sum]
    _≤ _:=mul_le_mul_of_nonneg_left
      (d122 K B (fun k hk=>⟨(hB k hk).1,(hB k hk).2.2⟩)) hC
theorem d195 (P n k:ℕ):
    d194 P n k=d234 (P:ℝ) (k:ℝ)*d73 k n:=by
  unfold d194 d73
  rw [div_div]
  ring
theorem d1c9 (P K U H:ℕ) (hHK:H≤ K):
    d3be P H ((Ioc K U).filter Odd)=
      ∑n∈(Ioc 0 H).filter Odd,∑k∈(Ioc K U).filter Odd,
        d194 P n k*d2d8 P k n:=by
  unfold d3be d192
  calc
    _=∑k∈(Ioc K U).filter Odd,∑n∈(Ioc 0 H).filter Odd,
        d194 P n k*d2d8 P k n:=by
      apply sum_congr rfl
      intro k hk
      have hkK:K< k:=(mem_Ioc.mp (mem_filter.mp hk).1).1
      have hH:H≤ k-1:=by omega
      rw [min_eq_left hH,mul_sum]
      apply sum_congr rfl
      intro n hn
      rw [d195]
      ring
    _=_:=sum_comm
theorem d3bf (P H K U:ℕ) (hK:1≤ K) (hKU:K≤ U):
    d3be P H ((Ioc 1 U).filter Odd)=
      d3be P H ((Ioc 1 K).filter Odd)+d3be P H ((Ioc K U).filter Odd):=by
  have h:=sum_Ioc_consecutive
    (fun k:ℕ=> if Odd k then d234 (P:ℝ) (k:ℝ)*d192 P k H else 0) hK hKU
  simpa only [d3be,sum_filter] using h.symm
theorem d375 (P k H:ℕ) (hkH:k≤ H):d371 P k H=0:=by
  have h3b:Ioc H (k-1)=∅:=Ioc_eq_empty_of_le (by omega)
  simp only [d371,h3b,filter_empty,sum_empty]
theorem d3c4 (P H:ℕ) (B:Finset ℕ):
    d3c3 P H B=d3c3 P H (B.filter (fun k=> H< k)):=by
  classical
  unfold d3c3
  rw [sum_filter]
  apply sum_congr rfl
  intro k hk
  by_cases h:H< k
  · rw [if_pos h]
  · rw [if_neg h,d375 P k H (le_of_not_gt h),mul_zero]
theorem d3c6 (P H:ℕ) (B:Finset ℕ)
    (C:ℕ→Prop) [DecidablePred C]:
    d3c3 P H B=d3c3 P H (B.filter C)+
      d3c3 P H (B.filter (fun k=>¬C k)):=by
  have h:=sum_filter_add_sum_filter_not B C
    (fun k=> d234 (P:ℝ) (k:ℝ)*d371 P k H)
  exact h.symm
end N62

namespace Nc5
open Finset N62 N55
theorem d2bc (M H K:ℕ) (hp:(2*M+1).Prime)
    (hK:1≤ K) (hKU:K≤2*M) (C:ℕ→Prop) [DecidablePred C]:
    |d3c0 M|≤
      |d3be (2*M+1) H ((Ioc 1 K).filter Odd)|+
      |d3be (2*M+1) H ((Ioc K (2*M)).filter Odd)|+
      |d3c3 (2*M+1) H ((((Ioc 1 (2*M)).filter Odd).filter (fun k=> H< k)).filter C)|+
      |d3c3 (2*M+1) H ((((Ioc 1 (2*M)).filter Odd).filter (fun k=> H< k)).filter (fun k=>¬C k))|:=by
  rw [d3c2 M H hp,d3bf _ _ K _ hK hKU,
    d3c4,d3c6 _ _ _ C]
  have h1:=abs_add_le (d3be (2*M+1) H ((Ioc 1 K).filter Odd))
    (d3be (2*M+1) H ((Ioc K (2*M)).filter Odd))
  have h2:=abs_add_le
    (d3c3 (2*M+1) H ((((Ioc 1 (2*M)).filter Odd).filter (fun k=> H< k)).filter C))
    (d3c3 (2*M+1) H ((((Ioc 1 (2*M)).filter Odd).filter (fun k=> H< k)).filter (fun k=>¬C k)))
  have h3:=abs_add_le
    (d3be (2*M+1) H ((Ioc 1 K).filter Odd)+
      d3be (2*M+1) H ((Ioc K (2*M)).filter Odd))
    (d3c3 (2*M+1) H ((((Ioc 1 (2*M)).filter Odd).filter (fun k=> H< k)).filter C)+
      d3c3 (2*M+1) H ((((Ioc 1 (2*M)).filter Odd).filter (fun k=> H< k)).filter (fun k=>¬C k)))
  linarith only [h1,h2,h3]
end Nc5

namespace N89
open Finset
theorem d364 {G:Type*} [AddCommMonoid G]
    (N d:ℕ) (hd:0< d) (F:ℕ→G):
    (∑n∈(Ioc 0 N).filter (fun n=> d∣n),F n)=
      ∑m∈Ioc 0 (N/d),F (m*d):=by
  classical
  symm
  refine sum_bij (fun m _=> m*d) ?_ ?_ ?_ ?_
  · intro m hm
    obtain ⟨hm0,hmN⟩:=mem_Ioc.mp hm
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hm0 hd,
      (Nat.le_div_iff_mul_le hd).mp hmN⟩,dvd_mul_left d m⟩
  · intro m hm r hr h
    exact Nat.eq_of_mul_eq_mul_right hd h
  · intro n hn
    obtain ⟨hnN,hdn⟩:=mem_filter.mp hn
    obtain ⟨hn0,hnLE⟩:=mem_Ioc.mp hnN
    refine ⟨n/d,mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hn0 hdn) hd,
      Nat.div_le_div_right hnLE⟩,Nat.div_mul_cancel hdn⟩
  · intro m hm
    rfl
end N89

namespace N90
open Finset N89
variable {F:Type*} [Field F]
def d1b6 (ψ:AddChar F ℂ) (a:F) (N:ℕ):ℂ:=
  ∑n∈Ioc 0 N,ψ (a*(n:F)⁻¹)
noncomputable def d21b (ψ:AddChar F ℂ) (a:F) (N:ℕ):ℂ:=by
  classical
  exact ∑n∈(Ioc 0 N).filter Odd,ψ (a*(n:F)⁻¹)
noncomputable def d21a (ψ:AddChar F ℂ) (a:F) (L U:ℕ):ℂ:=by
  classical
  exact ∑n∈(Ioc L U).filter Odd,ψ (a*(n:F)⁻¹)
theorem dcc (ψ:AddChar F ℂ) (a:F) (N:ℕ):
    (∑n∈(Ioc 0 N).filter (fun n=>2∣n),ψ (a*(n:F)⁻¹))=
      d1b6 ψ (a*(2:F)⁻¹) (N/2):=by
  rw [d364 N 2 (by omega)]
  unfold d1b6
  apply sum_congr rfl
  intro n hn
  congr 1
  rw [Nat.cast_mul,mul_inv_rev]
  ring
theorem d229 (ψ:AddChar F ℂ) (a:F) (N:ℕ):
    d21b ψ a N=d1b6 ψ a N-d1b6 ψ (a*(2:F)⁻¹) (N/2):=by
  classical
  have h:=sum_filter_add_sum_filter_not (Ioc 0 N) Odd (fun n=> ψ (a*(n:F)⁻¹))
  simp only [Nat.not_odd_iff_even,even_iff_two_dvd] at h
  rw [dcc] at h
  change d21b ψ a N+d1b6 ψ (a*(2:F)⁻¹) (N/2)=d1b6 ψ a N at h
  linear_combination h
theorem d225 (ψ:AddChar F ℂ) (a:F) (L U:ℕ) (hLU:L≤ U):
    d21a ψ a L U=d21b ψ a U-d21b ψ a L:=by
  classical
  have h:=sum_Ioc_consecutive (fun n=> if Odd n then ψ (a*(n:F)⁻¹) else 0)
    (Nat.zero_le L) hLU
  simp only [←sum_filter] at h
  change d21b ψ a L+d21a ψ a L U=d21b ψ a U at h
  linear_combination h
end N90

namespace Nf
open Finset N10 N48
variable {A F:Type*} [Fintype A] [Field F] [Fintype F] [DecidableEq F]
noncomputable def d393 (w:A→ℂ) {k:ℕ} (x:Fin k→A):ℂ:=∏i,w (x i)
def d391 (v:A→F) {k:ℕ} (x:Fin k→A):F:=∑i,v (x i)
lemma d395 (w:A→ℂ) (k:ℕ) (x:Fin k→A) (q:A):
    d393 w (Fin.snoc x q)=d393 w x*w q:=by
  unfold d393
  rw [Fin.prod_univ_castSucc]
  simp
lemma d392 (v:A→F) (k:ℕ) (x:Fin k→A) (q:A):
    d391 v (Fin.snoc x q)=d391 v x+v q:=by
  unfold d391
  rw [Fin.sum_univ_castSucc]
  simp
theorem d399 (v:A→F) (w:A→ℂ) (ψ:AddChar F ℂ)
    (a:F) (k:ℕ):
    (∑x:Fin k→A,d393 w x*ψ (a*d391 v x))=
      (∑q:A,w q*ψ (a*v q))^k:=by
  classical
  induction k with
  | zero=> simp [d393,d391]
  | succ k ih=>
    calc
      (∑x:Fin (k+1)→A,d393 w x*ψ (a*d391 v x))=
          ∑qx:A×(Fin k→A),
            d393 w (Fin.snoc qx.2 qx.1)*ψ (a*d391 v (Fin.snoc qx.2 qx.1)):=by
        symm
        apply Fintype.sum_equiv (Fin.snocEquiv (fun _:Fin (k+1)=> A))
        intro qx
        rfl
      _=∑q:A,(∑x:Fin k→A,d393 w x*ψ (a*d391 v x))*(w q*ψ (a*v q)):=by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro q hq
        rw [sum_mul]
        apply sum_congr rfl
        intro x hx
        rw [d395,d392,mul_add,AddChar.map_add_eq_mul]
        ring
      _=(∑q:A,w q*ψ (a*v q))^k*(∑q:A,w q*ψ (a*v q)):=by
        rw [ih,←mul_sum]
      _=(∑q:A,w q*ψ (a*v q))^(k+1):=(pow_succ _ _).symm
lemma d394 (w:A→ℂ) (hw:∀q,‖w q‖≤1)
    (k:ℕ) (x:Fin k→A):‖d393 w x‖≤1:=by
  unfold d393
  rw [Complex.norm_prod]
  exact Finset.prod_le_one (fun i hi=> norm_nonneg _) (fun i hi=> hw (x i))
theorem d66 (v:A→F) (w:A→ℂ) (ψ:AddChar F ℂ)
    (hψ:ψ≠1) (hw:∀q,‖w q‖≤1) (k:ℕ):
    (∑a:F,‖∑q:A,w q*ψ (a*v q)‖^(2*k))≤
      (Fintype.card F:ℝ)*(d300 (univ:Finset (Fin k→A)) (d391 v):ℝ):=by
  classical
  have h:=d3ca (univ:Finset (Fin k→A))
    (d391 v) (d393 w) ψ hψ (fun x hx=> d394 w hw k x)
  have hid:∀a:F,‖d3c7 (univ:Finset (Fin k→A)) (d391 v) (d393 w) ψ a‖^2=
      ‖∑q:A,w q*ψ (a*v q)‖^(2*k):=by
    intro a
    change ‖∑x:Fin k→A,d393 w x*ψ (a*d391 v x)‖^2=_
    rw [d399,norm_pow,←pow_mul,Nat.mul_comm k 2]
  simpa only [hid] using h
end Nf

namespace Nd
open Finset
noncomputable def d34 (z:ℂ):ℂ:=(starRingEnd ℂ) z/(‖z‖:ℂ)
theorem d36 (z:ℂ):‖d34 z‖≤1:=by
  by_cases hz:z=0
  · simp [d34,hz]
  · have hn:‖z‖≠0:=norm_ne_zero_iff.mpr hz
    simp [d34,norm_div,Complex.norm_conj,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z),hn]
theorem d35 (z:ℂ):d34 z*z=(‖z‖:ℂ):=by
  by_cases hz:z=0
  · simp [hz]
  · have hn:(‖z‖:ℂ)≠0:=Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    calc
      d34 z*z=(z*((starRingEnd ℂ) z))/(‖z‖:ℂ):=by unfold d34;ring
      _=(‖z‖:ℂ)^2/(‖z‖:ℂ):=by rw [RCLike.mul_conj];rfl
      _=(‖z‖:ℂ):=by field_simp [hn]
theorem d261 (z:ℂ) (k:ℕ):
    d34 (z^k)*z^k=((‖z‖^k:ℝ):ℂ):=by
  rw [d35,norm_pow]
theorem d367 (X:Type*) [Fintype X] (f:X→ℝ)
    (hf:∀x,0≤ f x) (k:ℕ) (hk:0< k):
    (∑x,f x)^k≤(Fintype.card X:ℝ)^(k-1)*∑x,f x^k:=by
  have he:k=(k-1)+1:=by omega
  simpa only [←he,card_univ] using
    (pow_sum_le_card_mul_sum_pow (s:=(univ:Finset X)) (f:=f) (fun x hx=> hf x) (k-1))
end Nd

namespace N7
open Finset N10 Nf
open Nd
variable {A B F:Type*} [Fintype A] [Fintype B]
variable [Field F] [Fintype F] [DecidableEq F]
noncomputable def d27 (u:A→F) (v:B→F) (alpha:A→ℂ)
    (beta:B→ℂ) (ψ:AddChar F ℂ) (a:F):ℂ:=
  ∑x:A,alpha x*(∑y:B,beta y*ψ (a*u x*v y))
lemma d139 (u:A→F) (v:B→F) (alpha:A→ℂ) (beta:B→ℂ)
    (ψ:AddChar F ℂ) (a:F) (halpha:∀x,‖alpha x‖≤1) (l:ℕ) (hl:0< l):
    ‖d27 u v alpha beta ψ a‖^l≤(Fintype.card A:ℝ)^(l-1)*
      ∑x:A,‖∑y:B,beta y*ψ (a*u x*v y)‖^l:=by
  have hnorm:‖d27 u v alpha beta ψ a‖≤
      ∑x:A,‖∑y:B,beta y*ψ (a*u x*v y)‖:=by
    unfold d27
    refine (norm_sum_le _ _).trans (sum_le_sum (fun x hx=>?_))
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (halpha x)
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm l).trans
    (d367 A (fun x=>‖∑y:B,beta y*ψ (a*u x*v y)‖)
      (fun x=> norm_nonneg _) l hl)
lemma d262 (H:A→ℂ) (l:ℕ):
    (((∑x:A,‖H x‖^l):ℝ):ℂ)=
      ∑x:A,d34 ((H x)^l)*(H x)^l:=by
  rw [Complex.ofReal_sum]
  apply sum_congr rfl
  intro x hx
  exact (d261 (H x) l).symm
lemma d263 (u:A→F) (v:B→F) (beta:B→ℂ)
    (sigma:A→ℂ) (ψ:AddChar F ℂ) (a:F) (l:ℕ):
    (∑x:A,sigma x*(∑y:B,beta y*ψ (a*u x*v y))^l)=
      ∑y:Fin l→B,d393 beta y*
        d3c7 univ u sigma ψ (a*d391 v y):=by
  calc
    (∑x:A,sigma x*(∑y:B,beta y*ψ (a*u x*v y))^l)=
        ∑x:A,∑y:Fin l→B,sigma x*(d393 beta y*ψ ((a*u x)*d391 v y)):=by
      apply sum_congr rfl
      intro x hx
      rw [←d399 v beta ψ (a*u x) l,mul_sum]
    _=∑y:Fin l→B,d393 beta y*
        d3c7 univ u sigma ψ (a*d391 v y):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro y hy
      unfold d3c7
      rw [mul_sum]
      apply sum_congr rfl
      intro x hx
      have harg:(a*u x)*d391 v y=(a*d391 v y)*u x:=by ring
      rw [harg]
      ring
theorem d13f (u:A→F) (v:B→F) (alpha:A→ℂ) (beta:B→ℂ)
    (ψ:AddChar F ℂ) (a:F) (halpha:∀x,‖alpha x‖≤1)
    (hbeta:∀y,‖beta y‖≤1) (l:ℕ) (hl:0< l):
    ∃sigma:A→ℂ,(∀x,‖sigma x‖≤1) ∧
      ‖d27 u v alpha beta ψ a‖^l≤(Fintype.card A:ℝ)^(l-1)*
        ∑y:Fin l→B,‖d3c7 univ u sigma ψ (a*d391 v y)‖:=by
  let H:A→ℂ:=fun x=>∑y:B,beta y*ψ (a*u x*v y)
  let sigma:A→ℂ:=fun x=> d34 ((H x)^l)
  refine ⟨sigma,(fun x=> d36 _),?_⟩
  have hn:0≤∑x:A,‖H x‖^l:=sum_nonneg (fun x hx=> pow_nonneg (norm_nonneg _) _)
  have hs:((∑x:A,‖H x‖^l:ℝ):ℂ)=
      ∑y:Fin l→B,d393 beta y*
        d3c7 univ u sigma ψ (a*d391 v y):=by
    rw [d262]
    exact d263 u v beta sigma ψ a l
  have hsum:(∑x:A,‖H x‖^l)≤
      ∑y:Fin l→B,‖d3c7 univ u sigma ψ (a*d391 v y)‖:=by
    calc
      (∑x:A,‖H x‖^l)=‖((∑x:A,‖H x‖^l:ℝ):ℂ)‖:=(Complex.norm_of_nonneg hn).symm
      _=‖∑y:Fin l→B,d393 beta y*
          d3c7 univ u sigma ψ (a*d391 v y)‖:=congrArg norm hs
      _≤∑y:Fin l→B,‖d393 beta y*
          d3c7 univ u sigma ψ (a*d391 v y)‖:=norm_sum_le _ _
      _≤∑y:Fin l→B,‖d3c7 univ u sigma ψ (a*d391 v y)‖:=by
        apply sum_le_sum
        intro y hy
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (d394 beta hbeta l y)
  exact (d139 u v alpha beta ψ a halpha l hl).trans
    (mul_le_mul_of_nonneg_left hsum (pow_nonneg (Nat.cast_nonneg _) _))
end N7

namespace N44
open Finset
def d10e {α G:Type*} [Fintype α] [DecidableEq G] (F:α→G) (z:G):ℕ:=
  ∑a:α,if F a=z then 1 else 0
def d24a {α G:Type*} [Fintype α] [DecidableEq G] (F:α→G):ℕ:=
  ∑a:α,∑b:α,if F a=F b then 1 else 0
lemma d19f {G:Type*} [Fintype G] [DecidableEq G] (a b:G):
    (∑z:G,(if a=z then 1 else 0)*(if b=z then 1 else 0):ℕ)=
      if a=b then 1 else 0:= by
  classical
  rw [sum_eq_single a]
  · by_cases h:a=b
    · simp [h]
    · simp [h,Ne.symm h]
  · intro z hz hza
    simp [Ne.symm hza]
  · intro ha
    exact (ha (mem_univ a)).elim
theorem d111 {α G:Type*} [Fintype α] [Fintype G]
    [DecidableEq G] (F:α→G):
    (∑z:G,(d10e F z)^2)=d24a F:= by
  classical
  unfold d10e d24a
  calc
    (∑z:G,(∑a:α,if F a=z then 1 else 0)^2)=
        ∑z:G,∑a:α,∑b:α,(if F a=z then 1 else 0)*(if F b=z then 1 else 0):= by
      apply sum_congr rfl
      intro z hz
      rw [pow_two,sum_mul_sum]
    _=∑a:α,∑b:α,∑z:G,(if F a=z then 1 else 0)*(if F b=z then 1 else 0):= by
      rw [sum_comm]
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
    _=∑a:α,∑b:α,if F a=F b then 1 else 0:= by
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      exact d19f (F a) (F b)
end N44

namespace N3d
open Finset N44
theorem d2a9 {X G:Type*} [Fintype X] [Fintype G] [DecidableEq G]
    (v:X→G) (h:G→ℝ):
    (∑z:G,(d10e v z:ℝ)*h z)=∑x:X,h (v x):=by
  classical
  simp only [d10e,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp
theorem d112 {X G:Type*} [Fintype X] [Fintype G] [DecidableEq G]
    (v:X→G) (h:G→ℝ):
    (∑x:X,h (v x))^2≤(d24a v:ℝ)*(∑z:G,(h z)^2):=by
  rw [←d2a9 v h]
  have hCS:=sum_mul_sq_le_sq_mul_sq (univ:Finset G)
    (fun z=>(d10e v z:ℝ)) h
  have hE:(∑z:G,(d10e v z:ℝ)^2)=(d24a v:ℝ):=by
    exact_mod_cast d111 v
  simpa only [hE] using hCS
end N3d

namespace N6
open Finset N10 Nf
open Nd N7
open N3d N44 N48
variable {A B F:Type*} [Fintype A] [Fintype B]
variable [Field F] [Fintype F] [DecidableEq F]
lemma d2e9 (u:A→F) (sigma:A→ℂ) (ψ:AddChar F ℂ)
    (hψ:ψ≠1) (hsigma:∀x,‖sigma x‖≤1) (a:F) (ha:a≠0) (k:ℕ):
    (∑z:F,‖d3c7 univ u sigma ψ (a*z)‖^(2*k))≤
      (Fintype.card F:ℝ)*(d24a (d391 (k:=k) u):ℝ):=by
  calc
    (∑z:F,‖d3c7 univ u sigma ψ (a*z)‖^(2*k))=
        ∑z:F,‖d3c7 univ u sigma ψ z‖^(2*k):=by
      apply Fintype.sum_equiv (Equiv.mulLeft₀ a ha)
      intro z
      rfl
    _≤(Fintype.card F:ℝ)*(d24a (d391 (k:=k) u):ℝ):=by
      exact d66 u sigma ψ hψ hsigma k
theorem d29 (u:A→F) (v:B→F)
    (alpha:A→ℂ) (beta:B→ℂ) (ψ:AddChar F ℂ) (hψ:ψ≠1)
    (a:F) (ha:a≠0) (halpha:∀x,‖alpha x‖≤1) (hbeta:∀y,‖beta y‖≤1)
    (k l:ℕ) (hk:0< k) (hl:0< l):
    ‖d27 u v alpha beta ψ a‖^(2*k*l)≤
      ((Fintype.card A:ℝ)^((l-1)*k)*(Fintype.card B:ℝ)^(l*(k-1)))^2*
        ((Fintype.card F:ℝ)*(d24a (d391 (k:=k) u):ℝ)*
          (d24a (d391 (k:=l) v):ℝ)):=by
  obtain ⟨sigma,hsigma,hfirst⟩:=d13f u v alpha beta ψ a halpha hbeta l hl
  let C:ℝ:=(Fintype.card A:ℝ)^((l-1)*k)*(Fintype.card B:ℝ)^(l*(k-1))
  let f:F→ℝ:=fun z=>‖d3c7 univ u sigma ψ (a*z)‖
  let T:ℝ:=∑y:Fin l→B,(f (d391 v y))^k
  have hC:0≤ C:=by dsimp [C];positivity
  have hJ:=d367 (Fin l→B) (fun y=> f (d391 v y))
    (fun y=> norm_nonneg _) k hk
  have hcard:(Fintype.card (Fin l→B):ℝ)=(Fintype.card B:ℝ)^l:=by simp
  have hp:‖d27 u v alpha beta ψ a‖^(l*k)≤ C*T:=by
    have hpow:=pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hfirst k
    rw [←pow_mul,mul_pow] at hpow
    rw [hcard] at hJ
    calc
      ‖d27 u v alpha beta ψ a‖^(l*k)≤
          ((Fintype.card A:ℝ)^(l-1))^k*
            (∑y:Fin l→B,f (d391 v y))^k:=hpow
      _≤((Fintype.card A:ℝ)^(l-1))^k*
          (((Fintype.card B:ℝ)^l)^(k-1)*T):=
        mul_le_mul_of_nonneg_left hJ (pow_nonneg (pow_nonneg (Nat.cast_nonneg _) _) _)
      _=C*T:=by dsimp [C];rw [←pow_mul,←pow_mul];ring
  have hCS:T^2≤(d24a (d391 (k:=l) v):ℝ)*
      (∑z:F,(f z)^(2*k)):=by
    have h:=d112 (d391 (k:=l) v) (fun z=>(f z)^k)
    simpa only [T,←pow_mul,show k*2=2*k by omega] using h
  have hM:(∑z:F,(f z)^(2*k))≤
      (Fintype.card F:ℝ)*(d24a (d391 (k:=k) u):ℝ):=
    d2e9 u sigma ψ hψ hsigma a ha k
  calc
    ‖d27 u v alpha beta ψ a‖^(2*k*l)=
        (‖d27 u v alpha beta ψ a‖^(l*k))^2:=by
      rw [←pow_mul]
      congr 1
      ring
    _≤(C*T)^2:=pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) hp 2
    _=C^2*T^2:=mul_pow _ _ _
    _≤ C^2*((d24a (d391 (k:=l) v):ℝ)*(∑z:F,(f z)^(2*k))):=
      mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
    _≤ C^2*((d24a (d391 (k:=l) v):ℝ)*
        ((Fintype.card F:ℝ)*(d24a (d391 (k:=k) u):ℝ))):=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hM (Nat.cast_nonneg _)) (sq_nonneg _)
    _=C^2*((Fintype.card F:ℝ)*(d24a (d391 (k:=k) u):ℝ)*
        (d24a (d391 (k:=l) v):ℝ)):=by ring
theorem d28 (u:A→F) (v:B→F)
    (alpha:A→ℂ) (beta:B→ℂ) (ψ:AddChar F ℂ) (hψ:ψ≠1)
    (a:F) (ha:a≠0) (halpha:∀x,‖alpha x‖≤1) (hbeta:∀y,‖beta y‖≤1)
    (k l:ℕ) (hk:0< k) (hl:0< l):
    ‖d27 u v alpha beta ψ a‖^(2*k*l)≤
      (Fintype.card F:ℝ)*(Fintype.card A:ℝ)^(2*k*l-2*k)*
        (Fintype.card B:ℝ)^(2*k*l-2*l)*
        (d24a (d391 (k:=k) u):ℝ)*(d24a (d391 (k:=l) v):ℝ):=by
  have h:=d29 u v alpha beta ψ hψ a ha halpha hbeta k l hk hl
  have hA:((l-1)*k)*2=2*k*l-2*k:=by
    rw [Nat.sub_mul,Nat.one_mul,Nat.sub_mul]
    congr 1 <;> ring
  have hB:(l*(k-1))*2=2*k*l-2*l:=by
    rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul]
    congr 1 <;> ring
  rw [mul_pow,←pow_mul,←pow_mul,hA,hB] at h
  convert h using 1 <;> ring
end N6

namespace N4a
open Finset
def d390 {ι A G:Type*} [Fintype ι] [AddCommGroup G]
    (v:A→G) (x:ι→A):G:= ∑i,v (x i)
def d233 {X G:Type*} [Fintype X] [DecidableEq G] (F:X→G):ℕ:=
  ∑x:X,∑y:X,if F x=F y then 1 else 0
end N4a

namespace Nbc
open Finset
def d4f (S:Finset ℕ) (q:ℕ):ℕ:= ∏r∈S.erase q,r
lemma d55 (S:Finset ℕ) {q:ℕ} (hq:q∈S):
    q*d4f S q=∏r∈S,r:= by
  exact mul_prod_erase S (fun r:ℕ=> r) hq
lemma d4a (S:Finset ℕ) (c:ℕ→ℤ)
    (hp:∀q∈S,q.Prime) (hrel:(∑q∈S,(c q:ℚ)/(q:ℚ))=0):
    (∑q∈S,c q*(d4f S q:ℤ))=0:= by
  have hh:((∑q∈S,c q*(d4f S q:ℤ):ℤ):ℚ)=
      ((∏r∈S,r:ℕ):ℚ)*(∑q∈S,(c q:ℚ)/(q:ℚ)):= by
    rw [Int.cast_sum,mul_sum]
    simp only [Int.cast_mul,Int.cast_natCast]
    apply sum_congr rfl
    intro q hq
    have hq0:(q:ℚ)≠0:= by exact_mod_cast (hp q hq).ne_zero
    have hf:((∏r∈S,r:ℕ):ℚ)=(q:ℚ)*(d4f S q:ℚ):= by
      exact_mod_cast (d55 S hq).symm
    rw [hf]
    field_simp [hq0] <;> ring
  rw [hrel,mul_zero] at hh
  exact_mod_cast hh
lemma d56 (S:Finset ℕ) {q:ℕ} (hq:q∈S)
    (hp:∀r∈S,r.Prime):(d4f S q:ZMod q)≠0:= by
  let:Fact q.Prime:=⟨hp q hq⟩
  rw [d4f,Nat.cast_prod]
  apply prod_ne_zero_iff.mpr
  intro r hr hz
  have hd:q∣r:= (ZMod.natCast_eq_zero_iff r q).mp hz
  rcases (Nat.dvd_prime (hp r (mem_of_mem_erase hr))).mp hd with h1|heq
  · exact (hp q hq).ne_one h1
  · exact (mem_erase.mp hr).1 heq.symm
lemma d4c (S:Finset ℕ) (c:ℕ→ℤ) {q:ℕ} (hq:q∈S)
    (hp:∀r∈S,r.Prime) (hrel:(∑r∈S,(c r:ℚ)/(r:ℚ))=0):
    (q:ℤ)∣c q:= by
  let:Fact q.Prime:=⟨hp q hq⟩
  have hc:=d4a S c hp hrel
  have hM:(∑r∈S,(c r:ZMod q)*(d4f S r:ZMod q))=0:= by
    have he:=congrArg (fun z:ℤ=>(z:ZMod q)) hc
    simpa only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_zero] using he
  have ho:(∑r∈S.erase q,(c r:ZMod q)*(d4f S r:ZMod q))=0:= by
    apply sum_eq_zero
    intro r hr
    have hm:q∈S.erase r:= mem_erase.mpr ⟨(mem_erase.mp hr).1.symm,hq⟩
    have hd:q∣d4f S r:= dvd_prod_of_mem (fun x:ℕ=> x) hm
    have hz:(d4f S r:ZMod q)=0:= (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [hz,mul_zero]
  have hsplit:=sum_erase_add S (fun r=>(c r:ZMod q)*(d4f S r:ZMod q)) hq
  rw [←hsplit,ho,zero_add] at hM
  have hz:(c q:ZMod q)=0:= (mul_eq_zero.mp hM).resolve_right (d56 S hq hp)
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (c q) q).mp hz
end Nbc

namespace Nba
open Finset
open Nbc
def d2ad (A:Multiset ℕ):ℚ:= (A.map (fun q:ℕ=>(1:ℚ)/(q:ℚ))).sum
lemma d2b8 (A:Multiset ℕ) (S:Finset ℕ) (hS:A.toFinset⊆S):
    d2ad A=∑q∈S,(A.count q:ℚ)/(q:ℚ):= by
  classical
  unfold d2ad
  rw [sum_multiset_map_count]
  calc
    (∑q∈A.toFinset,A.count q • ((1:ℚ)/(q:ℚ)))=
        ∑q∈A.toFinset,(A.count q:ℚ)/(q:ℚ):= by
      apply sum_congr rfl
      intro q hq
      simp [nsmul_eq_mul,div_eq_mul_inv]
    _=∑q∈S,(A.count q:ℚ)/(q:ℚ):= by
      apply sum_subset hS
      intro q hq hnot
      have hn:q∉A:= by
        intro ha
        exact hnot (Multiset.mem_toFinset.mpr ha)
      simp [Multiset.count_eq_zero_of_notMem hn]
end Nba

namespace Nbb
open Finset Nbc
def numerator (S:Finset ℕ) (c:ℕ→ℤ):ℤ:=
  ∑q∈S,c q*(d4f S q:ℤ)
end Nbb

namespace Nb3
open Finset Nba Nbb
def d1ed (P:ℕ) [Fact P.Prime] (A:Multiset ℕ):ZMod P:=
  (A.map (fun q:ℕ=>(1:ZMod P)/(q:ZMod P))).sum
end Nb3

namespace Nb4
end Nb4

namespace Nb9
open Finset Nba Nbc
theorem d1ca (k:ℕ) (A B:Multiset ℕ)
    (hA:A.card≤ k) (hB:B.card≤ k)
    (hpA:∀q∈A,q.Prime) (hpB:∀q∈B,q.Prime)
    (heq:d2ad A=d2ad B) (q:ℕ) (hq:k< q):
    A.count q=B.count q:= by
  classical
  let S:=A.toFinset∪B.toFinset
  let c:ℕ→ℤ:=fun r=>(A.count r:ℤ)-(B.count r:ℤ)
  by_cases hmem:q∈S
  · have hp:∀r∈S,r.Prime:= by
      intro r hr
      rcases mem_union.mp hr with ha|hb
      · exact hpA r (Multiset.mem_toFinset.mp ha)
      · exact hpB r (Multiset.mem_toFinset.mp hb)
    have hrel:(∑r∈S,(c r:ℚ)/(r:ℚ))=0:= by
      simp only [c,Int.cast_sub,Int.cast_natCast,sub_div,sum_sub_distrib]
      rw [←d2b8 A S subset_union_left,
        ←d2b8 B S subset_union_right]
      exact sub_eq_zero.mpr heq
    have hd:=d4c S c hmem hp hrel
    have ha:= (Multiset.count_le_card q A).trans hA
    have hb:= (Multiset.count_le_card q B).trans hB
    have hdiff:(c q).natAbs≤ k:= by dsimp [c];omega
    have habs:(c q).natAbs<(q:ℤ).natAbs:= by simpa using hdiff.trans_lt hq
    have hz:=Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd habs
    dsimp [c] at hz
    omega
  · have ha:q∉A:= by
      intro hm
      exact hmem (mem_union.mpr (Or.inl (Multiset.mem_toFinset.mpr hm)))
    have hb:q∉B:= by
      intro hm
      exact hmem (mem_union.mpr (Or.inr (Multiset.mem_toFinset.mpr hm)))
    simp [Multiset.count_eq_zero_of_notMem ha,Multiset.count_eq_zero_of_notMem hb]
theorem d1cb (k:ℕ) (A B:Multiset ℕ)
    (hA:A.card≤ k) (hB:B.card≤ k)
    (hpA:∀q∈A,q.Prime) (hpB:∀q∈B,q.Prime)
    (heq:d2ad A=d2ad B) (q:ℕ)
    (hq:k< q) (hmem:q∈A):q∈B:= by
  apply Multiset.count_pos.mp
  rw [←d1ca k A B hA hB hpA hpB heq q hq]
  exact Multiset.count_pos.mpr hmem
end Nb9

namespace Nb8
open Finset Nba Nb9
def d38f {k:ℕ} (x:Fin k→ℕ):Multiset ℕ:=
  (univ:Finset (Fin k)).val.map x
lemma d397 {k:ℕ} (x:Fin k→ℕ):(d38f x).card=k:= by
  simp [d38f]
lemma d1e6 {k:ℕ} (x:Fin k→ℕ) (q:ℕ):
    q∈d38f x ↔ ∃i,x i=q:= by
  simp [d38f]
lemma d398 {k:ℕ} (x:Fin k→ℕ) (hx:∀i,(x i).Prime):
    ∀q∈d38f x,q.Prime:= by
  intro q hq
  obtain ⟨i,rfl⟩:=(d1e6 x q).mp hq
  exact hx i
def d3 (k:ℕ) (r:ℚ):Type:=
  {x:Fin k→ℕ // (∀i,(x i).Prime) ∧ d2ad (d38f x)=r}
def dc4 {k:ℕ} {r:ℚ} (a:d3 k r):Finset ℕ:=
  Icc 1 k ∪ (univ:Finset (Fin k)).image a.val
lemma dc5 {k:ℕ} {r:ℚ} (a:d3 k r):
    (dc4 a).card≤2*k:= by
  have hi:((univ:Finset (Fin k)).image a.val).card≤ k:= by
    simpa only [card_univ,Fintype.card_fin] using
      (card_image_le:((univ:Finset (Fin k)).image a.val).card≤(univ:Finset (Fin k)).card)
  have hc:(Icc 1 k).card=k:= by simp
  calc
    (dc4 a).card≤(Icc 1 k).card+((univ:Finset (Fin k)).image a.val).card:=
      card_union_le _ _
    _≤ k+k:= Nat.add_le_add (le_of_eq hc) hi
    _=2*k:= by omega
lemma d1e2 {k:ℕ} {r:ℚ} (a y:d3 k r) (i:Fin k):
    y.val i∈dc4 a:= by
  by_cases hs:y.val i≤ k
  · apply mem_union.mpr
    exact Or.inl (mem_Icc.mpr ⟨by have hp:=(y.property.1 i).pos;omega,hs⟩)
  · have hm:y.val i∈d38f y.val:= (d1e6 y.val _).mpr ⟨i,rfl⟩
    have ha:=d1cb k (d38f y.val) (d38f a.val)
      (le_of_eq (d397 y.val)) (le_of_eq (d397 a.val))
      (d398 y.val y.property.1) (d398 a.val a.property.1)
      (y.property.2.trans a.property.2.symm) (y.val i) (by omega) hm
    obtain ⟨j,hj⟩:=(d1e6 a.val _).mp ha
    exact mem_union.mpr (Or.inr (mem_image.mpr ⟨j,mem_univ j,hj⟩))
def code {k:ℕ} {r:ℚ} (a y:d3 k r):Fin k→↥(dc4 a):=
  fun i=>⟨y.val i,d1e2 a y i⟩
lemma d4b {k:ℕ} {r:ℚ} (a:d3 k r):
    Function.Injective (code a):= by
  intro x y h
  apply Subtype.ext
  funext i
  exact congrArg (fun f:Fin k→↥(dc4 a)=>(f i:ℕ)) h
theorem d110 (k:ℕ) (r:ℚ):Finite (d3 k r):= by
  classical
  by_cases hn:Nonempty (d3 k r)
  · let a:=Classical.choice hn
    exact Finite.of_injective (code a) (d4b a)
  · letI:IsEmpty (d3 k r):=⟨fun x=> hn ⟨x⟩⟩
    infer_instance
theorem d2a2 (k:ℕ) (r:ℚ):
    Nat.card (d3 k r)≤(2*k)^k:= by
  classical
  letI:Finite (d3 k r):=d110 k r
  letI:Fintype (d3 k r):=Fintype.ofFinite _
  by_cases hn:Nonempty (d3 k r)
  · let a:=Classical.choice hn
    calc
      Nat.card (d3 k r)=Fintype.card (d3 k r):=
        Nat.card_eq_fintype_card
      _≤ Fintype.card (Fin k→↥(dc4 a)):=
        Fintype.card_le_of_injective (code a) (d4b a)
      _=(dc4 a).card^k:= by simp
      _≤(2*k)^k:= Nat.pow_le_pow_left (dc5 a) k
  · letI:IsEmpty (d3 k r):=⟨fun x=> hn ⟨x⟩⟩
    simp [Nat.card_eq_fintype_card]
end Nb8

namespace Nb7
open Finset Nba Nb8
def d38d {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q):Fin k→ℕ:=
  fun i=>(x i:ℕ)
def d117 {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q):ℚ:=
  d2ad (d38f (d38d x))
def d29f (k:ℕ) (Q:Finset ℕ):ℕ:=
  ∑x:Fin k→↥Q,∑y:Fin k→↥Q,if d117 x=d117 y then 1 else 0
lemma d38e (k:ℕ) (Q:Finset ℕ):
    Function.Injective (d38d (k:=k) (Q:=Q)):= by
  intro x y h
  funext i
  apply Subtype.ext
  exact congrFun h i
lemma d1dd (k:ℕ) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime) (x:Fin k→↥Q):
    (∑y:Fin k→↥Q,if d117 x=d117 y then 1 else 0)≤(2*k)^k:= by
  classical
  let S:=(univ:Finset (Fin k→↥Q)).filter (fun y=> d117 x=d117 y)
  let f:↥S→d3 k (d117 x):=fun y=>
    ⟨d38d y.val,⟨(fun i=> hp _ (y.val i).property),(mem_filter.mp y.property).2.symm⟩⟩
  have hf:Function.Injective f:= by
    intro y z he
    apply Subtype.ext
    apply d38e k Q
    exact congrArg Subtype.val he
  letI:Finite (d3 k (d117 x)):=d110 _ _
  letI:Fintype (d3 k (d117 x)):=Fintype.ofFinite _
  have hc:S.card≤(2*k)^k:= by
    calc
      S.card=Fintype.card ↥S:= (Fintype.card_coe S).symm
      _≤ Fintype.card (d3 k (d117 x)):=
        Fintype.card_le_of_injective f hf
      _=Nat.card (d3 k (d117 x)):= Nat.card_eq_fintype_card.symm
      _≤(2*k)^k:= d2a2 _ _
  have he:S.card=(∑y:Fin k→↥Q,if d117 x=d117 y then 1 else 0):= by
    change ((univ:Finset (Fin k→↥Q)).filter (fun y=> d117 x=d117 y)).card=_
    rw [card_eq_sum_ones,sum_filter]
  rw [←he]
  exact hc
theorem d2a1 (k:ℕ) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime):d29f k Q≤(2*k)^k*Q.card^k:= by
  unfold d29f
  calc
    _≤∑x:Fin k→↥Q,(2*k)^k:= by
      apply sum_le_sum
      intro x hx
      exact d1dd k Q hp x
    _=(2*k)^k*Q.card^k:= by simp [Nat.mul_comm]
end Nb7

namespace Nb2
open Finset Nba Nb8
open Nb7 Nb3 Nb4
def d1ee (P:ℕ) [Fact P.Prime] {k:ℕ} {Q:Finset ℕ}
    (x:Fin k→↥Q):ZMod P:=
  d1ed P (d38f (d38d x))
def d1eb (P k:ℕ) [Fact P.Prime] (Q:Finset ℕ):ℕ:=
  ∑x:Fin k→↥Q,∑y:Fin k→↥Q,if d1ee P x=d1ee P y then 1 else 0
end Nb2

namespace Nbe
open Finset Nb2 Nb3
open Nb7 Nb8
open N4a
def d2ac (P:ℕ) [Fact P.Prime] {Q:Finset ℕ} (q:↥Q):ZMod P:=
  ((q:ℕ):ZMod P)⁻¹
lemma d3ad (P:ℕ) [Fact P.Prime] {k:ℕ} {Q:Finset ℕ}
    (x:Fin k→↥Q):d390 (d2ac P) x=d1ee P x:= by
  symm
  unfold d1ee d1ed d38f d38d d390 d2ac
  rw [Multiset.map_map]
  simp only [Function.comp_def,one_div]
  rfl
lemma d3ac (P k:ℕ) [Fact P.Prime] (Q:Finset ℕ):
    d233 (d390 (ι:=Fin k) (d2ac (Q:=Q) P))=d1eb P k Q:= by
  classical
  unfold d233 d1eb
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y hy
  rw [d3ad,d3ad]
lemma d283 (N:ℕ) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ q≤ N):Q.card≤ N:= by
  have hsub:Q⊆Icc 1 N:= by
    intro q hq
    exact mem_Icc.mpr ⟨(hp q hq).1.pos,(hp q hq).2⟩
  have h:=card_le_card hsub
  simpa only [Nat.card_Icc,Nat.add_sub_cancel] using h
end Nbe

namespace N79
def d19d (P:ℕ) (lam:ℤ) (z:ℤ×ℤ):Prop:= (P:ℤ)∣lam*z.1-z.2
def det (x y:ℤ×ℤ):ℤ:=x.1*y.2-x.2*y.1
def d3ba (U V:ℕ) (z:ℤ×ℤ):ℕ:=max (z.1.natAbs*V) (z.2.natAbs*U)
def inBox (U V:ℕ) (z:ℤ×ℤ):Prop:=z.1.natAbs≤ U ∧ z.2.natAbs≤ V
lemma d1cf (P:ℕ) (lam:ℤ) (x y:ℤ×ℤ)
    (hx:d19d P lam x) (hy:d19d P lam y):
    d19d P lam (x.1-y.1,x.2-y.2):= by
  rcases hx with ⟨a,ha⟩
  rcases hy with ⟨b,hb⟩
  refine ⟨a-b,?_⟩
  change lam*(x.1-y.1)-(x.2-y.2)=(P:ℤ)*(a-b)
  calc
    _=(lam*x.1-x.2)-(lam*y.1-y.2):=by ring
    _=(P:ℤ)*(a-b):=by rw [ha,hb];ring
lemma d1fc (P:ℕ) (lam:ℤ) (x y:ℤ×ℤ)
    (hx:d19d P lam x) (hy:d19d P lam y):(P:ℤ)∣det x y:= by
  rcases hx with ⟨a,ha⟩
  rcases hy with ⟨b,hb⟩
  refine ⟨a*y.1-b*x.1,?_⟩
  change x.1*y.2-x.2*y.1=(P:ℤ)*(a*y.1-b*x.1)
  calc
    _=(lam*x.1-x.2)*y.1-(lam*y.1-y.2)*x.1:=by ring
    _=(P:ℤ)*(a*y.1-b*x.1):=by rw [ha,hb];ring
lemma d1fd (P:ℕ) (lam:ℤ) (x y:ℤ×ℤ)
    (hx:d19d P lam x) (hy:d19d P lam y) (hne:det x y≠0):
    P≤(det x y).natAbs:= by
  have hd:P∣(det x y).natAbs:=by
    simpa only [Int.natAbs_natCast] using
      (Int.natAbs_dvd_natAbs.mpr (d1fc P lam x y hx hy))
  exact Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
lemma da9 (U V:ℕ) (z w:ℤ×ℤ) (hw:inBox U V w):
    (det z w).natAbs≤2*d3ba U V z:= by
  calc
    (det z w).natAbs≤(z.1*w.2).natAbs+(z.2*w.1).natAbs:=
      Int.natAbs_sub_le _ _
    _=z.1.natAbs*w.2.natAbs+z.2.natAbs*w.1.natAbs:=by simp only [Int.natAbs_mul]
    _≤ z.1.natAbs*V+z.2.natAbs*U:=
      Nat.add_le_add (Nat.mul_le_mul_left _ hw.2) (Nat.mul_le_mul_left _ hw.1)
    _≤ d3ba U V z+d3ba U V z:=
      Nat.add_le_add (le_max_left _ _) (le_max_right _ _)
    _=2*d3ba U V z:=by omega
lemma d3bb (U V:ℕ) (hU:0< U) (hV:0< V) (z:ℤ×ℤ):
    d3ba U V z=0 ↔ z=(0,0):= by
  constructor
  · intro h
    have ha:z.1.natAbs*V=0:=by have h':=le_max_left (z.1.natAbs*V) (z.2.natAbs*U);change _≤ d3ba U V z at h';omega
    have hb:z.2.natAbs*U=0:=by have h':=le_max_right (z.1.natAbs*V) (z.2.natAbs*U);change _≤ d3ba U V z at h';omega
    have hz1:z.1.natAbs=0:=(mul_eq_zero.mp ha).resolve_right (ne_of_gt hV)
    have hz2:z.2.natAbs=0:=(mul_eq_zero.mp hb).resolve_right (ne_of_gt hU)
    exact Prod.ext (Int.natAbs_eq_zero.mp hz1) (Int.natAbs_eq_zero.mp hz2)
  · rintro rfl
    simp [d3ba]
lemma d5b (z x y:ℤ×ℤ) (hz:z≠(0,0))
    (hx:det z x=0) (hy:det z y=0):det x y=0:= by
  have h1:z.1*det x y=0:=by
    calc
      _=x.1*det z y-y.1*det z x:=by unfold det;ring
      _=0:=by rw [hx,hy];ring
  have h2:z.2*det x y=0:=by
    calc
      _=x.2*det z y-y.2*det z x:=by unfold det;ring
      _=0:=by rw [hx,hy];ring
  by_contra hn
  exact hz (Prod.ext ((mul_eq_zero.mp h1).resolve_right hn) ((mul_eq_zero.mp h2).resolve_right hn))
theorem d101 (P U V:ℕ) (hP:0< P) (lam:ℤ):
    ∃z:ℤ×ℤ,d19d P lam z ∧ z≠(0,0) ∧
      ∀w:ℤ×ℤ,d19d P lam w→w≠(0,0)→d3ba U V z≤ d3ba U V w:= by
  classical
  have he:∃n:ℕ,∃z:ℤ×ℤ,d19d P lam z ∧ z≠(0,0) ∧ d3ba U V z=n:= by
    refine ⟨d3ba U V ((P:ℤ),0),((P:ℤ),0),?_,?_,rfl⟩
    · refine ⟨lam,?_⟩
      change lam*(P:ℤ)-0=(P:ℤ)*lam
      ring
    · simp [ne_of_gt hP]
  obtain ⟨z,hzl,hzn,hzw⟩:=Nat.find_spec he
  refine ⟨z,hzl,hzn,?_⟩
  intro w hwl hwn
  rw [hzw]
  exact Nat.find_min' he ⟨w,hwl,hwn,rfl⟩
end N79

namespace Nbf
open Finset Nbe N79
open Nb2 Nb3
open Nb7 Nb8 Nba
def da0 {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q):ℕ:=∏i,(x i:ℕ)
def numerator {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q):ℕ:=
  ∑i:Fin k,∏j∈(univ:Finset (Fin k)).erase i,(x j:ℕ)
def d285 {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q):ℤ×ℤ:=
  ((da0 x:ℤ),(numerator x:ℤ))
lemma da3 {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q)
    (hp:∀q∈Q,q.Prime):0< da0 x:=by
  exact prod_pos (fun i _=>(hp _ (x i).property).pos)
lemma da1 {k N:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q)
    (hb:∀q∈Q,q≤ N):da0 x≤ N^k:=by
  calc
    da0 x≤∏i:Fin k,N:=prod_le_prod' (fun i _=> hb _ (x i).property)
    _=N^k:=by simp
lemma d210 {k N:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q)
    (hb:∀q∈Q,q≤ N):numerator x≤ k*N^(k-1):=by
  unfold numerator
  calc
    (∑i:Fin k,∏j∈(univ:Finset (Fin k)).erase i,(x j:ℕ))≤∑i:Fin k,N^(k-1):=by
      apply sum_le_sum
      intro i hi
      calc
        (∏j∈(univ:Finset (Fin k)).erase i,(x j:ℕ))≤∏j∈(univ:Finset (Fin k)).erase i,N:=
          prod_le_prod' (fun j _=> hb _ (x j).property)
        _=N^(k-1):=by simp
    _=k*N^(k-1):=by simp
lemma d24c {k N:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q)
    (hb:∀q∈Q,q≤ N):inBox (N^k) (k*N^(k-1)) (d285 x):=by
  exact ⟨by simpa only [d285,Int.natAbs_natCast] using da1 x hb,
    by simpa only [d285,Int.natAbs_natCast] using d210 x hb⟩
lemma d113 {K:Type*} [Field K] {k:ℕ} (x:Fin k→K)
    (hnz:∀i,x i≠0):
    (∏i,x i)*(∑i,(x i)⁻¹)=∑i:Fin k,∏j∈(univ:Finset (Fin k)).erase i,x j:=by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  have hprod:(∏j:Fin k,x j)=x i*(∏j∈(univ:Finset (Fin k)).erase i,x j):=
    (mul_prod_erase univ x (mem_univ i)).symm
  rw [hprod]
  calc
    (x i*(∏j∈(univ:Finset (Fin k)).erase i,x j))*(x i)⁻¹=
        (∏j∈(univ:Finset (Fin k)).erase i,x j)*(x i*(x i)⁻¹):=by ring
    _=∏j∈(univ:Finset (Fin k)).erase i,x j:=by rw [mul_inv_cancel₀ (hnz i),mul_one]
lemma d39 {K:Type*} [Field K] {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q)
    (hnz:∀i,((x i:ℕ):K)≠0):
    (da0 x:K)*(∑i:Fin k,((x i:ℕ):K)⁻¹)=(numerator x:K):=by
  simpa only [da0,numerator,Nat.cast_prod,Nat.cast_sum] using
    d113 (fun i:Fin k=>((x i:ℕ):K)) hnz
lemma d2a4 {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q):
    d117 x=∑i:Fin k,((x i:ℕ):ℚ)⁻¹:=by
  unfold d117 d2ad d38f d38d
  rw [Multiset.map_map]
  simp only [Function.comp_def,one_div]
  rfl
lemma d2a3 {k:ℕ} {Q:Finset ℕ} (x:Fin k→↥Q)
    (hp:∀q∈Q,q.Prime):
    d117 x=(numerator x:ℚ)/(da0 x:ℚ):=by
  have hd:(da0 x:ℚ)≠0:=Nat.cast_ne_zero.mpr (ne_of_gt (da3 x hp))
  rw [d2a4]
  apply (eq_div_iff hd).2
  have hc:=d39 (K:=ℚ) x (fun i=> Nat.cast_ne_zero.mpr (hp _ (x i).property).ne_zero)
  simpa only [mul_comm] using hc
lemma dab {k:ℕ} {Q:Finset ℕ}
    (x y:Fin k→↥Q) (hp:∀q∈Q,q.Prime) (hdet:det (d285 x) (d285 y)=0):
    d117 x=d117 y:=by
  have hdx:(da0 x:ℚ)≠0:=Nat.cast_ne_zero.mpr (ne_of_gt (da3 x hp))
  have hdy:(da0 y:ℚ)≠0:=Nat.cast_ne_zero.mpr (ne_of_gt (da3 y hp))
  rw [d2a3 x hp,d2a3 y hp]
  apply (div_eq_div_iff hdx hdy).2
  change (da0 x:ℤ)*(numerator y:ℤ)-(numerator x:ℤ)*(da0 y:ℤ)=0 at hdet
  have hi:(numerator x:ℤ)*(da0 y:ℤ)=(numerator y:ℤ)*(da0 x:ℤ):=by nlinarith
  exact_mod_cast hi
lemma d1f4 (P k:ℕ) [Fact P.Prime] (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ q< P) (x:Fin k→↥Q) (b:ZMod P)
    (hx:d1ee P x=b):d19d P (b.val:ℤ) (d285 x):=by
  have hnz:∀i:Fin k,((x i:ℕ):ZMod P)≠0:=by
    intro i hz
    exact Nat.not_dvd_of_pos_of_lt (hp _ (x i).property).1.pos (hp _ (x i).property).2
      ((ZMod.natCast_eq_zero_iff _ P).mp hz)
  have hc:(da0 x:ZMod P)*d1ee P x=(numerator x:ZMod P):=by
    rw [←d3ad]
    exact d39 (K:=ZMod P) x hnz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ P).mp
  simp only [d285,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  rw [ZMod.natCast_zmod_val,←hx]
  apply sub_eq_zero.mpr
  simpa only [mul_comm] using hc
end Nbf

namespace Nb6
open Finset Nbf N79
open Nb2 Nb7 N48
def d1ec (P k:ℕ) [Fact P.Prime] (Q:Finset ℕ) (b:ZMod P):
    Finset (Fin k→↥Q):=univ.filter (fun x=> d1ee P x=b)
theorem d29a (P k:ℕ) [Fact P.Prime] (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime) (b:ZMod P)
    (hrank:¬∃u∈(d1ec P k Q b).image d285,
      ∃v∈(d1ec P k Q b).image d285,det u v≠0):
    (d1ec P k Q b).card≤(2*k)^k:=by
  classical
  by_cases he:d1ec P k Q b=∅
  · simpa only [he,card_empty] using (Nat.zero_le ((2*k)^k))
  obtain ⟨x,hx⟩:=nonempty_iff_ne_empty.mpr he
  let R:=(univ:Finset (Fin k→↥Q)).filter (fun y=> d117 x=d117 y)
  have hsub:d1ec P k Q b⊆R:=by
    intro y hy
    have hdet:det (d285 x) (d285 y)=0:=by
      by_contra hn
      exact hrank ⟨d285 x,mem_image_of_mem _ hx,d285 y,mem_image_of_mem _ hy,hn⟩
    exact mem_filter.mpr ⟨mem_univ _,dab x y hp hdet⟩
  have hR:R.card=(∑y:Fin k→↥Q,if d117 x=d117 y then 1 else 0):=by
    dsimp only [R]
    rw [card_eq_sum_ones,sum_filter]
  calc
    (d1ec P k Q b).card≤ R.card:=card_le_card hsub
    _≤(2*k)^k:=by rw [hR];exact d1dd k Q hp x
end Nb6

namespace N78
open N79
lemma d256 (U V:ℕ) (hU:0< U) (hV:0< V) (z d:ℤ×ℤ)
    (hz:z≠(0,0)) (hdet:det z d=0)
    (hdom:d3ba U V z=z.1.natAbs*V) (hmin:d3ba U V z≤ d3ba U V d):
    z.1.natAbs≤ d.1.natAbs:= by
  let T:=d3ba U V z
  let a:=z.1.natAbs
  let b:=z.2.natAbs
  have hT:0< T:=Nat.pos_of_ne_zero (fun ht=> hz ((d3bb U V hU hV z).mp ht))
  have hcol:a*d.2.natAbs=b*d.1.natAbs:=by
    have hi:z.1*d.2=z.2*d.1:=sub_eq_zero.mp hdet
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hi
  have hb:b*U≤ T:=le_max_right _ _
  by_contra hn
  have hgap:d.1.natAbs< a:=by omega
  have hsmall1:d.1.natAbs*V< T:=by
    change _< d3ba U V z
    rw [hdom]
    exact Nat.mul_lt_mul_of_pos_right hgap hV
  have hprod:a*(d.2.natAbs*U)≤ T*d.1.natAbs:=by
    calc
      a*(d.2.natAbs*U)=(a*d.2.natAbs)*U:=by ring
      _=(b*d.1.natAbs)*U:=by rw [hcol]
      _=(b*U)*d.1.natAbs:=by ring
      _≤ T*d.1.natAbs:=Nat.mul_le_mul_right _ hb
  have hstrict:T*d.1.natAbs< T*a:=Nat.mul_lt_mul_of_pos_left hgap hT
  have hmul:a*(d.2.natAbs*U)< a*T:=by
    simpa only [Nat.mul_comm] using hprod.trans_lt hstrict
  have hsmall2:d.2.natAbs*U< T:=by
    by_contra hnot
    have hrev:T≤ d.2.natAbs*U:=by omega
    have hm:=Nat.mul_le_mul_left a hrev
    omega
  have hsmall:d3ba U V d< T:=max_lt_iff.mpr ⟨hsmall1,hsmall2⟩
  omega
def flip (z:ℤ×ℤ):ℤ×ℤ:=(z.2,z.1)
lemma d3bc (U V:ℕ) (z:ℤ×ℤ):d3ba V U (flip z)=d3ba U V z:=by
  simp [d3ba,flip,Nat.max_comm]
lemma daa (z d:ℤ×ℤ):det (flip z) (flip d) = -det z d:=by
  unfold det flip
  ring
lemma d257 (U V:ℕ) (hU:0< U) (hV:0< V) (z d:ℤ×ℤ)
    (hz:z≠(0,0)) (hdet:det z d=0)
    (hdom:d3ba U V z=z.2.natAbs*U) (hmin:d3ba U V z≤ d3ba U V d):
    z.2.natAbs≤ d.2.natAbs:= by
  have hzflip:flip z≠(0,0):=by
    intro hf
    exact hz (Prod.ext (congrArg Prod.snd hf) (congrArg Prod.fst hf))
  have hdf:det (flip z) (flip d)=0:=by rw [daa,hdet,neg_zero]
  have hdomf:d3ba V U (flip z)=(flip z).1.natAbs*U:=by
    rw [d3bc]
    exact hdom
  have hmf:d3ba V U (flip z)≤ d3ba V U (flip d):=by
    simpa only [d3bc] using hmin
  exact d256 V U hV hU (flip z) (flip d) hzflip hdf hdomf hmf
lemma dad (x y:ℤ×ℤ) (hne:x≠y):(x.1-y.1,x.2-y.2)≠(0,0):=by
  intro h
  exact hne (Prod.ext (sub_eq_zero.mp (congrArg Prod.fst h))
    (sub_eq_zero.mp (congrArg Prod.snd h)))
lemma d2e2 (z x y:ℤ×ℤ) (h:det z x=det z y):
    det z (x.1-y.1,x.2-y.2)=0:=by
  calc
    _=det z x-det z y:=by unfold det;ring
    _=0:=sub_eq_zero.mpr h
end N78

namespace Nd1
open Finset
def bin (W a:ℕ) (x:ℤ):ℕ:=(x+(W:ℤ)).toNat/a
lemma d2e3 (a:ℕ) (ha:0< a) (x y:ℕ) (h:x/a=y/a):
    |(x:ℤ)-(y:ℤ)|<(a:ℤ):= by
  have hx:=Nat.div_add_mod x a
  have hy:=Nat.div_add_mod y a
  have hrx:=Nat.mod_lt x ha
  have hry:=Nat.mod_lt y ha
  rw [h] at hx
  apply abs_lt.mpr
  constructor <;> omega
lemma d2e1 (W a:ℕ) (ha:0< a) (x y:ℤ)
    (hx:-(W:ℤ)≤ x) (hy:-(W:ℤ)≤ y) (h:bin W a x=bin W a y):
    |x-y|<(a:ℤ):= by
  have hxc:(((x+(W:ℤ)).toNat:ℕ):ℤ)=x+(W:ℤ):=
    Int.toNat_of_nonneg (by omega)
  have hyc:(((y+(W:ℤ)).toNat:ℕ):ℤ)=y+(W:ℤ):=
    Int.toNat_of_nonneg (by omega)
  have hn:=d2e3 a ha (x+(W:ℤ)).toNat (y+(W:ℤ)).toNat h
  have hid:(x+(W:ℤ))-(y+(W:ℤ))=x-y:=by ring
  rw [hxc,hyc,hid] at hn
  exact hn
theorem d2fd {X:Type*} (S:Finset X) (f:X→ℤ) (W a:ℕ)
    (ha:0< a) (hb:∀x∈S,-(W:ℤ)≤ f x ∧ f x≤(W:ℤ))
    (hs:∀x∈S,∀y∈S,x≠y→(a:ℤ)≤|f x-f y|):a*S.card≤2*W+a:= by
  classical
  have hmap:Set.MapsTo (fun x=> bin W a (f x)) S (range (2*W/a+1)):= by
    intro x hx
    have hc:(((f x+(W:ℤ)).toNat:ℕ):ℤ)=f x+(W:ℤ):=
      Int.toNat_of_nonneg (by have h:=(hb x hx).1;omega)
    have ht:(f x+(W:ℤ)).toNat≤2*W:=by have h:=(hb x hx).2;omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right ht))
  have hinj:Set.InjOn (fun x=> bin W a (f x)) S:= by
    intro x hx y hy he
    by_contra hn
    have hclose:=d2e1 W a ha (f x) (f y) (hb x hx).1 (hb y hy).1 he
    exact (not_lt_of_ge (hs x hx y hy hn)) hclose
  have hc:S.card≤2*W/a+1:=by
    simpa only [card_range] using card_le_card_of_injOn (fun x=> bin W a (f x)) hmap hinj
  calc
    a*S.card≤ a*(2*W/a+1):=Nat.mul_le_mul_left a hc
    _=a*(2*W/a)+a:=by ring
    _≤2*W+a:=Nat.add_le_add_right
      (by simpa only [Nat.mul_comm] using Nat.div_mul_le_self (2*W) a) a
theorem d2fe {X:Type*} (S:Finset X) (f:X→ℤ) (W a:ℕ)
    (ha:0< a) (hb:∀x∈S,-(W:ℤ)≤ f x ∧ f x≤(W:ℤ))
    (hs:∀x∈S,∀y∈S,x≠y→(a:ℤ)≤|f x-f y|):
    (S.card:ℝ)≤2*(W:ℝ)/(a:ℝ)+1:= by
  have h:=d2fd S f W a ha hb hs
  have haR:(0:ℝ)< a:=by exact_mod_cast ha
  rw [div_add_one (ne_of_gt haR)]
  apply (le_div_iff₀ haR).2
  exact_mod_cast (by simpa only [Nat.mul_comm] using h)
theorem d2ff {X:Type*} (S:Finset X) (f:X→ℤ) (W a:ℕ)
    (ha:0< a) (hb:∀x∈S,(f x).natAbs≤ W)
    (hs:∀x∈S,∀y∈S,x≠y→a≤(f x-f y).natAbs):
    (S.card:ℝ)≤2*(W:ℝ)/(a:ℝ)+1:= by
  apply d2fe S f W a ha
  · intro x hx
    have h:((f x).natAbs:ℤ)≤(W:ℤ):=by exact_mod_cast hb x hx
    rw [Int.natCast_natAbs] at h
    exact abs_le.mp h
  · intro x hx y hy hn
    have h:(a:ℤ)≤((f x-f y).natAbs:ℤ):=by exact_mod_cast hs x hx y hy hn
    simpa only [Int.natCast_natAbs] using h
end Nd1

namespace N77
open Finset N79 N78 Nd1
theorem d10f (P U V:ℕ) (hU:0< U) (hV:0< V) (lam:ℤ)
    (S:Finset (ℤ×ℤ)) (z:ℤ×ℤ) (hz:z≠(0,0))
    (hmin:∀w:ℤ×ℤ,d19d P lam w→w≠(0,0)→d3ba U V z≤ d3ba U V w)
    (hS:∀x∈S,d19d P lam x ∧ inBox U V x) (d:ℤ):
    ((S.filter (fun x=> det z x=d)).card:ℝ)≤
      2*(U:ℝ)*(V:ℝ)/(d3ba U V z:ℝ)+1:= by
  have hT:0< d3ba U V z:=
    Nat.pos_of_ne_zero (fun ht=> hz ((d3bb U V hU hV z).mp ht))
  by_cases hdom:z.2.natAbs*U≤ z.1.natAbs*V
  · have heq:d3ba U V z=z.1.natAbs*V:=max_eq_left hdom
    have ha:0< z.1.natAbs:=by
      by_contra hn
      have hz1:z.1.natAbs=0:=by omega
      rw [heq,hz1,Nat.zero_mul] at hT
      omega
    have hh:((S.filter (fun x=> det z x=d)).card:ℝ)≤2*(U:ℝ)/(z.1.natAbs:ℝ)+1:=by
      apply d2ff _ Prod.fst U z.1.natAbs ha
      · intro x hx
        exact (hS x (mem_filter.mp hx).1).2.1
      · intro x hx y hy hne
        have hlabel:det z x=det z y:=(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        have hml:=hmin (x.1-y.1,x.2-y.2)
          (d1cf P lam x y (hS x (mem_filter.mp hx).1).1 (hS y (mem_filter.mp hy).1).1)
          (dad x y hne)
        exact d256 U V hU hV z _ hz (d2e2 z x y hlabel) heq hml
    calc
      ((S.filter (fun x=> det z x=d)).card:ℝ)≤2*(U:ℝ)/(z.1.natAbs:ℝ)+1:=hh
      _=2*(U:ℝ)*(V:ℝ)/(d3ba U V z:ℝ)+1:=by
        have haR:(0:ℝ)< z.1.natAbs:=by exact_mod_cast ha
        have hVR:(0:ℝ)< V:=by exact_mod_cast hV
        rw [heq,Nat.cast_mul]
        field_simp [ne_of_gt haR,ne_of_gt hVR]
        <;> ring
  · have heq:d3ba U V z=z.2.natAbs*U:=max_eq_right (by omega)
    have ha:0< z.2.natAbs:=by
      by_contra hn
      have hz2:z.2.natAbs=0:=by omega
      rw [heq,hz2,Nat.zero_mul] at hT
      omega
    have hh:((S.filter (fun x=> det z x=d)).card:ℝ)≤2*(V:ℝ)/(z.2.natAbs:ℝ)+1:=by
      apply d2ff _ Prod.snd V z.2.natAbs ha
      · intro x hx
        exact (hS x (mem_filter.mp hx).1).2.2
      · intro x hx y hy hne
        have hlabel:det z x=det z y:=(mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
        have hml:=hmin (x.1-y.1,x.2-y.2)
          (d1cf P lam x y (hS x (mem_filter.mp hx).1).1 (hS y (mem_filter.mp hy).1).1)
          (dad x y hne)
        exact d257 U V hU hV z _ hz (d2e2 z x y hlabel) heq hml
    calc
      ((S.filter (fun x=> det z x=d)).card:ℝ)≤2*(V:ℝ)/(z.2.natAbs:ℝ)+1:=hh
      _=2*(U:ℝ)*(V:ℝ)/(d3ba U V z:ℝ)+1:=by
        have haR:(0:ℝ)< z.2.natAbs:=by exact_mod_cast ha
        have hUR:(0:ℝ)< U:=by exact_mod_cast hU
        rw [heq,Nat.cast_mul]
        field_simp [ne_of_gt haR,ne_of_gt hUR]
        <;> ring
end N77

namespace Nc4
theorem d2bb (U V T P:ℝ) (hU:0< U) (hV:0< V)
    (hT:0< T) (hP:0< P) (hsmall:T≤ U*V) (hrank:P≤2*T):
    (4*T/P+1)*(2*U*V/T+1)≤18*U*V/P:= by
  have h1:4*T/P≤4*U*V/P:=
    div_le_div_of_nonneg_right (by nlinarith) hP.le
  have h2:2*U*V/T≤4*U*V/P:=by
    apply (div_le_div_iff₀ hT hP).2
    have h:=mul_le_mul_of_nonneg_left hrank (show 0≤2*U*V by positivity)
    nlinarith
  have h3:(1:ℝ)≤2*U*V/P:=by
    apply (le_div_iff₀ hP).2
    nlinarith
  calc
    (4*T/P+1)*(2*U*V/T+1)=8*U*V/P+4*T/P+2*U*V/T+1:=by
      field_simp [ne_of_gt hT,ne_of_gt hP]
      <;> ring
    _≤8*U*V/P+4*U*V/P+4*U*V/P+2*U*V/P:=
      add_le_add (add_le_add (add_le_add (le_refl _) h1) h2) h3
    _=18*U*V/P:=by ring
end Nc4

namespace N7a
open Finset N79 N78
open Nd1 N77 Nc4
lemma d33 (U V:ℕ) (x:ℤ×ℤ) (hx:inBox U V x):d3ba U V x≤ U*V:=by
  apply max_le_iff.mpr
  exact ⟨Nat.mul_le_mul_right V hx.1,by simpa only [Nat.mul_comm] using Nat.mul_le_mul_right U hx.2⟩
lemma d1e7 (P U V:ℕ) (hP:0< P) (hU:0< U) (hV:0< V)
    (lam:ℤ) (S:Finset (ℤ×ℤ))
    (hS:∀x∈S,d19d P lam x ∧ inBox U V x)
    (hrank:∃x∈S,∃y∈S,det x y≠0):
    ∃z:ℤ×ℤ,d19d P lam z ∧ z≠(0,0) ∧
      (∀w:ℤ×ℤ,d19d P lam w→w≠(0,0)→d3ba U V z≤ d3ba U V w) ∧
      0< d3ba U V z ∧ d3ba U V z≤ U*V ∧ P≤2*d3ba U V z:= by
  obtain ⟨z,hzL,hz,hmin⟩:=d101 P U V hP lam
  have hT:0< d3ba U V z:=
    Nat.pos_of_ne_zero (fun ht=> hz ((d3bb U V hU hV z).mp ht))
  obtain ⟨x,hx,y,hy,hxy⟩:=hrank
  have hxn:x≠(0,0):=by intro hn;apply hxy;simp [hn,det]
  have hTU:d3ba U V z≤ U*V:=(hmin x (hS x hx).1 hxn).trans (d33 U V x (hS x hx).2)
  have hw:∃w∈S,det z w≠0:=by
    by_cases hx0:det z x=0
    · by_cases hy0:det z y=0
      · exact (hxy (d5b z x y hz hx0 hy0)).elim
      · exact ⟨y,hy,hy0⟩
    · exact ⟨x,hx,hx0⟩
  obtain ⟨w,hw,hzw⟩:=hw
  have hPT:P≤2*d3ba U V z:=(d1fd P lam z w hzL (hS w hw).1 hzw).trans
    (da9 U V z w (hS w hw).2)
  exact ⟨z,hzL,hz,hmin,hT,hTU,hPT⟩
lemma dac (P U V:ℕ) (hP:0< P) (lam:ℤ)
    (S:Finset (ℤ×ℤ)) (z:ℤ×ℤ) (hzL:d19d P lam z)
    (hS:∀x∈S,d19d P lam x ∧ inBox U V x):
    ((S.image (det z)).card:ℝ)≤4*(d3ba U V z:ℝ)/(P:ℝ)+1:= by
  have hb:∀d∈S.image (det z),d.natAbs≤2*d3ba U V z:=by
    intro d hd
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hd
    exact da9 U V z x (hS x hx).2
  have hs:∀d∈S.image (det z),∀e∈S.image (det z),d≠e→P≤(d-e).natAbs:=by
    intro d hd e he hne
    obtain ⟨x,hx,hxd⟩:=mem_image.mp hd
    obtain ⟨y,hy,hye⟩:=mem_image.mp he
    have hdP:(P:ℤ)∣d:=hxd ▸ d1fc P lam z x hzL (hS x hx).1
    have heP:(P:ℤ)∣e:=hye ▸ d1fc P lam z y hzL (hS y hy).1
    have hnd:P∣(d-e).natAbs:=by
      simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr (dvd_sub hdP heP))
    exact Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hnd
  have h:=d2ff (S.image (det z)) id (2*d3ba U V z) P hP hb hs
  calc
    ((S.image (det z)).card:ℝ)≤2*((2*d3ba U V z:ℕ):ℝ)/(P:ℝ)+1:=h
    _=4*(d3ba U V z:ℝ)/(P:ℝ)+1:=by push_cast;ring
theorem d29b (P U V:ℕ) (hP:0< P) (hU:0< U) (hV:0< V)
    (lam:ℤ) (S:Finset (ℤ×ℤ))
    (hS:∀x∈S,d19d P lam x ∧ inBox U V x)
    (hrank:∃x∈S,∃y∈S,det x y≠0):
    (S.card:ℝ)≤18*(U:ℝ)*(V:ℝ)/(P:ℝ):= by
  classical
  obtain ⟨z,hzL,hz,hmin,hT,hTU,hPT⟩:=d1e7 P U V hP hU hV lam S hS hrank
  let D:=S.image (det z)
  let B:ℝ:=2*(U:ℝ)*(V:ℝ)/(d3ba U V z:ℝ)+1
  have hTR:(0:ℝ)< d3ba U V z:=by exact_mod_cast hT
  have hUR:(0:ℝ)< U:=by exact_mod_cast hU
  have hVR:(0:ℝ)< V:=by exact_mod_cast hV
  have hPR:(0:ℝ)< P:=by exact_mod_cast hP
  have hB:0≤ B:=by dsimp [B];positivity
  have hkey:(D.card:ℝ)≤4*(d3ba U V z:ℝ)/(P:ℝ)+1:=
    dac P U V hP lam S z hzL hS
  have hrows:∀d∈D,((S.filter (fun x=> det z x=d)).card:ℝ)≤ B:=by
    intro d hd
    exact d10f P U V hU hV lam S z hz hmin hS d
  have heq:(S.card:ℝ)=∑d∈D,((S.filter (fun x=> det z x=d)).card:ℝ):=by
    dsimp only [D]
    exact_mod_cast card_eq_sum_card_image (det z) S
  calc
    (S.card:ℝ)≤(D.card:ℝ)*B:=by
      rw [heq]
      calc
        (∑d∈D,((S.filter (fun x=> det z x=d)).card:ℝ))≤∑d∈D,B:=sum_le_sum (fun d hd=> hrows d hd)
        _=(D.card:ℝ)*B:=by simp only [sum_const,nsmul_eq_mul]
    _≤(4*(d3ba U V z:ℝ)/(P:ℝ)+1)*B:=mul_le_mul_of_nonneg_right hkey hB
    _≤18*(U:ℝ)*(V:ℝ)/(P:ℝ):=
      d2bb _ _ _ _ hUR hVR hTR hPR (by exact_mod_cast hTU) (by exact_mod_cast hPT)
end N7a

namespace N40
open Finset N48
lemma d48 {X F G:Type*} [DecidableEq F] [DecidableEq G]
    (S:Finset X) (f:X→F) (g:X→G) (b:F):
    d300 (S.filter (fun x=> f x=b)) g=
      ∑x∈S,∑y∈S,(if f x=b then 1 else 0)*(if f y=b then 1 else 0)*
        (if g x=g y then 1 else 0):=by
  simp only [d300,sum_filter]
  apply sum_congr rfl
  intro x hx
  by_cases h:f x=b
  · simp only [if_pos h,one_mul]
    apply sum_congr rfl
    intro y hy
    by_cases h':f y=b <;> simp [h']
  · simp [h]
theorem d35f {X F G:Type*} [DecidableEq F] [DecidableEq G]
    (S:Finset X) (f:X→F) (g:X→G):
    (∑b∈S.image f,d300 (S.filter (fun x=> f x=b)) g)≤ d300 S g:=by
  calc
    (∑b∈S.image f,d300 (S.filter (fun x=> f x=b)) g)=
        ∑b∈S.image f,∑x∈S,∑y∈S,(if f x=b then 1 else 0)*(if f y=b then 1 else 0)*
          (if g x=g y then 1 else 0):=by
      apply sum_congr rfl
      intro b hb
      exact d48 S f g b
    _=∑x∈S,∑y∈S,∑b∈S.image f,(if f x=b then 1 else 0)*(if f y=b then 1 else 0)*
          (if g x=g y then 1 else 0):=by
      rw [sum_comm]
      apply sum_congr rfl
      intro x hx
      rw [sum_comm]
    _=∑x∈S,∑y∈S,(if f x=f y then 1 else 0)*(if g x=g y then 1 else 0):=by
      apply sum_congr rfl
      intro x hx
      apply sum_congr rfl
      intro y hy
      rw [←sum_mul,d19e S f x hx y hy]
    _≤ d300 S g:=by
      unfold d300
      apply sum_le_sum
      intro x hx
      apply sum_le_sum
      intro y hy
      by_cases h:f x=f y <;> simp [h]
theorem dc3 {X F G:Type*} [DecidableEq F] [DecidableEq G]
    (S:Finset X) (f:X→F) (g:X→G) (C B:ℝ) (hC:0≤ C) (hB:0≤ B)
    (halternatives:∀b∈S.image f,
      ((S.filter (fun x=> f x=b)).card:ℝ)≤ C ∨
        (((S.filter (fun x=> f x=b)).image g).card:ℝ)≤ B):
    (d300 S f:ℝ)≤ C*(S.card:ℝ)+B*(d300 S g:ℝ):=by
  have hpoint:∀b∈S.image f,((S.filter (fun x=> f x=b)).card:ℝ)^2≤
      C*((S.filter (fun x=> f x=b)).card:ℝ)+B*(d300 (S.filter (fun x=> f x=b)) g:ℝ):=by
    intro b hb
    have hJ:0≤((S.filter (fun x=> f x=b)).card:ℝ):=Nat.cast_nonneg _
    have hE:0≤(d300 (S.filter (fun x=> f x=b)) g:ℝ):=Nat.cast_nonneg _
    rcases halternatives b hb with hj|hi
    · have h:=mul_le_mul_of_nonneg_right hj hJ
      nlinarith [h,mul_nonneg hB hE]
    · have hc:=d301 (S.filter (fun x=> f x=b)) g
      have h:=mul_le_mul_of_nonneg_right hi hE
      nlinarith [hc,h,mul_nonneg hC hJ]
  have hF:(d300 S f:ℝ)=∑b∈S.image f,((S.filter (fun x=> f x=b)).card:ℝ)^2:=by
    exact_mod_cast (d302 S f).symm
  have htotal:(∑b∈S.image f,((S.filter (fun x=> f x=b)).card:ℝ))=(S.card:ℝ):=by
    exact_mod_cast (card_eq_sum_card_image f S).symm
  have hclasses:(∑b∈S.image f,(d300 (S.filter (fun x=> f x=b)) g:ℝ))≤(d300 S g:ℝ):=by
    exact_mod_cast d35f S f g
  calc
    (d300 S f:ℝ)=∑b∈S.image f,((S.filter (fun x=> f x=b)).card:ℝ)^2:=hF
    _≤∑b∈S.image f,(C*((S.filter (fun x=> f x=b)).card:ℝ)+
        B*(d300 (S.filter (fun x=> f x=b)) g:ℝ)):=sum_le_sum (fun b hb=> hpoint b hb)
    _=C*(S.card:ℝ)+B*(∑b∈S.image f,(d300 (S.filter (fun x=> f x=b)) g:ℝ)):=by
      rw [sum_add_distrib,←mul_sum,←mul_sum,htotal]
    _≤ C*(S.card:ℝ)+B*(d300 S g:ℝ):=
      add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hclasses hB)
end N40

namespace Nb0
open Finset Nb6 Nbf
open N79 N7a
open Nb2 Nb7
open N48 N40
theorem d160 (P N k:ℕ) [Fact P.Prime] (h76:0< N) (hk:0< k)
    (Q:Finset ℕ) (hp:∀q∈Q,q.Prime ∧ q≤ N ∧ q< P):
    (d1eb P k Q:ℝ)≤(((2*k)^k*Q.card^k:ℕ):ℝ)*
      (1+18*(k:ℝ)*(N:ℝ)^(2*k-1)/(P:ℝ)):=by
  classical
  let S:Finset (Fin k→↥Q):=univ
  let f:(Fin k→↥Q)→ZMod P:=d1ee P
  let g:(Fin k→↥Q)→(ℤ×ℤ):=d285
  let U:=N^k
  let V:=k*N^(k-1)
  let C:ℝ:=((2*k)^k:ℕ)
  let A:ℝ:=((2*k)^k*Q.card^k:ℕ)
  let B:ℝ:=18*(U:ℝ)*(V:ℝ)/(P:ℝ)
  have hP:0< P:=(Fact.out:P.Prime).pos
  have hU:0< U:=by dsimp [U];positivity
  have hV:0< V:=by dsimp [V];positivity
  have hC:0≤ C:=Nat.cast_nonneg _
  have hB:0≤ B:=by dsimp [B];positivity
  have hprime:∀q∈Q,q.Prime:=fun q hq=>(hp q hq).1
  have halt:∀b∈S.image f,
      ((S.filter (fun x=> f x=b)).card:ℝ)≤ C ∨
        (((S.filter (fun x=> f x=b)).image g).card:ℝ)≤ B:=by
    intro b hb
    let F:=S.filter (fun x=> f x=b)
    by_cases hr:∃u∈F.image g,∃v∈F.image g,det u v≠0
    · right
      apply d29b P U V hP hU hV (b.val:ℤ) (F.image g)
      · intro v hv
        obtain ⟨x,hx,rfl⟩:=mem_image.mp hv
        have hxb:d1ee P x=b:=(mem_filter.mp hx).2
        exact ⟨d1f4 P k Q (fun q hq=>⟨(hp q hq).1,(hp q hq).2.2⟩) x b hxb,
          d24c x (fun q hq=>(hp q hq).2.1)⟩
      · exact hr
    · left
      have hr':¬∃u∈(d1ec P k Q b).image d285,
          ∃v∈(d1ec P k Q b).image d285,det u v≠0:=by
        simpa only [F,S,f,g,d1ec] using hr
      have h:=d29a P k Q hprime b hr'
      change ((d1ec P k Q b).card:ℝ)≤(((2*k)^k:ℕ):ℝ)
      exact_mod_cast h
  have hRG:d300 S g≤ d29f k Q:=by
    apply d303 S g d117
    intro x hx y hy he
    change d285 x=d285 y at he
    have hd:det (d285 x) (d285 y)=0:=by
      rw [he]
      unfold det
      ring
    exact dab x y hprime hd
  have h87:d300 S g≤(2*k)^k*Q.card^k:=
    hRG.trans (d2a1 k Q hprime)
  have hRaw:(d300 S g:ℝ)≤ A:=by
    dsimp only [A]
    exact_mod_cast h87
  have hcardNat:S.card=Q.card^k:=by simp [S]
  have hcoeff:C*(S.card:ℝ)=A:=by
    dsimp only [C,A]
    rw [hcardNat,Nat.cast_mul]
  have hUV:U*V=k*N^(2*k-1):=by
    dsimp only [U,V]
    rw [Nat.mul_left_comm,←Nat.pow_add,show k+(k-1)=2*k-1 by omega]
  have hUVR:(U:ℝ)*(V:ℝ)=(k:ℝ)*(N:ℝ)^(2*k-1):=by exact_mod_cast hUV
  have h16:B=18*(k:ℝ)*(N:ℝ)^(2*k-1)/(P:ℝ):=by
    dsimp only [B]
    calc
      18*(U:ℝ)*(V:ℝ)/(P:ℝ)=18*((U:ℝ)*(V:ℝ))/(P:ℝ):=by ring
      _=18*((k:ℝ)*(N:ℝ)^(2*k-1))/(P:ℝ):=by rw [hUVR]
      _=18*(k:ℝ)*(N:ℝ)^(2*k-1)/(P:ℝ):=by ring
  have h:=dc3 S f g C B hC hB halt
  calc
    (d1eb P k Q:ℝ)=(d300 S f:ℝ):=rfl
    _≤ C*(S.card:ℝ)+B*(d300 S g:ℝ):=h
    _≤ A+B*A:=by
      rw [hcoeff]
      exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hRaw hB)
    _=A*(1+B):=by ring
    _=(((2*k)^k*Q.card^k:ℕ):ℝ)*(1+18*(k:ℝ)*(N:ℝ)^(2*k-1)/(P:ℝ)):=by rw [h16]
end Nb0

namespace N53
open Finset Nb0 Nb2
open Nbe
lemma d20b (E C D N P:ℝ) (k:ℕ) (hk:0< k)
    (hN:0< N) (hP:0< P)
    (hE:E≤ C*N^k*(1+D*N^(2*k-1)/P)):
    E/N^(2*k)≤ C*(1/N^k+D*N^(k-1)/P):=by
  have hp1:N^(2*k-1)=N^k*N^(k-1):=by
    rw [←pow_add]
    congr 1
    omega
  have hp2:N^(2*k)=N^k*N^k:=by rw [←pow_add];congr 1;omega
  calc
    E/N^(2*k)≤(C*N^k*(1+D*N^(2*k-1)/P))/N^(2*k):=
      div_le_div_of_nonneg_right hE (pow_nonneg hN.le _)
    _=C*(1/N^k+D*N^(k-1)/P):=by
      rw [hp1,hp2]
      field_simp [ne_of_gt hN,ne_of_gt hP]
      <;> ring
lemma d20d (E C D N P A delta:ℝ) (k:ℕ)
    (hN:0< N) (hP:0< P) (hC:0≤ C) (hD:0≤ D)
    (hE:E≤ C*(1/N^k+D*N^(k-1)/P))
    (hA1:A≤(k:ℝ)*Real.log N)
    (hA2:A≤ Real.log P-((k-1:ℕ):ℝ)*Real.log N)
    (hconstant:C*(1+D)≤ Real.exp delta):E≤ Real.exp (delta-A):=by
  have h1:1/N^k≤ Real.exp (-A):=by
    have hid:1/N^k=Real.exp (-((k:ℝ)*Real.log N)):=by
      rw [Real.exp_neg,Real.exp_nat_mul,Real.exp_log hN]
      simp only [one_div]
    rw [hid]
    exact Real.exp_le_exp.mpr (neg_le_neg hA1)
  have h2:N^(k-1)/P≤ Real.exp (-A):=by
    have hid:N^(k-1)/P=Real.exp (((k-1:ℕ):ℝ)*Real.log N-Real.log P):=by
      rw [Real.exp_sub,Real.exp_nat_mul,Real.exp_log hN,Real.exp_log hP]
    rw [hid]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    E≤ C*(1/N^k+D*N^(k-1)/P):=hE
    _≤ C*(Real.exp (-A)+D*Real.exp (-A)):=
      mul_le_mul_of_nonneg_left (add_le_add h1 (by
        simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left h2 hD)) hC
    _=(C*(1+D))*Real.exp (-A):=by ring
    _≤ Real.exp delta*Real.exp (-A):=mul_le_mul_of_nonneg_right hconstant (Real.exp_pos _).le
    _=Real.exp (delta-A):=by
      simpa only [sub_eq_add_neg] using (Real.exp_add delta (-A)).symm
lemma d15e (k:ℕ) (hk:0< k) (delta:ℝ)
    (hbudget:1000*(k:ℝ)^2≤ delta):
    (2*(k:ℝ))^k*(1+18*(k:ℝ))≤ Real.exp delta:=by
  have hk1:(1:ℝ)≤ k:=by exact_mod_cast hk
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hC:0<(2*(k:ℝ))^k*(1+18*(k:ℝ)):=by positivity
  apply (Real.log_le_iff_le_exp hC).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  have h1:=Real.log_le_sub_one_of_pos (show 0<2*(k:ℝ) by positivity)
  have h2:=Real.log_le_sub_one_of_pos (show 0<1+18*(k:ℝ) by positivity)
  have h1':(k:ℝ)*Real.log (2*(k:ℝ))≤(k:ℝ)*(2*(k:ℝ)-1):=
    mul_le_mul_of_nonneg_left h1 hkR.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hk1) hkR.le]
theorem d1f0 (P N k:ℕ) [Fact P.Prime] (h76:0< N) (hk:0< k)
    (Q:Finset ℕ) (hp:∀q∈Q,q.Prime ∧ q≤ N ∧ q< P):
    (d1eb P k Q:ℝ)/(N:ℝ)^(2*k)≤
      (2*(k:ℝ))^k*(1/(N:ℝ)^k+18*(k:ℝ)*(N:ℝ)^(k-1)/(P:ℝ)):=by
  have hN:0<(N:ℝ):=by exact_mod_cast h76
  have hP:0<(P:ℝ):=by exact_mod_cast (Fact.out:P.Prime).pos
  have hc:(Q.card:ℝ)≤ N:=by
    exact_mod_cast d283 N Q (fun q hq=>⟨(hp q hq).1,(hp q hq).2.1⟩)
  have h:=d160 P N k h76 hk Q hp
  push_cast at h
  have hE:(d1eb P k Q:ℝ)≤(2*(k:ℝ))^k*(N:ℝ)^k*
      (1+18*(k:ℝ)*(N:ℝ)^(2*k-1)/(P:ℝ)):=by
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hc k) (by positivity)
  exact d20b _ ((2*(k:ℝ))^k) (18*(k:ℝ)) (N:ℝ) (P:ℝ) k hk hN hP hE
theorem d1f1 (P N k:ℕ) [Fact P.Prime] (h76:0< N) (hk:0< k)
    (Q:Finset ℕ) (hp:∀q∈Q,q.Prime ∧ q≤ N ∧ q< P) (A delta:ℝ)
    (hA1:A≤(k:ℝ)*Real.log (N:ℝ))
    (hA2:A≤ Real.log (P:ℝ)-((k-1:ℕ):ℝ)*Real.log (N:ℝ))
    (hbudget:1000*(k:ℝ)^2≤ delta):
    (d1eb P k Q:ℝ)/(N:ℝ)^(2*k)≤ Real.exp (delta-A):=by
  exact d20d _ ((2*(k:ℝ))^k) (18*(k:ℝ)) (N:ℝ) (P:ℝ) A delta k
    (by exact_mod_cast h76) (by exact_mod_cast (Fact.out:P.Prime).pos)
    (by positivity) (by positivity) (d1f0 P N k h76 hk Q hp)
    hA1 hA2 (d15e k hk delta hbudget)
end N53

namespace Na8
open Finset N6 N7
open Nf N44
open Nbe Nb2
lemma d2b9 (P k:ℕ) [Fact P.Prime] (Q:Finset ℕ):
    d24a (d391 (k:=k) (d2ac (Q:=Q) P))=d1eb P k Q:=by
  exact d3ac P k Q
theorem d274 (P N M k l:ℕ) [Fact P.Prime]
    (Q R:Finset ℕ) (hQ:∀q∈Q,q.Prime ∧ q≤ N) (hR:∀r∈R,r.Prime ∧ r≤ M)
    (alpha:↥Q→ℂ) (beta:↥R→ℂ) (ψ:AddChar (ZMod P) ℂ) (hψ:ψ≠1)
    (a:ZMod P) (ha:a≠0) (halpha:∀q,‖alpha q‖≤1) (hbeta:∀r,‖beta r‖≤1)
    (hk:0< k) (hl:0< l):
    ‖d27 (d2ac P) (d2ac P) alpha beta ψ a‖^(2*k*l)≤
      (P:ℝ)*(N:ℝ)^(2*k*l-2*k)*(M:ℝ)^(2*k*l-2*l)*
        (d1eb P k Q:ℝ)*(d1eb P l R:ℝ):=by
  have h:=d28 (d2ac (Q:=Q) P) (d2ac (Q:=R) P)
    alpha beta ψ hψ a ha halpha hbeta k l hk hl
  simp only [Fintype.card_coe,ZMod.card,d2b9] at h
  have hQc:(Q.card:ℝ)≤ N:=by exact_mod_cast d283 N Q hQ
  have hRc:(R.card:ℝ)≤ M:=by exact_mod_cast d283 M R hR
  refine h.trans ?_
  gcongr <;> assumption
lemma d37 (N M E F P:ℝ) (hN:0< N) (hM:0< M)
    (T a b:ℕ) (ha:a≤ T) (hb:b≤ T):
    P*N^(T-a)*M^(T-b)*E*F=
      (N*M)^T*(P*(E/N^a)*(F/M^b)):=by
  have hn:N^T=N^(T-a)*N^a:=by rw [←pow_add,Nat.sub_add_cancel ha]
  have hm:M^T=M^(T-b)*M^b:=by rw [←pow_add,Nat.sub_add_cancel hb]
  rw [mul_pow,hn,hm]
  field_simp [ne_of_gt hN,ne_of_gt hM]
  <;> ring
theorem d276 (P N M k l:ℕ) [Fact P.Prime]
    (h76:0< N) (h72:0< M) (Q R:Finset ℕ)
    (hQ:∀q∈Q,q.Prime ∧ q≤ N) (hR:∀r∈R,r.Prime ∧ r≤ M)
    (alpha:↥Q→ℂ) (beta:↥R→ℂ) (ψ:AddChar (ZMod P) ℂ) (hψ:ψ≠1)
    (a:ZMod P) (ha:a≠0) (halpha:∀q,‖alpha q‖≤1) (hbeta:∀r,‖beta r‖≤1)
    (hk:0< k) (hl:0< l):
    (‖d27 (d2ac P) (d2ac P) alpha beta ψ a‖/((N:ℝ)*(M:ℝ)))^(2*k*l)≤
      (P:ℝ)*((d1eb P k Q:ℝ)/(N:ℝ)^(2*k))*
        ((d1eb P l R:ℝ)/(M:ℝ)^(2*l)):=by
  have hN:0<(N:ℝ):=by exact_mod_cast h76
  have hM:0<(M:ℝ):=by exact_mod_cast h72
  have hTk:2*k≤2*k*l:=by
    have h:=Nat.mul_le_mul_left (2*k) (show 1≤ l by omega)
    simpa only [mul_one] using h
  have hTl:2*l≤2*k*l:=by
    have h:=Nat.mul_le_mul_left (2*l) (show 1≤ k by omega)
    convert h using 1 <;> ring
  rw [div_pow]
  apply (div_le_iff₀ (pow_pos (mul_pos hN hM) _)).mpr
  have h:=d274 P N M k l Q R hQ hR alpha beta ψ hψ a ha halpha hbeta hk hl
  have hid:=d37 (N:ℝ) (M:ℝ) (d1eb P k Q:ℝ)
    (d1eb P l R:ℝ) (P:ℝ) hN hM (2*k*l) (2*k) (2*l) hTk hTl
  rw [hid] at h
  simpa only [mul_comm] using h
end Na8

namespace Na9
open Finset Na8 N53
open N7 Nbe Nb2
theorem d275 (P N M k l:ℕ) [Fact P.Prime]
    (h76:0< N) (h72:0< M) (Q R:Finset ℕ)
    (hQ:∀q∈Q,q.Prime ∧ q≤ N ∧ q< P) (hR:∀r∈R,r.Prime ∧ r≤ M ∧ r< P)
    (alpha:↥Q→ℂ) (beta:↥R→ℂ) (ψ:AddChar (ZMod P) ℂ) (hψ:ψ≠1)
    (a:ZMod P) (ha:a≠0) (halpha:∀q,‖alpha q‖≤1) (hbeta:∀r,‖beta r‖≤1)
    (hk:0< k) (hl:0< l) (A B d e:ℝ)
    (hA1:A≤(k:ℝ)*Real.log (N:ℝ))
    (hA2:A≤ Real.log (P:ℝ)-((k-1:ℕ):ℝ)*Real.log (N:ℝ))
    (hB1:B≤(l:ℝ)*Real.log (M:ℝ))
    (hB2:B≤ Real.log (P:ℝ)-((l-1:ℕ):ℝ)*Real.log (M:ℝ))
    (hkBudget:1000*(k:ℝ)^2≤ d) (hlBudget:1000*(l:ℝ)^2≤ e):
    (‖d27 (d2ac P) (d2ac P) alpha beta ψ a‖/((N:ℝ)*(M:ℝ)))^(2*k*l)≤
      Real.exp (Real.log (P:ℝ)+d-A+e-B):=by
  have hP:0<(P:ℝ):=by exact_mod_cast (Fact.out:P.Prime).pos
  have h1:=d1f1 P N k h76 hk Q hQ A d hA1 hA2 hkBudget
  have h2:=d1f1 P M l h72 hl R hR B e hB1 hB2 hlBudget
  have he2:0≤(d1eb P l R:ℝ)/(M:ℝ)^(2*l):=by positivity
  have hpExp:(P:ℝ)=Real.exp (Real.log (P:ℝ)):=(Real.exp_log hP).symm
  calc
    _≤(P:ℝ)*((d1eb P k Q:ℝ)/(N:ℝ)^(2*k))*
        ((d1eb P l R:ℝ)/(M:ℝ)^(2*l)):=
      d276 P N M k l h76 h72 Q R
        (fun q hq=>⟨(hQ q hq).1,(hQ q hq).2.1⟩)
        (fun r hr=>⟨(hR r hr).1,(hR r hr).2.1⟩)
        alpha beta ψ hψ a ha halpha hbeta hk hl
    _≤(P:ℝ)*Real.exp (d-A)*((d1eb P l R:ℝ)/(M:ℝ)^(2*l)):=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hP.le) he2
    _≤(P:ℝ)*Real.exp (d-A)*Real.exp (e-B):=
      mul_le_mul_of_nonneg_left h2 (mul_nonneg hP.le (Real.exp_pos _).le)
    _=Real.exp (Real.log (P:ℝ))*Real.exp (d-A)*Real.exp (e-B):=
      congrArg (fun x:ℝ=> x*Real.exp (d-A)*Real.exp (e-B)) hpExp
    _=Real.exp (Real.log (P:ℝ)+(d-A)+(e-B)):=by rw [←Real.exp_add,←Real.exp_add]
    _=Real.exp (Real.log (P:ℝ)+d-A+e-B):=by congr 1 <;> ring
theorem d277 (P N M k l:ℕ) [Fact P.Prime]
    (h76:0< N) (h72:0< M) (Q R:Finset ℕ)
    (hQ:∀q∈Q,q.Prime ∧ q≤ N ∧ q< P) (hR:∀r∈R,r.Prime ∧ r≤ M ∧ r< P)
    (alpha:↥Q→ℂ) (beta:↥R→ℂ) (ψ:AddChar (ZMod P) ℂ) (hψ:ψ≠1)
    (a:ZMod P) (ha:a≠0) (halpha:∀q,‖alpha q‖≤1) (hbeta:∀r,‖beta r‖≤1)
    (hk:0< k) (hl:0< l) (eta:ℝ)
    (hA1:(1/2+4*eta)*Real.log (P:ℝ)≤(k:ℝ)*Real.log (N:ℝ))
    (hA2:(1/2+4*eta)*Real.log (P:ℝ)≤
      Real.log (P:ℝ)-((k-1:ℕ):ℝ)*Real.log (N:ℝ))
    (hB1:(1/2:ℝ)*Real.log (P:ℝ)≤(l:ℝ)*Real.log (M:ℝ))
    (hB2:(1/2:ℝ)*Real.log (P:ℝ)≤ Real.log (P:ℝ)-((l-1:ℕ):ℝ)*Real.log (M:ℝ))
    (hkBudget:1000*(k:ℝ)^2≤ eta*Real.log (P:ℝ))
    (hlBudget:1000*(l:ℝ)^2≤ eta*Real.log (P:ℝ)):
    (‖d27 (d2ac P) (d2ac P) alpha beta ψ a‖/((N:ℝ)*(M:ℝ)))^(2*k*l)≤
      Real.exp (-2*eta*Real.log (P:ℝ)):=by
  have h:=d275 P N M k l h76 h72 Q R hQ hR
    alpha beta ψ hψ a ha halpha hbeta hk hl
    ((1/2+4*eta)*Real.log (P:ℝ)) ((1/2:ℝ)*Real.log (P:ℝ))
    (eta*Real.log (P:ℝ)) (eta*Real.log (P:ℝ)) hA1 hA2 hB1 hB2 hkBudget hlBudget
  have he:Real.log (P:ℝ)+eta*Real.log (P:ℝ)-(1/2+4*eta)*Real.log (P:ℝ)+
      eta*Real.log (P:ℝ)-(1/2:ℝ)*Real.log (P:ℝ)=-2*eta*Real.log (P:ℝ):=by ring
  rwa [he] at h
lemma d2d1 (x c:ℝ) (hx:0≤ x) (T:ℕ) (hT:0< T)
    (h:x^T≤ Real.exp c):x≤ Real.exp (c/(T:ℝ)):=by
  have hTR:(T:ℝ)≠0:=by exact_mod_cast ne_of_gt hT
  have he:(Real.exp (c/(T:ℝ)))^T=Real.exp c:=by
    rw [←Real.exp_nat_mul]
    congr 1
    field_simp [hTR]
  apply (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (Nat.ne_of_gt hT)).mp
  rwa [he]
end Na9

namespace Naa
open Finset Na9 N7 N7c
  Nbe
theorem d1df (P:ℕ) [Fact P.Prime] (Q R:Finset ℕ)
    (alpha:↥Q→ℂ) (beta:↥R→ℂ) (ψ:AddChar (ZMod P) ℂ) (a:ZMod P):
    d1de (fun p:↥Q=> fun q:↥R=> ψ (a*(p.val:ZMod P)⁻¹*(q.val:ZMod P)⁻¹)) alpha beta=
      d27 (d2ac P) (d2ac P) alpha beta ψ a:=by
  unfold d1de d27 d2ac
  simp_rw [mul_sum,mul_assoc]
theorem d280 (P N M k l:ℕ) [Fact P.Prime]
    (h76:0< N) (h72:0< M) (Q R:Finset ℕ)
    (hQ:∀p∈Q,p.Prime ∧ p≤ N ∧ p< P) (hR:∀q∈R,q.Prime ∧ q≤ M ∧ q< P)
    (alpha:↥Q→ℂ) (beta:↥R→ℂ) (ψ:AddChar (ZMod P) ℂ) (hψ:ψ≠1)
    (a:ZMod P) (ha:a≠0) (halpha:∀p,‖alpha p‖≤1) (hbeta:∀q,‖beta q‖≤1)
    (hk:0< k) (hl:0< l) (eta:ℝ)
    (hA1:(1/2+4*eta)*Real.log (P:ℝ)≤(k:ℝ)*Real.log (N:ℝ))
    (hA2:(1/2+4*eta)*Real.log (P:ℝ)≤ Real.log (P:ℝ)-((k-1:ℕ):ℝ)*Real.log (N:ℝ))
    (hB1:(1/2:ℝ)*Real.log (P:ℝ)≤(l:ℝ)*Real.log (M:ℝ))
    (hB2:(1/2:ℝ)*Real.log (P:ℝ)≤ Real.log (P:ℝ)-((l-1:ℕ):ℝ)*Real.log (M:ℝ))
    (hkBudget:1000*(k:ℝ)^2≤ eta*Real.log (P:ℝ))
    (hlBudget:1000*(l:ℝ)^2≤ eta*Real.log (P:ℝ)):
    ‖d1de (fun p:↥Q=> fun q:↥R=> ψ (a*(p.val:ZMod P)⁻¹*(q.val:ZMod P)⁻¹)) alpha beta‖≤
      ((N:ℝ)*(M:ℝ))*Real.exp (-eta*Real.log (P:ℝ)/((k:ℝ)*(l:ℝ))):=by
  have hp:=d277 P N M k l h76 h72 Q R hQ hR
    alpha beta ψ hψ a ha halpha hbeta hk hl eta hA1 hA2 hB1 hB2 hkBudget hlBudget
  have hT:0<2*k*l:=Nat.mul_pos (Nat.mul_pos (by decide) hk) hl
  have hr:=d2d1
    (‖d27 (d2ac P) (d2ac P) alpha beta ψ a‖/((N:ℝ)*(M:ℝ)))
    (-2*eta*Real.log (P:ℝ)) (by positivity) (2*k*l) hT hp
  have hk0:(k:ℝ)≠0:=by exact_mod_cast ne_of_gt hk
  have hl0:(l:ℝ)≠0:=by exact_mod_cast ne_of_gt hl
  have he:(-2*eta*Real.log (P:ℝ))/((2*k*l:ℕ):ℝ)=
      -eta*Real.log (P:ℝ)/((k:ℝ)*(l:ℝ)):=by
    push_cast
    field_simp [hk0,hl0]
    <;> ring
  rw [he] at hr
  have hcap:0<(N:ℝ)*(M:ℝ):=mul_pos (by exact_mod_cast h76) (by exact_mod_cast h72)
  have hn:= (div_le_iff₀ hcap).mp hr
  rw [d1df]
  simpa only [mul_comm] using hn
end Naa

namespace N7d
open Finset N7c
variable {A B:Type*} [Fintype A] [Fintype B]
theorem d1e0 (K:A→B→ℂ) (beta:B→ℂ) (gamma:A→ℂ)
    (E C:ℝ) (hE:0≤ E) (hgamma:∀x,‖gamma x‖≤ E)
    (hB:∀alpha:A→ℂ,(∀x,‖alpha x‖≤1)→‖d1de K alpha beta‖≤ C):
    ‖d1de K gamma beta‖≤ E*C:=by
  let alpha:A→ℂ:=fun x=> gamma x/(E:ℂ)
  have ha:∀x,‖alpha x‖≤1:=fun x=> d20c _ _ hE (hgamma x)
  have he:d1de K gamma beta=(E:ℂ)*d1de K alpha beta:=by
    simp only [d1de,mul_sum]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    have hrec:=d2ba (gamma x) E hE (hgamma x)
    change gamma x*beta y*K x y=(E:ℂ)*((gamma x/(E:ℂ))*beta y*K x y)
    calc
      gamma x*beta y*K x y=((E:ℂ)*(gamma x/(E:ℂ)))*beta y*K x y:=by rw [hrec]
      _=(E:ℂ)*((gamma x/(E:ℂ))*beta y*K x y):=by ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hE]
  exact mul_le_mul_of_nonneg_left (hB alpha ha) hE
variable {F:Type*} [CommRing F] [Fintype F] [DecidableEq F]
theorem d8c (K:A→B→ℂ) (alpha:A→ℂ) (beta:B→ℂ)
    (halpha:∀x,‖alpha x‖≤1) (hbeta:∀y,‖beta y‖≤1)
    (v:B→F) (J:A→Finset F) (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive)
    (E:F→ℝ) (hE:∀s,0≤ E s)
    (h46:∀x s,‖d1d8 ψ (J x) s‖≤ E s) (C:ℝ)
    (hB:∀a:A→ℂ,∀b:B→ℂ,(∀x,‖a x‖≤1)→(∀y,‖b y‖≤1)→
      ‖d1de K a b‖≤ C):
    ‖d8a K alpha beta v J‖≤ C*(∑s:F,E s)/(Fintype.card F:ℝ):=by
  have hs:∀s:F,‖d1de K (fun x=> alpha x*d1d8 ψ (J x) s)
      (fun y=> beta y*ψ (-s*v y))‖≤ E s*C:=by
    intro s
    apply d1e0 K _ _ (E s) C (hE s)
    · intro x
      rw [norm_mul]
      calc
        ‖alpha x‖*‖d1d8 ψ (J x) s‖≤1*(E s):=
          mul_le_mul (halpha x) (h46 x s) (norm_nonneg _) (by norm_num)
        _=E s:=one_mul _
    · intro a ha
      apply hB a _ ha
      intro y
      simpa only [norm_mul,AddChar.norm_apply,mul_one] using hbeta y
  have hsum:‖∑s:F,d1de K (fun x=> alpha x*d1d8 ψ (J x) s)
      (fun y=> beta y*ψ (-s*v y))‖≤ C*(∑s:F,E s):=by
    calc
      _≤∑s:F,‖d1de K (fun x=> alpha x*d1d8 ψ (J x) s)
          (fun y=> beta y*ψ (-s*v y))‖:=norm_sum_le _ _
      _≤∑s:F,E s*C:=sum_le_sum (fun s hs'=> hs s)
      _=C*(∑s:F,E s):=by rw [←sum_mul,mul_comm]
  rw [d8b K alpha beta v J ψ hψ,norm_mul] at hsum
  have hnorm:‖(Fintype.card F:ℂ)‖=(Fintype.card F:ℝ):=by simp
  rw [hnorm] at hsum
  apply (le_div_iff₀ (show 0<(Fintype.card F:ℝ) by exact_mod_cast Fintype.card_pos)).mpr
  simpa only [mul_comm] using hsum
end N7d

namespace Nf5
end Nf5

namespace Ne2
open Complex
open scoped Real
lemma d354 (p j:ℕ) [NeZero p]:
    ‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)-1‖=
      2*|Real.sin (Real.pi*(j:ℝ)/(p:ℝ))|:= by
  have he:(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)=
      Complex.exp (2*(Real.pi:ℂ)*Complex.I*(j:ℂ)/(p:ℂ)):= by
    simpa only [Int.cast_natCast] using (ZMod.stdAddChar_coe (N:=p) (j:ℤ))
  have hangle:2*(Real.pi:ℂ)*Complex.I*(j:ℂ)/(p:ℂ)=
      Complex.I*((2*Real.pi*(j:ℝ)/(p:ℝ):ℝ):ℂ):= by
    push_cast
    ring
  rw [he,hangle,Complex.norm_exp_I_mul_ofReal_sub_one]
  have hhalf:(2*Real.pi*(j:ℝ)/(p:ℝ))/2=Real.pi*(j:ℝ)/(p:ℝ):= by ring
  rw [hhalf,Real.norm_eq_abs,abs_mul]
  norm_num
theorem d353 (p j:ℕ) [NeZero p] (hj:0< j) (hjp:2*j≤ p):
    4*(j:ℝ)/(p:ℝ)≤‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)-1‖:= by
  have hp0:(0:ℝ)< p:= Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hx0:0≤ Real.pi*(j:ℝ)/(p:ℝ):= by positivity
  have hxpi:Real.pi*(j:ℝ)/(p:ℝ)≤ Real.pi/2:= by
    have hR:2*(j:ℝ)≤(p:ℝ):= by exact_mod_cast hjp
    have hmul:=mul_le_mul_of_nonneg_left hR Real.pi_pos.le
    apply (div_le_iff₀ hp0).mpr
    nlinarith
  have hs:=Real.mul_le_sin hx0 hxpi
  have he:(2/Real.pi)*(Real.pi*(j:ℝ)/(p:ℝ))=2*(j:ℝ)/(p:ℝ):= by
    field_simp [Real.pi_ne_zero,hp0.ne'] <;> ring
  rw [he] at hs
  have hsin:0≤ Real.sin (Real.pi*(j:ℝ)/(p:ℝ)):=
    (by positivity:0≤2*(j:ℝ)/(p:ℝ)).trans hs
  rw [d354,abs_of_nonneg hsin]
  calc
    4*(j:ℝ)/(p:ℝ)=2*(2*(j:ℝ)/(p:ℝ)):= by ring
    _≤2*Real.sin (Real.pi*(j:ℝ)/(p:ℝ)):=
      mul_le_mul_of_nonneg_left hs (by norm_num)
theorem d358 (p j:ℕ) [NeZero p] (hj:0< j) (hjp:2*j≤ p):
    2/‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)-1‖≤
      (p:ℝ)/(2*(j:ℝ)):= by
  have hp0:(0:ℝ)< p:= Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hj0:(0:ℝ)< j:= Nat.cast_pos.mpr hj
  have hlow:0<4*(j:ℝ)/(p:ℝ):= by positivity
  calc
    2/‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)-1‖≤
        2/(4*(j:ℝ)/(p:ℝ)):=
      div_le_div_of_nonneg_left (by norm_num) hlow (d353 p j hj hjp)
    _=(p:ℝ)/(2*(j:ℝ)):= by field_simp [hp0.ne',hj0.ne'] <;> ring
end Ne2

namespace N73
end N73

namespace Nc
open Finset
open scoped BigOperators
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
lemma d3a8 (z:ℂ) (hz:‖z‖=1) (hne:z≠1) (N:ℕ):
    ‖∑j∈range N,z^j‖≤2/‖z-1‖:= by
  rw [geom_sum_eq hne N,norm_div]
  apply div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  calc
    ‖z^N-1‖≤‖z^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
    _=2:= by norm_num [norm_pow,hz]
omit [Fintype F] [DecidableEq F] in
lemma d44 (ψ:AddChar F ℂ) (a s:F) (j:ℕ):
    ψ (s*(a+(j:F)))=ψ (s*a)*(ψ s)^j:= by
  rw [mul_add,AddChar.map_add_eq_mul]
  congr 1
  have he:s*(j:F)=j•s:= by simp [nsmul_eq_mul,mul_comm]
  rw [he,AddChar.map_nsmul_eq_pow]
def d3f (ψ:AddChar F ℂ) (a s:F) (N:ℕ):ℂ:=
  ∑j∈range N,ψ (s*(a+(j:F)))
lemma d40 (ψ:AddChar F ℂ) (a s:F) (N:ℕ):
    d3f ψ a s N=ψ (s*a)*(∑j∈range N,(ψ s)^j):= by
  unfold d3f
  simp_rw [d44]
  rw [mul_sum]
theorem d42 (ψ:AddChar F ℂ)
    (a s:F) (N:ℕ) (hs:ψ s≠1):
    ‖d3f ψ a s N‖≤2/‖ψ s-1‖:= by
  rw [d40,norm_mul,AddChar.norm_apply,one_mul]
  exact d3a8 (ψ s) (AddChar.norm_apply ψ s) hs N
theorem d43 (ψ:AddChar F ℂ)
    (a s:F) (N:ℕ):
    ‖d3f ψ a s N‖≤(N:ℝ):= by
  unfold d3f
  calc
    ‖∑j∈range N,ψ (s*(a+(j:F)))‖≤∑j∈range N,‖ψ (s*(a+(j:F)))‖:=
      norm_sum_le _ _
    _=(N:ℝ):= by simp only [AddChar.norm_apply,sum_const,card_range,nsmul_eq_mul,mul_one]
end Nc

namespace N6a
open Finset
open scoped BigOperators
open N6c N6f
open N70 Nc
variable {F:Type*} [Field F] [Fintype F] [DecidableEq F]
noncomputable def d157 (ψ:AddChar F ℂ) (N:ℕ) (s:F):ℝ:= by
  classical
  exact if ψ s=1 then (N:ℝ) else min (N:ℝ) (2/‖ψ s-1‖)
lemma d158 (ψ:AddChar F ℂ) (N:ℕ) (s:F):
    0≤ d157 ψ N s:= by
  classical
  unfold d157
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_min (Nat.cast_nonneg _) (div_nonneg (by norm_num) (norm_nonneg _))
lemma d41 (ψ:AddChar F ℂ) (a s:F) (N:ℕ):
    ‖d3f ψ a s N‖≤ d157 ψ N s:= by
  classical
  by_cases hs:ψ s=1
  · rw [d157,if_pos hs]
    exact d43 ψ a s N
  · rw [d157,if_neg hs]
    exact le_min (d43 ψ a s N)
      (d42 ψ a s N hs)
end N6a

namespace Ne4
open Finset
open N6a Ne2
lemma sum_zmod_range (p:ℕ) [NeZero p] (f:ZMod p→ℝ):
    (∑s:ZMod p,f s)=∑j∈range p,f (j:ZMod p):= by
  classical
  symm
  refine sum_bij (fun j _=>(j:ZMod p)) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_univ _
  · intro i hi j hj he
    have hv:=congrArg ZMod.val he
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hi),
      Nat.mod_eq_of_lt (mem_range.mp hj)] using hv
  · intro s hs
    exact ⟨s.val,mem_range.mpr (ZMod.val_lt s),ZMod.natCast_zmod_val s⟩
  · intro j hj
    rfl
lemma d355 (p:ℕ) [NeZero p] (s:ZMod p):
    ‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (-s)-1‖=
      ‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) s-1‖:= by
  have he:(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (-s)-1=
      star ((ZMod.stdAddChar:AddChar (ZMod p) ℂ) s-1):= by
    simp [AddChar.map_neg_eq_conj]
  rw [he,norm_star]
lemma d356 (p j:ℕ) [NeZero p] (hj:0< j) (hjp:j< p):
    (ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)≠1:= by
  intro h
  have hz:(j:ZMod p)=0:= ZMod.injective_stdAddChar (by simpa using h)
  exact (Nat.not_dvd_of_pos_of_lt hj hjp) ((ZMod.natCast_eq_zero_iff j p).mp hz)
lemma dcb (p N:ℕ) [Fact p.Prime]:
    d157 (ZMod.stdAddChar:AddChar (ZMod p) ℂ) N 0=(N:ℝ):= by
  classical
  simp [d157]
theorem dc8 (p N j:ℕ) [Fact p.Prime] (hj:0< j) (hjp:2*j≤ p):
    d157 (ZMod.stdAddChar:AddChar (ZMod p) ℂ) N (j:ZMod p)≤
      (p:ℝ)/(2*(j:ℝ)):= by
  classical
  rw [d157,if_neg (d356 p j hj (by omega))]
  exact (min_le_right _ _).trans (d358 p j hj hjp)
theorem dc7 (p N j:ℕ) [Fact p.Prime] (hj:0< j)
    (hjp:j< p) (hhigh:p≤2*j):
    d157 (ZMod.stdAddChar:AddChar (ZMod p) ℂ) N (j:ZMod p)≤
      (p:ℝ)/(2*((p-j:ℕ):ℝ)):= by
  classical
  have hrel:(j:ZMod p)=-((p-j:ℕ):ZMod p):= by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_add,Nat.add_sub_of_le hjp.le]
    exact (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
  rw [d157,if_neg (d356 p j hj hjp)]
  calc
    min (N:ℝ) (2/‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)-1‖)≤
        2/‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) (j:ZMod p)-1‖:= min_le_right _ _
    _=2/‖(ZMod.stdAddChar:AddChar (ZMod p) ℂ) ((p-j:ℕ):ZMod p)-1‖:= by
      rw [hrel,d355]
    _≤(p:ℝ)/(2*((p-j:ℕ):ℝ)):= d358 p (p-j) (by omega) (by omega)
end Ne4

namespace Ne3
open Finset
open N6a Ne4
lemma d2af (p m:ℕ):
    (∑j∈Ico 1 (m+1),(p:ℝ)/(2*(j:ℝ)))=(p:ℝ)/2*(harmonic m:ℝ):= by
  have hH:(harmonic m:ℝ)=∑j∈Ico 1 (m+1),(j:ℝ)⁻¹:= by
    simp only [Ico_add_one_right_eq_Icc,harmonic_eq_sum_Icc,
      Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
  calc
    (∑j∈Ico 1 (m+1),(p:ℝ)/(2*(j:ℝ)))=
        ∑j∈Ico 1 (m+1),((p:ℝ)/2)*(j:ℝ)⁻¹:= by
      apply sum_congr rfl
      intro j hj
      ring
    _=((p:ℝ)/2)*(∑j∈Ico 1 (m+1),(j:ℝ)⁻¹):= by rw [mul_sum]
    _=(p:ℝ)/2*(harmonic m:ℝ):= by rw [←hH]
theorem dc9 (p N:ℕ) [Fact p.Prime] (hop:Odd p):
    (∑s:ZMod p,d157 (ZMod.stdAddChar:AddChar (ZMod p) ℂ) N s)≤
      (N:ℝ)+(p:ℝ)*(harmonic (p/2):ℝ):= by
  classical
  obtain ⟨m,hm⟩:=hop
  have hpform:p=2*m+1:= by omega
  have hdiv:p/2=m:= by omega
  let f:ℕ→ℝ:=fun j=> d157 (ZMod.stdAddChar:AddChar (ZMod p) ℂ) N (j:ZMod p)
  have hsplit:(∑j∈range p,f j)=f 0+∑j∈Ico 1 p,f j:= by
    have hs:=sum_range_add_sum_Ico (f:=f) (by omega:1≤ p)
    simpa only [sum_range_one] using hs.symm
  have hf0:f 0=(N:ℝ):= by simpa [f] using dcb p N
  have hparts:= sum_Ico_consecutive f (by omega:1≤ m+1) (by omega:m+1≤ p)
  have hlow:(∑j∈Ico 1 (m+1),f j)≤∑j∈Ico 1 (m+1),(p:ℝ)/(2*(j:ℝ)):= by
    apply sum_le_sum
    intro j hj
    rcases mem_Ico.mp hj with ⟨hj0,hjm⟩
    exact dc8 p N j (by omega) (by omega)
  have hhigh:(∑j∈Ico (m+1) p,f j)≤∑j∈Ico 1 (m+1),(p:ℝ)/(2*(j:ℝ)):= by
    calc
      (∑j∈Ico (m+1) p,f j)≤∑j∈Ico (m+1) p,(p:ℝ)/(2*((p-j:ℕ):ℝ)):= by
        apply sum_le_sum
        intro j hj
        rcases mem_Ico.mp hj with ⟨hjm,hjp⟩
        exact dc7 p N j (by omega) hjp (by omega)
      _=∑j∈Ico 1 (m+1),(p:ℝ)/(2*(j:ℝ)):= by
        have hr:=sum_Ico_reflect (fun j:ℕ=>(p:ℝ)/(2*(j:ℝ))) (m+1)
          (m:=p) (n:=p) (by omega)
        have hfirst:p+1-p=1:= by omega
        have hlast:p+1-(m+1)=m+1:= by omega
        rw [hfirst,hlast] at hr
        exact hr
  rw [sum_zmod_range,hdiv]
  change (∑j∈range p,f j)≤ _
  rw [hsplit,hf0,←hparts]
  calc
    (N:ℝ)+((∑j∈Ico 1 (m+1),f j)+∑j∈Ico (m+1) p,f j)≤
        (N:ℝ)+((∑j∈Ico 1 (m+1),(p:ℝ)/(2*(j:ℝ)))+
          ∑j∈Ico 1 (m+1),(p:ℝ)/(2*(j:ℝ))):=
      add_le_add (le_refl _) (add_le_add hlow hhigh)
    _=(N:ℝ)+(p:ℝ)*(harmonic m:ℝ):= by rw [d2af];ring
theorem dca (p N:ℕ) [Fact p.Prime] (hop:Odd p) (hN:N≤ p):
    (∑s:ZMod p,d157 (ZMod.stdAddChar:AddChar (ZMod p) ℂ) N s)≤
      (p:ℝ)*(2+Real.log p):= by
  have hp:2≤ p:= (Fact.out:p.Prime).two_le
  have hm:0< p/2:= by omega
  have hH:(harmonic (p/2):ℝ)≤1+Real.log p:= by
    have hbase:=harmonic_le_one_add_log (p/2)
    have hlog:Real.log ((p/2:ℕ):ℝ)≤ Real.log (p:ℝ):=
      Real.log_le_log (Nat.cast_pos.mpr hm) (by exact_mod_cast Nat.div_le_self p 2)
    linarith
  calc
    (∑s:ZMod p,d157 (ZMod.stdAddChar:AddChar (ZMod p) ℂ) N s)≤
        (N:ℝ)+(p:ℝ)*(harmonic (p/2):ℝ):= dc9 p N hop
    _≤(p:ℝ)+(p:ℝ)*(1+Real.log p):=
      add_le_add (by exact_mod_cast hN) (mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg _))
    _=(p:ℝ)*(2+Real.log p):= by ring
end Ne3

namespace Nd0
open Finset N7c N7d
open Nc N6a Ne3
def d1a2 (P M:ℕ):Finset (ZMod P):=
  (range M).image (fun j:ℕ=>1+(j:ZMod P))
lemma d1a3 (P M q:ℕ) [Fact P.Prime]
    (hM:M< P) (hq0:0< q) (hqP:q< P):
    (q:ZMod P)∈d1a2 P M ↔ q≤ M:=by
  classical
  constructor
  · intro h
    obtain ⟨j,hj,he⟩:=mem_image.mp h
    have hjM:j< M:=mem_range.mp hj
    have hjP:j+1< P:=by omega
    have hcast:((j+1:ℕ):ZMod P)=(q:ZMod P):=by
      simpa only [Nat.cast_add,Nat.cast_one,add_comm] using he
    have hv:=congrArg ZMod.val hcast
    simp only [ZMod.val_natCast,Nat.mod_eq_of_lt hjP,Nat.mod_eq_of_lt hqP] at hv
    omega
  · intro hqM
    refine mem_image.mpr ⟨q-1,mem_range.mpr (by omega),?_⟩
    have hnat:q-1+1=q:=by omega
    have hcast:=congrArg (fun n:ℕ=>(n:ZMod P)) hnat
    simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hcast
theorem d1d9 (P M:ℕ) [Fact P.Prime] (hM:M< P)
    (ψ:AddChar (ZMod P) ℂ) (s:ZMod P):
    d1d8 ψ (d1a2 P M) s=d3f ψ 1 s M:=by
  classical
  unfold d1d8 d1a2 d3f
  rw [sum_image]
  intro i hi j hj he
  have hc:(i:ZMod P)=(j:ZMod P):=add_left_cancel he
  have hiP:i< P:=(mem_range.mp hi).trans hM
  have hjP:j< P:=(mem_range.mp hj).trans hM
  have hv:=congrArg ZMod.val hc
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hiP,Nat.mod_eq_of_lt hjP] using hv
lemma dc6 (P M N:ℕ) [Fact P.Prime] (hMN:M≤ N)
    (ψ:AddChar (ZMod P) ℂ) (s:ZMod P):
    d157 ψ M s≤ d157 ψ N s:=by
  classical
  unfold d157
  split_ifs
  · exact_mod_cast hMN
  · exact min_le_min (by exact_mod_cast hMN) (le_refl _)
theorem d1da (P M:ℕ) [Fact P.Prime] (hM:M< P)
    (ψ:AddChar (ZMod P) ℂ) (s:ZMod P):
    ‖d1d8 ψ (d1a2 P M) s‖≤ d157 ψ P s:=by
  rw [d1d9 P M hM ψ s]
  exact (d41 ψ 1 s M).trans
    (dc6 P M P hM.le ψ s)
variable {A B:Type*} [Fintype A] [Fintype B]
theorem d2dd (P:ℕ) [Fact P.Prime] (hOdd:Odd P)
    (K:A→B→ℂ) (alpha:A→ℂ) (beta:B→ℂ)
    (halpha:∀x,‖alpha x‖≤1) (hbeta:∀y,‖beta y‖≤1)
    (q:B→ℕ) (hq:∀y,0< q y ∧ q y< P) (M:A→ℕ) (hM:∀x,M x< P)
    (C:ℝ) (hC:0≤ C)
    (hB:∀a:A→ℂ,∀b:B→ℂ,(∀x,‖a x‖≤1)→(∀y,‖b y‖≤1)→
      ‖d1de K a b‖≤ C):
    ‖∑x:A,∑y:B,if q y≤ M x then alpha x*beta y*K x y else 0‖≤
      C*(2+Real.log (P:ℝ)):=by
  classical
  let ψ:AddChar (ZMod P) ℂ:=ZMod.stdAddChar
  have hψ:ψ.IsPrimitive:=ZMod.isPrimitive_stdAddChar P
  have hc:=d8c K alpha beta halpha hbeta
    (fun y=>(q y:ZMod P)) (fun x=> d1a2 P (M x)) ψ hψ
    (d157 ψ P) (d158 ψ P)
    (fun x s=> d1da P (M x) (hM x) ψ s) C hB
  have hid:d8a K alpha beta (fun y=>(q y:ZMod P))
      (fun x=> d1a2 P (M x))=
        ∑x:A,∑y:B,if q y≤ M x then alpha x*beta y*K x y else 0:=by
    unfold d8a
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    simp only [d1a3 P (M x) (q y) (hM x) (hq y).1 (hq y).2]
  rw [hid,ZMod.card] at hc
  have hpR:0<(P:ℝ):=by exact_mod_cast (Fact.out:P.Prime).pos
  calc
    _≤ C*(∑s:ZMod P,d157 ψ P s)/(P:ℝ):=hc
    _≤ C*((P:ℝ)*(2+Real.log (P:ℝ)))/(P:ℝ):=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (dca P P hOdd le_rfl) hC) hpR.le
    _=C*(2+Real.log (P:ℝ)):=by field_simp [ne_of_gt hpR]
end Nd0

namespace N16
open Finset Nd0 N7c
theorem d58 (P N m:ℕ) [Fact P.Prime] (hOdd:Odd P)
    (hN:N< P) (hm:0< m) (I J:Finset ℕ)
    (hI:∀p∈I,0< p) (hJ:∀q∈J,0< q ∧ q< P)
    (F:ℕ→ℕ→ℂ) (C:ℝ) (hC:0≤ C)
    (h70:∀alpha:↥I→ℂ,∀beta:↥J→ℂ,
      (∀p,‖alpha p‖≤1)→(∀q,‖beta q‖≤1)→
        ‖d1de (fun p:↥I=> fun q:↥J=> F p q) alpha beta‖≤ C):
    ‖∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F p q else 0‖≤
      C*(2+Real.log (P:ℝ)):=by
  classical
  let alpha:↥I→ℂ:=fun p=> if p.val∣m then 0 else 1
  let beta:↥J→ℂ:=fun q=> if q.val∣m then 0 else 1
  have ha:∀p,‖alpha p‖≤1:=by intro p;dsimp [alpha];split_ifs <;> simp
  have hb:∀q,‖beta q‖≤1:=by intro q;dsimp [beta];split_ifs <;> simp
  have hq:∀q:↥J,0< q.val ∧ q.val< P:=fun q=> hJ q.val q.property
  have hM:∀p:↥I,N/(m*p.val)< P:=fun p=>(Nat.div_le_self N (m*p.val)).trans_lt hN
  have h:=d2dd P hOdd (fun p:↥I=> fun q:↥J=> F p q)
    alpha beta ha hb (fun q:↥J=> q.val) hq (fun p:↥I=> N/(m*p.val)) hM C hC h70
  have hid:(∑p:↥I,∑q:↥J,if q.val≤ N/(m*p.val) then alpha p*beta q*F p q else 0)=
      ∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F p q else 0:=by
    simp only [alpha,beta]
    rw [←sum_coe_sort I]
    apply sum_congr rfl
    intro p hp
    rw [←sum_coe_sort J]
    apply sum_congr rfl
    intro q hq
    have hmp:0< m*p.val:=Nat.mul_pos hm (hI p.val p.property)
    have hcut:q.val≤ N/(m*p.val)↔m*p.val*q.val≤ N:=by
      rw [Nat.le_div_iff_mul_le hmp,Nat.mul_comm q.val (m*p.val)]
    by_cases hpm:p.val∣m <;> by_cases hqm:q.val∣m <;> simp [hpm,hqm,hcut]
  rwa [hid] at h
end N16

namespace Nac
end Nac

namespace Nbd
open Finset Nac
def d318 (p n:ℕ):Prop:=p∣n ∧ ¬p*p∣n
instance (p n:ℕ):Decidable (d318 p n):=inferInstanceAs (Decidable (p∣n ∧ ¬p*p∣n))
def d314 (Q:Finset ℕ) (n:ℕ):ℕ:=(Q.filter (fun p=> d318 p n)).card
lemma d319 (m r p:ℕ) (hr:r.Prime) (hp:p.Prime) (hne:r≠p):
    d318 r (m*p)↔d318 r m:=by
  have hc:r.Coprime p:=(Nat.coprime_primes hr hp).mpr hne
  have hs:(r*r).Coprime p:=by simpa only [pow_two] using hc.pow_left 2
  unfold d318
  rw [hc.dvd_mul_right,hs.dvd_mul_right]
lemma d20f (m p:ℕ) (hp:p.Prime) (hpm:¬p∣m):
    ¬p*p∣m*p:=by
  intro hd
  have hd':p*p∣p*m:=by simpa only [mul_comm] using hd
  exact hpm ((Nat.mul_dvd_mul_iff_left hp.pos).mp hd')
theorem d315 (Q:Finset ℕ) (hQ:∀r∈Q,r.Prime)
    (m p:ℕ) (hpQ:p∈Q) (hpm:¬p∣m):
    d314 Q (m*p)=d314 Q m+1:=by
  have hp:p.Prime:=hQ p hpQ
  have he:Q.filter (fun r=> d318 r (m*p))=
      insert p (Q.filter (fun r=> d318 r m)):=by
    ext r
    by_cases hrp:r=p
    · subst r
      have hnew:d318 p (m*p):=
        ⟨dvd_mul_left p m,d20f m p hp hpm⟩
      simp [hpQ,hnew]
    · by_cases hr:r∈Q
      · simp only [mem_filter,hr,true_and,mem_insert,hrp,false_or]
        exact d319 m r p (hQ r hr) hp hrp
      · simp [hr,hrp]
  have hpnot:p∉Q.filter (fun r=> d318 r m):=by
    intro h
    exact hpm (mem_filter.mp h).2.1
  unfold d314
  rw [he,card_insert_of_notMem hpnot]
theorem d316 (Q:Finset ℕ) (hQ:∀r∈Q,r.Prime)
    (m p:ℕ) (hp:p.Prime) (hpQ:p∉Q):
    d314 Q (m*p)=d314 Q m:=by
  have he:Q.filter (fun r=> d318 r (m*p))=Q.filter (fun r=> d318 r m):=by
    ext r
    by_cases hr:r∈Q
    · have hrp:r≠p:=fun he=> hpQ (he ▸ hr)
      simpa only [mem_filter,hr,true_and] using
        d319 m r p (hQ r hr) hp hrp
    · simp [hr]
  exact congrArg Finset.card he
theorem daf (I J:Finset ℕ) (hI:∀p∈I,p.Prime)
    (hJ:∀q∈J,q.Prime) (hIJ:Disjoint I J) (m p q:ℕ)
    (hpI:p∈I) (hqJ:q∈J) (hpm:¬p∣m) (hqm:¬q∣m):
    d314 I (m*p*q)=d314 I m+1 ∧
      d314 J (m*p*q)=d314 J m+1:=by
  have hpJ:p∉J:=fun hpJ=>(disjoint_left.mp hIJ) hpI hpJ
  have hqI:q∉I:=fun hqI=>(disjoint_left.mp hIJ) hqI hqJ
  constructor
  · rw [d316 I hI (m*p) q (hJ q hqJ) hqI]
    exact d315 I hI m p hpI hpm
  · rw [show m*p*q=(m*q)*p by ring]
    rw [d316 J hJ (m*q) p (hI p hpI) hpJ]
    exact d315 J hJ m q hqJ hqm
theorem d31e (m n p q:ℕ) (hp:d318 p n)
    (hq:d318 q n) (hn:n=m*p*q):¬p∣m ∧ ¬q∣m:=by
  constructor
  · rintro ⟨t,ht⟩
    apply hp.2
    refine ⟨t*q,?_⟩
    rw [hn,ht]
    ring
  · rintro ⟨t,ht⟩
    apply hq.2
    refine ⟨t*p,?_⟩
    rw [hn,ht]
    ring
noncomputable def d50 (I J:Finset ℕ) (m:ℕ):ℝ:=
  1/(((d314 I m+1:ℕ):ℝ)*((d314 J m+1:ℕ):ℝ))
theorem d51 (I J:Finset ℕ) (m:ℕ):
    0≤ d50 I J m ∧ d50 I J m≤1:=by
  have hI:(1:ℝ)≤((d314 I m+1:ℕ):ℝ):=by exact_mod_cast Nat.le_add_left 1 _
  have hJ:(1:ℝ)≤((d314 J m+1:ℕ):ℝ):=by exact_mod_cast Nat.le_add_left 1 _
  have hp:1≤((d314 I m+1:ℕ):ℝ)*((d314 J m+1:ℕ):ℝ):=
    one_le_mul_of_one_le_of_one_le hI hJ
  exact ⟨by unfold d50;positivity,
    (one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) hp).trans_eq (by norm_num)⟩
theorem d320 (I J:Finset ℕ) (hI:∀p∈I,p.Prime)
    (hJ:∀q∈J,q.Prime) (hIJ:Disjoint I J) (m n p q:ℕ)
    (hpI:p∈I) (hqJ:q∈J) (hp:d318 p n)
    (hq:d318 q n) (hn:n=m*p*q):
    1/((d314 I n:ℝ)*(d314 J n:ℝ))=d50 I J m:=by
  obtain ⟨hpm,hqm⟩:=d31e m n p q hp hq hn
  obtain ⟨hIc,hJc⟩:=daf I J hI hJ hIJ m p q hpI hqJ hpm hqm
  rw [hn,hIc,hJc]
  rfl
end Nbd

namespace Nd5
open Finset Nbd
theorem d31f (m p q:ℕ)
    (hp:p.Prime) (hq:q.Prime) (hne:p≠q):
    (d318 p (m*p*q) ∧ d318 q (m*p*q))↔¬p∣m ∧ ¬q∣m:=by
  constructor
  · rintro ⟨hpD,hqD⟩
    exact d31e m (m*p*q) p q hpD hqD rfl
  · rintro ⟨hpm,hqm⟩
    constructor
    · apply (d319 (m*p) p q hp hq hne).mpr
      exact ⟨dvd_mul_left p m,d20f m p hp hpm⟩
    · rw [show m*p*q=(m*q)*p by ring]
      apply (d319 (m*q) q p hq hp hne.symm).mpr
      exact ⟨dvd_mul_left q m,d20f m q hq hqm⟩
theorem d31c (I J:Finset ℕ) (n:ℕ):
    (∑p∈I.filter (fun p=> d318 p n),
      ∑q∈J.filter (fun q=> d318 q n),
        (1:ℂ)/((d314 I n:ℂ)*(d314 J n:ℂ)))=
      if 0< d314 I n ∧ 0< d314 J n then (1:ℂ) else 0:=by
  classical
  by_cases hI:0< d314 I n
  · by_cases hJ:0< d314 J n
    · rw [if_pos ⟨hI,hJ⟩]
      have hIR:(d314 I n:ℂ)≠0:=by exact_mod_cast ne_of_gt hI
      have hJR:(d314 J n:ℂ)≠0:=by exact_mod_cast ne_of_gt hJ
      simp only [sum_const,nsmul_eq_mul]
      change (d314 I n:ℂ)*((d314 J n:ℂ)*
        (1/((d314 I n:ℂ)*(d314 J n:ℂ))))=1
      field_simp [hIR,hJR]
      <;> ring
    · have h0:d314 J n=0:=by omega
      simp only [sum_const,nsmul_eq_mul]
      change (d314 I n:ℂ)*((d314 J n:ℂ)*
        (1/((d314 I n:ℂ)*(d314 J n:ℂ))))=_
      simp [h0,hJ]
  · have h0:d314 I n=0:=by omega
    simp only [sum_const,nsmul_eq_mul]
    change (d314 I n:ℂ)*((d314 J n:ℂ)*
      (1/((d314 I n:ℂ)*(d314 J n:ℂ))))=_
    simp [h0,hI]
theorem d31d (I J:Finset ℕ) (n:ℕ) (F:ℕ→ℂ):
    (∑p∈I.filter (fun p=> d318 p n),
      ∑q∈J.filter (fun q=> d318 q n),
        F n/((d314 I n:ℂ)*(d314 J n:ℂ)))=
      if 0< d314 I n ∧ 0< d314 J n then F n else 0:=by
  have h:=congrArg (fun z:ℂ=> F n*z) (d31c I J n)
  simpa only [mul_sum,mul_ite,mul_one,mul_zero,div_eq_mul_inv,one_mul,mul_assoc] using h
end Nd5

namespace Nd6
open Finset Nbd Nd5
open N89
lemma d39c (I J:Finset ℕ) (n:ℕ) (F:ℕ→ℂ):
    (∑p∈I,∑q∈J,if d318 p n ∧ d318 q n then
      F n/((d314 I n:ℂ)*(d314 J n:ℂ)) else 0)=
        if 0< d314 I n ∧ 0< d314 J n then F n else 0:=by
  have h:=d31d I J n F
  have he:(∑p∈I,∑q∈J,if d318 p n ∧ d318 q n then
      F n/((d314 I n:ℂ)*(d314 J n:ℂ)) else 0)=
        ∑p∈I.filter (fun p=> d318 p n),
          ∑q∈J.filter (fun q=> d318 q n),
            F n/((d314 I n:ℂ)*(d314 J n:ℂ)):=by
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases hpn:d318 p n
    · simp only [hpn,true_and,if_true,sum_filter]
    · simp [hpn]
  exact he.trans h
theorem d24d (N:ℕ) (I J:Finset ℕ)
    (hI:∀p∈I,p.Prime) (hJ:∀q∈J,q.Prime) (hIJ:Disjoint I J)
    (p q:ℕ) (hpI:p∈I) (hqJ:q∈J) (F:ℕ→ℂ):
    (∑n∈Ioc 0 N,if d318 p n ∧ d318 q n then
      F n/((d314 I n:ℂ)*(d314 J n:ℂ)) else 0)=
        ∑m∈Ioc 0 (N/(p*q)),if ¬p∣m ∧ ¬q∣m then
          (d50 I J m:ℂ)*F (m*p*q) else 0:=by
  classical
  have hp:p.Prime:=hI p hpI
  have hq:q.Prime:=hJ q hqJ
  have hpq:p≠q:=by
    intro he
    exact (disjoint_left.mp hIJ) hpI (by simpa only [he] using hqJ)
  have hc:p.Coprime q:=(Nat.coprime_primes hp hq).mpr hpq
  let G:ℕ→ℂ:=fun n=> if d318 p n ∧ d318 q n then
    F n/((d314 I n:ℂ)*(d314 J n:ℂ)) else 0
  have hr:(∑n∈Ioc 0 N,G n)=∑n∈(Ioc 0 N).filter (fun n=> p*q∣n),G n:=by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn hnot
    have hnd:¬p*q∣n:=by simpa only [mem_filter,hn,true_and] using hnot
    have hcond:¬(d318 p n ∧ d318 q n):=by
      rintro ⟨hpn,hqn⟩
      exact hnd (hc.mul_dvd_of_dvd_of_dvd hpn.1 hqn.1)
    simp only [G,if_neg hcond]
  change (∑n∈Ioc 0 N,G n)=_
  rw [hr,d364 N (p*q) (Nat.mul_pos hp.pos hq.pos) G]
  apply sum_congr rfl
  intro m hm
  change (if d318 p (m*(p*q)) ∧ d318 q (m*(p*q)) then
    F (m*(p*q))/((d314 I (m*(p*q)):ℂ)*(d314 J (m*(p*q)):ℂ)) else 0)=_
  simp only [←mul_assoc]
  by_cases hgood:¬p∣m ∧ ¬q∣m
  · have hcond:=(d31f m p q hp hq hpq).mpr hgood
    rw [if_pos hcond,if_pos hgood]
    have hw:=d320 I J hI hJ hIJ m (m*p*q) p q hpI hqJ
      hcond.1 hcond.2 rfl
    have hwC:=congrArg (fun z:ℝ=>(z:ℂ)) hw
    push_cast at hwC
    calc
      F (m*p*q)/((d314 I (m*p*q):ℂ)*(d314 J (m*p*q):ℂ))=
          (1/((d314 I (m*p*q):ℂ)*(d314 J (m*p*q):ℂ)))*F (m*p*q):=by ring
      _=(d50 I J m:ℂ)*F (m*p*q):=by rw [hwC]
  · have hcond:¬(d318 p (m*p*q) ∧ d318 q (m*p*q)):=
      fun h=> hgood ((d31f m p q hp hq hpq).mp h)
    rw [if_neg hcond,if_neg hgood]
theorem d31b (N:ℕ) (I J:Finset ℕ)
    (hI:∀p∈I,p.Prime) (hJ:∀q∈J,q.Prime) (hIJ:Disjoint I J)
    (F:ℕ→ℂ):
    (∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0)=
      ∑p∈I,∑q∈J,∑m∈Ioc 0 (N/(p*q)),if ¬p∣m ∧ ¬q∣m then
        (d50 I J m:ℂ)*F (m*p*q) else 0:=by
  calc
    _=∑n∈Ioc 0 N,∑p∈I,∑q∈J,if d318 p n ∧ d318 q n then
        F n/((d314 I n:ℂ)*(d314 J n:ℂ)) else 0:=by
      apply sum_congr rfl
      intro n hn
      exact (d39c I J n F).symm
    _=∑p∈I,∑n∈Ioc 0 N,∑q∈J,if d318 p n ∧ d318 q n then
        F n/((d314 I n:ℂ)*(d314 J n:ℂ)) else 0:=sum_comm
    _=∑p∈I,∑q∈J,∑n∈Ioc 0 N,if d318 p n ∧ d318 q n then
        F n/((d314 I n:ℂ)*(d314 J n:ℂ)) else 0:=by
      apply sum_congr rfl
      intro p hp
      exact sum_comm
    _=∑p∈I,∑q∈J,∑m∈Ioc 0 (N/(p*q)),if ¬p∣m ∧ ¬q∣m then
        (d50 I J m:ℂ)*F (m*p*q) else 0:=by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      exact d24d N I J hI hJ hIJ p q hp hq F
end Nd6

namespace N15
open Finset Nbd Nd6
theorem d105 {G:Type*} [AddCommMonoid G]
    (N d:ℕ) (hd:0< d) (F:ℕ→G):
    (∑m∈Ioc 0 (N/d),F m)=∑m∈Ioc 0 N,if m*d≤ N then F m else 0:=by
  classical
  rw [←sum_filter]
  congr 1
  ext m
  simp only [mem_Ioc,mem_filter]
  constructor
  · rintro ⟨hm0,hmN⟩
    exact ⟨⟨hm0,hmN.trans (Nat.div_le_self _ _)⟩,(Nat.le_div_iff_mul_le hd).mp hmN⟩
  · rintro ⟨⟨hm0,hmN⟩,hprod⟩
    exact ⟨hm0,(Nat.le_div_iff_mul_le hd).mpr hprod⟩
theorem d31a (N:ℕ) (I J:Finset ℕ)
    (hI:∀p∈I,p.Prime) (hJ:∀q∈J,q.Prime) (hIJ:Disjoint I J)
    (F:ℕ→ℂ):
    (∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0)=
      ∑m∈Ioc 0 N,(d50 I J m:ℂ)*
        (∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0):=by
  classical
  rw [d31b N I J hI hJ hIJ F]
  calc
    _=∑p∈I,∑q∈J,∑m∈Ioc 0 N,if m*(p*q)≤ N then
        (if ¬p∣m ∧ ¬q∣m then (d50 I J m:ℂ)*F (m*p*q) else 0) else 0:=by
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro q hq
      exact d105 N (p*q) (Nat.mul_pos (hI p hp).pos (hJ q hq).pos) _
    _=∑p∈I,∑m∈Ioc 0 N,∑q∈J,if m*(p*q)≤ N then
        (if ¬p∣m ∧ ¬q∣m then (d50 I J m:ℂ)*F (m*p*q) else 0) else 0:=by
      apply sum_congr rfl
      intro p hp
      exact sum_comm
    _=∑m∈Ioc 0 N,∑p∈I,∑q∈J,if m*(p*q)≤ N then
        (if ¬p∣m ∧ ¬q∣m then (d50 I J m:ℂ)*F (m*p*q) else 0) else 0:=sum_comm
    _=∑m∈Ioc 0 N,(d50 I J m:ℂ)*
        (∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0):=by
      apply sum_congr rfl
      intro m hm
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      simp only [←mul_assoc]
      split_ifs <;> simp_all
theorem d59 (N A B:ℕ) (hA:0< A) (hB:0< B)
    (I J:Finset ℕ) (hI:∀p∈I,A≤ p) (hJ:∀q∈J,B≤ q)
    (w:ℕ→ℂ) (F:ℕ→ℂ):
    (∑m∈Ioc 0 N,w m*
      (∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0))=
        ∑m∈Ioc 0 (N/(A*B)),w m*
          (∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0):=by
  classical
  symm
  apply sum_subset
  · intro m hm
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,
      (mem_Ioc.mp hm).2.trans (Nat.div_le_self _ _)⟩
  · intro m hm hnot
    have hm0:0< m:=(mem_Ioc.mp hm).1
    have hmBig:N/(A*B)< m:=by
      have hnotLE:¬m≤ N/(A*B):=fun h=> hnot (mem_Ioc.mpr ⟨hm0,h⟩)
      omega
    have hprod:N< m*(A*B):=by
      by_contra h
      have hle:m≤ N/(A*B):=(Nat.le_div_iff_mul_le (Nat.mul_pos hA hB)).mpr (by omega)
      omega
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro p hp
    apply sum_eq_zero
    intro q hq
    have hlower:m*(A*B)≤ m*p*q:=by
      simpa only [mul_assoc] using Nat.mul_le_mul_left m (Nat.mul_le_mul (hI p hp) (hJ q hq))
    have hbad:¬(¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N):=by
      rintro ⟨hpm,hqm,hN⟩
      exact (not_le_of_gt hprod) (hlower.trans hN)
    exact if_neg hbad
end N15

namespace N14
open Finset N15 Nbd
theorem d52 (I J:Finset ℕ) (m:ℕ):
    ‖(d50 I J m:ℂ)‖≤1:=by
  obtain ⟨h0,h1⟩:=d51 I J m
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h0] using h1
theorem d5a (N A B:ℕ) (hA:0< A) (hB:0< B)
    (I J:Finset ℕ) (hI:∀p∈I,A≤ p) (hJ:∀q∈J,B≤ q)
    (w:ℕ→ℂ) (F:ℕ→ℂ) (E:ℝ) (hE:0≤ E)
    (hw:∀m∈Ioc 0 (N/(A*B)),‖w m‖≤1)
    (hblock:∀m∈Ioc 0 (N/(A*B)),
      ‖∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0‖≤
        (A:ℝ)*(B:ℝ)*E):
    ‖∑m∈Ioc 0 N,w m*
      (∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖≤(N:ℝ)*E:=by
  rw [d59 N A B hA hB I J hI hJ w F]
  have hdiv:((N/(A*B):ℕ):ℝ)*((A:ℝ)*(B:ℝ))≤(N:ℝ):=by
    exact_mod_cast Nat.div_mul_le_self N (A*B)
  calc
    _≤∑m∈Ioc 0 (N/(A*B)),‖w m*
        (∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖:=norm_sum_le _ _
    _≤∑m∈Ioc 0 (N/(A*B)),(A:ℝ)*(B:ℝ)*E:=by
      apply sum_le_sum
      intro m hm
      rw [norm_mul]
      calc
        _≤1*‖∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0‖:=
          mul_le_mul_of_nonneg_right (hw m hm) (norm_nonneg _)
        _≤(A:ℝ)*(B:ℝ)*E:=by simpa only [one_mul] using hblock m hm
    _=((N/(A*B):ℕ):ℝ)*((A:ℝ)*(B:ℝ)*E):=by simp
    _=(((N/(A*B):ℕ):ℝ)*((A:ℝ)*(B:ℝ)))*E:=by ring
    _≤(N:ℝ)*E:=mul_le_mul_of_nonneg_right hdiv hE
end N14

namespace Nab
open Finset Naa N16 N14
  N7c
theorem d278 (P N A B U V k l:ℕ) [Fact P.Prime]
    (hOdd:Odd P) (hN:N< P) (hA:0< A) (hB:0< B) (hU:0< U) (hV:0< V)
    (I J:Finset ℕ)
    (hI:∀p∈I,p.Prime ∧ A≤ p ∧ p≤ U ∧ p< P)
    (hJ:∀q∈J,q.Prime ∧ B≤ q ∧ q≤ V ∧ q< P)
    (w:ℕ→ℂ) (hw:∀m∈Ioc 0 N,‖w m‖≤1)
    (ψ:AddChar (ZMod P) ℂ) (hψ:ψ≠1) (a:ZMod P) (ha:a≠0)
    (hk:0< k) (hl:0< l) (eta:ℝ)
    (hA1:(1/2+4*eta)*Real.log (P:ℝ)≤(k:ℝ)*Real.log (U:ℝ))
    (hA2:(1/2+4*eta)*Real.log (P:ℝ)≤ Real.log (P:ℝ)-((k-1:ℕ):ℝ)*Real.log (U:ℝ))
    (hB1:(1/2:ℝ)*Real.log (P:ℝ)≤(l:ℝ)*Real.log (V:ℝ))
    (hB2:(1/2:ℝ)*Real.log (P:ℝ)≤ Real.log (P:ℝ)-((l-1:ℕ):ℝ)*Real.log (V:ℝ))
    (hkBudget:1000*(k:ℝ)^2≤ eta*Real.log (P:ℝ))
    (hlBudget:1000*(l:ℝ)^2≤ eta*Real.log (P:ℝ)):
    ‖∑m∈Ioc 0 N,w m*(∑p∈I,∑q∈J,
      if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then ψ (a*((m*p*q:ℕ):ZMod P)⁻¹) else 0)‖≤
      (N:ℝ)*(((U:ℝ)*(V:ℝ))/((A:ℝ)*(B:ℝ)))*
        Real.exp (-eta*Real.log (P:ℝ)/((k:ℝ)*(l:ℝ)))*(2+Real.log (P:ℝ)):=by
  classical
  let E:ℝ:=(((U:ℝ)*(V:ℝ))/((A:ℝ)*(B:ℝ)))*
    Real.exp (-eta*Real.log (P:ℝ)/((k:ℝ)*(l:ℝ)))*(2+Real.log (P:ℝ))
  let C:ℝ:=((U:ℝ)*(V:ℝ))*Real.exp (-eta*Real.log (P:ℝ)/((k:ℝ)*(l:ℝ)))
  have hlog:0≤ Real.log (P:ℝ):=Real.log_natCast_nonneg P
  have hE:0≤ E:=by dsimp [E];positivity
  have hC:0≤ C:=by dsimp [C];positivity
  have hI':∀p∈I,p.Prime ∧ p≤ U ∧ p< P:=fun p hp=>⟨(hI p hp).1,(hI p hp).2.2⟩
  have hJ':∀q∈J,q.Prime ∧ q≤ V ∧ q< P:=fun q hq=>⟨(hJ q hq).1,(hJ q hq).2.2⟩
  have hAB:((A:ℝ)*(B:ℝ))≠0:=mul_ne_zero (by exact_mod_cast ne_of_gt hA) (by exact_mod_cast ne_of_gt hB)
  have hcoef:C*(2+Real.log (P:ℝ))=(A:ℝ)*(B:ℝ)*E:=by
    dsimp [C,E]
    field_simp [hAB]
    <;> ring
  have hblock:∀m∈Ioc 0 (N/(A*B)),
      ‖∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then ψ (a*((m*p*q:ℕ):ZMod P)⁻¹) else 0‖≤
        (A:ℝ)*(B:ℝ)*E:=by
    intro m hm
    have hm0:0< m:=(mem_Ioc.mp hm).1
    have hmN:m≤ N:=(mem_Ioc.mp hm).2.trans (Nat.div_le_self N (A*B))
    have hmP:m< P:=hmN.trans_lt hN
    have hmZ:(m:ZMod P)≠0:=by
      intro hz
      exact (Nat.not_dvd_of_pos_of_lt hm0 hmP) ((ZMod.natCast_eq_zero_iff m P).mp hz)
    let am:ZMod P:=a*(m:ZMod P)⁻¹
    have ham:am≠0:=mul_ne_zero ha (inv_ne_zero hmZ)
    let F:ℕ→ℕ→ℂ:=fun p q=> ψ (am*(p:ZMod P)⁻¹*(q:ZMod P)⁻¹)
    have h70:∀alpha:↥I→ℂ,∀beta:↥J→ℂ,
        (∀p,‖alpha p‖≤1)→(∀q,‖beta q‖≤1)→
          ‖d1de (fun p:↥I=> fun q:↥J=> F p q) alpha beta‖≤ C:=by
      intro alpha beta halpha hbeta
      exact d280 P U V k l hU hV I J hI' hJ'
        alpha beta ψ hψ am ham halpha hbeta hk hl eta hA1 hA2 hB1 hB2 hkBudget hlBudget
    have hcut:=d58 P N m hOdd hN hm0 I J
      (fun p hp=>(hI p hp).1.pos) (fun q hq=>⟨(hJ q hq).1.pos,(hJ q hq).2.2.2⟩)
      F C hC h70
    have hF:∀p q:ℕ,ψ (a*((m*p*q:ℕ):ZMod P)⁻¹)=F p q:=by
      intro p q
      dsimp [F,am]
      congr 1
      simp only [Nat.cast_mul,mul_inv_rev]
      ring
    have hn:‖∑p∈I,∑q∈J,if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then ψ (a*((m*p*q:ℕ):ZMod P)⁻¹) else 0‖≤
        C*(2+Real.log (P:ℝ)):=by simpa only [hF] using hcut
    exact hn.trans_eq hcoef
  have hfull:=d5a N A B hA hB I J
    (fun p hp=>(hI p hp).2.1) (fun q hq=>(hJ q hq).2.1)
    w (fun n=> ψ (a*(n:ZMod P)⁻¹)) E hE
    (fun m hm=> hw m (mem_Ioc.mpr ⟨(mem_Ioc.mp hm).1,
      (mem_Ioc.mp hm).2.trans (Nat.div_le_self N (A*B))⟩)) hblock
  simpa only [E,mul_assoc] using hfull
end Nab

namespace N17
open Finset
theorem d24b (I J S T:Finset ℕ) (bi bj:ℕ→ℕ)
    (hI:∀p∈I,bi p∈S) (hJ:∀q∈J,bj q∈T) (G:ℕ→ℕ→ℂ):
    (∑p∈I,∑q∈J,G p q)=∑i∈S,∑j∈T,
      ∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),G p q:=by
  calc
    _=∑i∈S,∑p∈I.filter (fun p=> bi p=i),∑q∈J,G p q:=
      (sum_fiberwise_of_maps_to hI (fun p=>∑q∈J,G p q)).symm
    _=∑i∈S,∑p∈I.filter (fun p=> bi p=i),∑j∈T,∑q∈J.filter (fun q=> bj q=j),G p q:=by
      apply sum_congr rfl
      intro i hi
      apply sum_congr rfl
      intro p hp
      exact (sum_fiberwise_of_maps_to hJ (fun q=> G p q)).symm
    _=∑i∈S,∑j∈T,∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),G p q:=by
      apply sum_congr rfl
      intro i hi
      exact sum_comm
theorem d53 (N:ℕ) (I J S T:Finset ℕ) (bi bj:ℕ→ℕ)
    (hI:∀p∈I,bi p∈S) (hJ:∀q∈J,bj q∈T) (w F:ℕ→ℂ):
    (∑m∈Ioc 0 N,w m*(∑p∈I,∑q∈J,
      if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0))=
      ∑i∈S,∑j∈T,∑m∈Ioc 0 N,w m*
        (∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),
          if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0):=by
  calc
    _=∑m∈Ioc 0 N,∑i∈S,∑j∈T,w m*
        (∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),
          if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0):=by
      apply sum_congr rfl
      intro m hm
      rw [d24b I J S T bi bj hI hJ]
      simp only [mul_sum]
    _=∑i∈S,∑m∈Ioc 0 N,∑j∈T,w m*
        (∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),
          if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0):=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro i hi
      exact sum_comm
theorem d57 (N:ℕ) (I J S T:Finset ℕ) (bi bj:ℕ→ℕ)
    (hI:∀p∈I,bi p∈S) (hJ:∀q∈J,bj q∈T) (w F:ℕ→ℂ) (C:ℝ)
    (hrect:∀i∈S,∀j∈T,
      ‖∑m∈Ioc 0 N,w m*(∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),
        if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖≤ C):
    ‖∑m∈Ioc 0 N,w m*(∑p∈I,∑q∈J,
      if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖≤(S.card:ℝ)*(T.card:ℝ)*C:=by
  rw [d53 N I J S T bi bj hI hJ w F]
  calc
    _≤∑i∈S,‖∑j∈T,∑m∈Ioc 0 N,w m*
        (∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),
          if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖:=norm_sum_le _ _
    _≤∑i∈S,∑j∈T,C:=by
      apply sum_le_sum
      intro i hi
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j hj=> hrect i hi j hj))
    _=(S.card:ℝ)*(T.card:ℝ)*C:=by simp [mul_assoc]
end N17

namespace Nad
open Finset Nac
lemma d202 (N p:ℕ):
    (∑n∈Ioc 0 N,if p∣n then (1:ℝ) else 0)=((N/p:ℕ):ℝ):=by
  rw [←sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.Ioc_filter_dvd_card_eq_div]
end Nad

namespace Nf4
open Finset
variable {A:Type*} [DecidableEq A]
noncomputable def d383 (Q:Finset A) (f:A→ℝ) (m:ℕ):ℝ:=
  ∑S∈Q.powerset,if S.card≤ m then (-1:ℝ)^S.card*(∏p∈S,f p) else 0
noncomputable def d159 (Q:Finset A) (f:A→ℝ):ℝ:=∏p∈Q,(1-f p)
noncomputable def coefficient (Q:Finset A) (f:A→ℝ) (m:ℕ):ℝ:=
  ∑S∈Q.powerset,if S.card=m then (∏p∈S,f p) else 0
lemma d15b (Q:Finset A) (f:A→ℝ) (q:A) (hq:q∉Q):
    d159 (insert q Q) f=(1-f q)*d159 Q f:=by
  unfold d159
  rw [prod_insert hq]
lemma d389 (Q:Finset A) (f:A→ℝ):d383 Q f 0=1:=by
  unfold d383
  rw [sum_eq_single ∅]
  · simp
  · intro S hS hne
    have hc:S.card≠0:=card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hne)
    simp [show ¬S.card≤0 by omega]
  · simp
lemma d385 (Q:Finset A) (f:A→ℝ) (q:A) (hq:q∉Q) (m:ℕ):
    d383 (insert q Q) f (m+1)=d383 Q f (m+1)-f q*d383 Q f m:=by
  have hpoint:∀S∈Q.powerset,
      (if (insert q S).card≤ m+1 then (-1:ℝ)^(insert q S).card*(∏p∈insert q S,f p) else 0)=
        (-f q)*(if S.card≤ m then (-1:ℝ)^S.card*(∏p∈S,f p) else 0):=by
    intro S hS
    have hqS:q∉S:=notMem_mono (mem_powerset.mp hS) hq
    rw [card_insert_of_notMem hqS,prod_insert hqS,pow_succ]
    by_cases hc:S.card≤ m
    · rw [if_pos (Nat.succ_le_succ hc),if_pos hc]
      ring
    · have hc':¬S.card+1≤ m+1:=by omega
      simp [hc,hc']
  calc
    d383 (insert q Q) f (m+1)=d383 Q f (m+1)+
        ∑S∈Q.powerset,if (insert q S).card≤ m+1 then
          (-1:ℝ)^(insert q S).card*(∏p∈insert q S,f p) else 0:=by
      exact sum_powerset_insert hq _
    _=d383 Q f (m+1)+∑S∈Q.powerset,
        (-f q)*(if S.card≤ m then (-1:ℝ)^S.card*(∏p∈S,f p) else 0):=by
      exact congrArg (fun t=> d383 Q f (m+1)+t) (sum_congr rfl hpoint)
    _=d383 Q f (m+1)-f q*d383 Q f m:=by
      rw [←mul_sum]
      change d383 Q f (m+1)+(-f q)*d383 Q f m=_
      ring
lemma d15c (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p ∧ f p≤1):d159 Q f≤1:=by
  exact Finset.prod_le_one (fun p hp=> sub_nonneg.mpr (hf p hp).2)
    (fun p hp=> sub_le_self _ (hf p hp).1)
theorem d310 (f:A→ℝ):
    ∀Q:Finset A,(∀p∈Q,0≤ f p ∧ f p≤1)→∀m:ℕ,
      0≤(-1:ℝ)^m*(d383 Q f m-d159 Q f):=by
  intro Q
  induction Q using Finset.induction_on with
  | empty=>
    intro hf m
    simp [d383,d159]
  | @insert q Q hq ih=>
    intro hf m
    have hQ:∀p∈Q,0≤ f p ∧ f p≤1:=fun p hp=> hf p (mem_insert_of_mem hp)
    cases m with
    | zero=>
      rw [pow_zero,one_mul,d389]
      exact sub_nonneg.mpr (d15c (insert q Q) f hf)
    | succ m=>
      have he:(-1:ℝ)^(m+1)*(d383 (insert q Q) f (m+1)-d159 (insert q Q) f)=
          (-1:ℝ)^(m+1)*(d383 Q f (m+1)-d159 Q f)+
            f q*((-1:ℝ)^m*(d383 Q f m-d159 Q f)):=by
        rw [d385 Q f q hq,d15b Q f q hq]
        simp only [pow_succ]
        ring
      rw [he]
      exact add_nonneg (ih hQ (m+1)) (mul_nonneg (hf q (mem_insert_self _ _)).1 (ih hQ m))
theorem dd0 (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p ∧ f p≤1) (s:ℕ):d159 Q f≤ d383 Q f (2*s):=by
  have h:=d310 f Q hf (2*s)
  have hs:(-1:ℝ)^(2*s)=1:=by simp [pow_mul]
  rw [hs,one_mul] at h
  exact sub_nonneg.mp h
theorem d231 (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p ∧ f p≤1) (s:ℕ):d383 Q f (2*s+1)≤ d159 Q f:=by
  have h:=d310 f Q hf (2*s+1)
  have hs:(-1:ℝ)^(2*s+1)=-1:=by simp [pow_add,pow_mul]
  rw [hs] at h
  linarith
lemma d388 (Q:Finset A) (f:A→ℝ) (m:ℕ):
    d383 Q f (m+1)=d383 Q f m+(-1:ℝ)^(m+1)*coefficient Q f (m+1):=by
  have hpoint:∀S∈Q.powerset,
      (if S.card≤ m+1 then (-1:ℝ)^S.card*(∏p∈S,f p) else 0)=
        (if S.card≤ m then (-1:ℝ)^S.card*(∏p∈S,f p) else 0)+
          (-1:ℝ)^(m+1)*(if S.card=m+1 then (∏p∈S,f p) else 0):=by
    intro S hS
    by_cases hc:S.card≤ m
    · have hne:S.card≠m+1:=by omega
      simp [hc,Nat.le_succ_of_le hc,hne]
    · by_cases he:S.card=m+1
      · simp [he,hc]
      · have hn:¬S.card≤ m+1:=by omega
        simp [hc,he,hn]
  unfold d383 coefficient
  rw [sum_congr rfl hpoint,sum_add_distrib,←mul_sum]
theorem dce (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p ∧ f p≤1) (s:ℕ):
    d383 Q f (2*s+2)≤ d159 Q f+coefficient Q f (2*s+2):=by
  have h:=d231 Q f hf s
  have he:2*s+2=(2*s+1)+1:=by omega
  rw [he,d388]
  have hs:(-1:ℝ)^((2*s+1)+1)=1:=by
    rw [show (2*s+1)+1=2*(s+1) by omega]
    simp [pow_mul]
  rw [hs,one_mul]
  exact add_le_add h (le_refl _)
end Nf4

namespace Nd2
open Finset Nad Nf4
def db5 (n p:ℕ):ℝ:=if p∣n then 1 else 0
lemma db6 (n p:ℕ):
    0≤ db5 n p ∧ db5 n p≤1:=by
  unfold db5
  split_ifs <;> norm_num
theorem d284 (Q:Finset ℕ) (hQ:∀p∈Q,p.Prime) (n:ℕ):
    (∏p∈Q,db5 n p)=if (∏p∈Q,p)∣n then (1:ℝ) else 0:=by
  by_cases hall:∀p∈Q,p∣n
  · have hd:(∏p∈Q,p)∣n:=prod_primes_dvd n (fun p hp=>(hQ p hp).prime) hall
    rw [if_pos hd]
    exact prod_eq_one (fun p hp=> by simp [db5,hall p hp])
  · push_neg at hall
    obtain ⟨p,hp,hd⟩:=hall
    have hnot:¬(∏q∈Q,q)∣n:=fun h=> hd ((dvd_prod_of_mem (fun q:ℕ=> q) hp).trans h)
    rw [if_neg hnot]
    exact prod_eq_zero hp (by simp [db5,hd])
theorem d15d (Q:Finset ℕ) (n:ℕ):
    d159 Q (db5 n)=
      if (∀p∈Q,¬p∣n) then (1:ℝ) else 0:=by
  classical
  unfold d159
  by_cases hall:∀p∈Q,¬p∣n
  · rw [if_pos hall]
    exact prod_eq_one (fun p hp=> by simp [db5,hall p hp])
  · push_neg at hall
    obtain ⟨p,hp,hd⟩:=hall
    rw [if_neg (by intro h;exact h p hp hd)]
    exact prod_eq_zero hp (by simp [db5,hd])
theorem d35b (N:ℕ) (Q:Finset ℕ) (hQ:∀p∈Q,p.Prime):
    (∑n∈Ioc 0 N,∏p∈Q,db5 n p)=((N/(∏p∈Q,p):ℕ):ℝ):=by
  simp_rw [d284 Q hQ]
  exact d202 N (∏p∈Q,p)
theorem d2b1 (Q:Finset ℕ):
    (∏p∈Q,1/(p:ℝ))=1/((∏p∈Q,p:ℕ):ℝ):=by
  simp only [prod_div_distrib,prod_const_one,Nat.cast_prod]
end Nd2

namespace Ndc
open Finset
variable {A:Type*} [DecidableEq A]
def d326 (Q:Finset A) (m:ℕ):Finset (Finset A):=
  Q.powerset.filter (fun S=> S.card≤ m)
lemma d328 (Q:Finset A) (m j:ℕ) (hj:j≤ m):
    (d326 Q m).filter (fun S=> S.card=j)=Q.powersetCard j:=by
  ext S
  simp only [d326,mem_filter,mem_powerset,mem_powersetCard]
  constructor
  · rintro ⟨⟨hS,hm⟩,he⟩
    exact ⟨hS,he⟩
  · rintro ⟨hS,he⟩
    exact ⟨⟨hS,he.symm ▸ hj⟩,he⟩
theorem d327 (Q:Finset A) (m:ℕ):
    (d326 Q m).card≤(m+1)*(Q.card+1)^m:=by
  have hm:∀S∈d326 Q m,S.card∈range (m+1):=by
    intro S hS
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp hS).2)
  have he:=card_eq_sum_card_fiberwise hm
  rw [he]
  calc
    _≤∑j∈range (m+1),(Q.card+1)^m:=by
      apply sum_le_sum
      intro j hj
      have hjm:j≤ m:=Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [d328 Q m j hjm,card_powersetCard]
      calc
        Q.card.choose j≤ Q.card^j:=Nat.choose_le_pow _ _
        _≤(Q.card+1)^j:=pow_le_pow_left₀ (Nat.zero_le _) (Nat.le_succ _) j
        _≤(Q.card+1)^m:=Nat.pow_le_pow_right (Nat.succ_pos _) hjm
    _=(m+1)*(Q.card+1)^m:=by simp
end Ndc

namespace Ne5
open Finset Nf4 Ndc
open Nd2 Nad
def d35a (S:Finset ℕ):ℕ:=∏p∈S,p
noncomputable def d147 (N:ℕ) (Q:Finset ℕ) (m:ℕ):ℝ:=
  ∑S∈d326 Q m,(-1:ℝ)^S.card*((N/d35a S:ℕ):ℝ)
lemma d384 (Q:Finset ℕ) (f:ℕ→ℝ) (m:ℕ):
    d383 Q f m=∑S∈d326 Q m,(-1:ℝ)^S.card*(∏p∈S,f p):=by
  unfold d383 d326
  rw [sum_filter]
theorem d36c (N:ℕ) (Q:Finset ℕ)
    (hQ:∀p∈Q,p.Prime) (m:ℕ):
    (∑n∈Ioc 0 N,d383 Q (db5 n) m)=d147 N Q m:=by
  unfold d147
  simp_rw [d384]
  rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  have h9c:∀p∈S,p.Prime:=fun p hp=> hQ p ((mem_powerset.mp (mem_filter.mp hS).1) hp)
  rw [←mul_sum,d35b N S h9c]
  rfl
theorem d2a0 (N:ℕ) (Q:Finset ℕ) (m:ℕ):
    (∑S∈d326 Q m,(-1:ℝ)^S.card*((N:ℝ)/(d35a S:ℝ)))=
      (N:ℝ)*d383 Q (fun p=>1/(p:ℝ)) m:=by
  rw [d384,mul_sum]
  apply sum_congr rfl
  intro S hS
  rw [d2b1]
  dsimp only [d35a]
  ring
lemma d148 (N d:ℕ):
    |((N/d:ℕ):ℝ)-(N:ℝ)/(d:ℝ)|≤1:=by
  have hU:((N/d:ℕ):ℝ)≤(N:ℝ)/(d:ℝ):=Nat.cast_div_le
  have hL:=Nat.lt_floor_add_one ((N:ℝ)/(d:ℝ))
  rw [Nat.floor_div_eq_div] at hL
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma d30e (N d j:ℕ):
    (-1:ℝ)^j*((N/d:ℕ):ℝ)≤(-1:ℝ)^j*((N:ℝ)/(d:ℝ))+1:=by
  have he:(-1:ℝ)^j*(((N/d:ℕ):ℝ)-(N:ℝ)/(d:ℝ))≤1:=by
    calc
      _≤|(-1:ℝ)^j*(((N/d:ℕ):ℝ)-(N:ℝ)/(d:ℝ))|:=le_abs_self _
      _=|((N/d:ℕ):ℝ)-(N:ℝ)/(d:ℝ)|:=by rw [abs_mul];simp [abs_pow]
      _≤1:=d148 N d
  calc
    (-1:ℝ)^j*((N/d:ℕ):ℝ)=(-1:ℝ)^j*((N:ℝ)/(d:ℝ))+
        (-1:ℝ)^j*(((N/d:ℕ):ℝ)-(N:ℝ)/(d:ℝ)):=by ring
    _≤(-1:ℝ)^j*((N:ℝ)/(d:ℝ))+1:=add_le_add (le_refl _) he
theorem d14a (N:ℕ) (Q:Finset ℕ) (m:ℕ):
    d147 N Q m≤(N:ℝ)*d383 Q (fun p=>1/(p:ℝ)) m+
      ((d326 Q m).card:ℝ):=by
  calc
    d147 N Q m≤∑S∈d326 Q m,
        ((-1:ℝ)^S.card*((N:ℝ)/(d35a S:ℝ))+1):=
      sum_le_sum (fun S hS=> d30e N (d35a S) S.card)
    _=(∑S∈d326 Q m,(-1:ℝ)^S.card*((N:ℝ)/(d35a S:ℝ)))+
        ((d326 Q m).card:ℝ):=by simp [sum_add_distrib]
    _=(N:ℝ)*d383 Q (fun p=>1/(p:ℝ)) m+((d326 Q m).card:ℝ):=by
      rw [d2a0]
end Ne5

namespace N9
open Finset Nf4
variable {A:Type*} [DecidableEq A]
theorem d4e (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p) (m:ℕ):
    (2:ℝ)^m*coefficient Q f m≤ Real.exp (2*∑p∈Q,f p):=by
  have hpoint:∀S∈Q.powerset,
      (2:ℝ)^m*(if S.card=m then (∏p∈S,f p) else 0)=
        if S.card=m then (∏p∈S,2*f p) else 0:=by
    intro S hS
    by_cases hc:S.card=m
    · simp [hc,prod_mul_distrib]
    · simp [hc]
  calc
    (2:ℝ)^m*coefficient Q f m=
        ∑S∈Q.powerset,if S.card=m then (∏p∈S,2*f p) else 0:=by
      unfold coefficient
      rw [mul_sum]
      exact sum_congr rfl hpoint
    _≤∑S∈Q.powerset,∏p∈S,2*f p:=by
      apply sum_le_sum
      intro S hS
      split_ifs
      · exact le_refl _
      · exact prod_nonneg (fun p hp=> mul_nonneg (by norm_num) (hf p ((mem_powerset.mp hS) hp)))
    _=∏p∈Q,(1+2*f p):=(prod_one_add Q).symm
    _≤∏p∈Q,Real.exp (2*f p):=by
      apply Finset.prod_le_prod
      · intro p hp
        have h:=hf p hp
        linarith
      · intro p hp
        simpa only [add_comm] using Real.add_one_le_exp (2*f p)
    _=Real.exp (2*∑p∈Q,f p):=by rw [←Real.exp_sum,←mul_sum]
theorem d15a (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p ∧ f p≤1):
    d159 Q f≤ Real.exp (-(∑p∈Q,f p)):=by
  calc
    d159 Q f≤∏p∈Q,Real.exp (-f p):=by
      apply Finset.prod_le_prod
      · intro p hp
        exact sub_nonneg.mpr (hf p hp).2
      · intro p hp
        simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-f p)
    _=Real.exp (-(∑p∈Q,f p)):=by rw [←Real.exp_sum,sum_neg_distrib]
theorem d4d (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p) (m:ℕ)
    (hbudget:3*(∑p∈Q,f p)≤(m:ℝ)*Real.log 2):
    coefficient Q f m≤ Real.exp (-(∑p∈Q,f p)):=by
  have hb:=d4e Q f hf m
  have hp:(2:ℝ)^m=Real.exp ((m:ℝ)*Real.log 2):=by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num:(0:ℝ)<2)]
  calc
    coefficient Q f m≤ Real.exp (2*∑p∈Q,f p)/(2:ℝ)^m:=
      (le_div_iff₀ (by positivity:(0:ℝ)<(2:ℝ)^m)).mpr (by simpa only [mul_comm] using hb)
    _=Real.exp (2*(∑p∈Q,f p)-(m:ℝ)*Real.log 2):=by rw [hp,←Real.exp_sub]
    _≤ Real.exp (-(∑p∈Q,f p)):=Real.exp_le_exp.mpr (by linarith)
theorem dcf (Q:Finset A) (f:A→ℝ)
    (hf:∀p∈Q,0≤ f p ∧ f p≤1) (s:ℕ)
    (hbudget:3*(∑p∈Q,f p)≤((2*s+2:ℕ):ℝ)*Real.log 2):
    d383 Q f (2*s+2)≤2*Real.exp (-(∑p∈Q,f p)):=by
  have h:=dce Q f hf s
  have h1:=d15a Q f hf
  have h2:=d4d Q f (fun p hp=>(hf p hp).1) (2*s+2) hbudget
  linarith
end N9

namespace N46
open Finset Nf4 N9
open Ndc Nd2 Ne5
def d307 (N:ℕ) (Q:Finset ℕ):Finset ℕ:=
  (Ioc 0 N).filter (fun n=>∀p∈Q,¬p∣n)
lemma d308 (N:ℕ) (Q:Finset ℕ):
    ((d307 N Q).card:ℝ)=
      ∑n∈Ioc 0 N,if (∀p∈Q,¬p∣n) then (1:ℝ) else 0:=by
  classical
  simp only [d307,card_eq_sum_ones,sum_filter,Nat.cast_sum,
    Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
theorem d123 (N:ℕ) (Q:Finset ℕ) (hQ:∀p∈Q,p.Prime) (s:ℕ):
    ((d307 N Q).card:ℝ)≤ d147 N Q (2*s+2):=by
  classical
  rw [d308,←d36c N Q hQ]
  apply sum_le_sum
  intro n hn
  have h:=dd0 Q (db5 n)
    (fun p hp=> db6 n p) (s+1)
  rw [d15d,show 2*(s+1)=2*s+2 by omega] at h
  exact h
theorem d120 (N:ℕ) (Q:Finset ℕ) (hQ:∀p∈Q,p.Prime) (s:ℕ)
    (hbudget:3*(∑p∈Q,1/(p:ℝ))≤((2*s+2:ℕ):ℝ)*Real.log 2):
    ((d307 N Q).card:ℝ)≤2*(N:ℝ)*Real.exp (-(∑p∈Q,1/(p:ℝ)))+
      ((d326 Q (2*s+2)).card:ℝ):=by
  have htheta:∀p∈Q,0≤1/(p:ℝ) ∧ 1/(p:ℝ)≤1:=by
    intro p hp
    have hp1:(1:ℝ)≤ p:=by exact_mod_cast (hQ p hp).one_le
    exact ⟨one_div_nonneg.mpr (Nat.cast_nonneg _),
      (one_div_le_one_div_of_le (by norm_num:(0:ℝ)<1) hp1).trans_eq (by norm_num)⟩
  have hT:=dcf Q (fun p=>1/(p:ℝ)) htheta s hbudget
  calc
    ((d307 N Q).card:ℝ)≤ d147 N Q (2*s+2):=
      d123 N Q hQ s
    _≤(N:ℝ)*d383 Q (fun p=>1/(p:ℝ)) (2*s+2)+
        ((d326 Q (2*s+2)).card:ℝ):=d14a N Q (2*s+2)
    _≤(N:ℝ)*(2*Real.exp (-(∑p∈Q,1/(p:ℝ))))+
        ((d326 Q (2*s+2)).card:ℝ):=
      add_le_add (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)) (le_refl _)
    _=2*(N:ℝ)*Real.exp (-(∑p∈Q,1/(p:ℝ)))+
        ((d326 Q (2*s+2)).card:ℝ):=by ring
end N46

namespace Nd8
open Finset N46 Nbd
open Ndc
def d349 (N:ℕ) (Q:Finset ℕ):Finset ℕ:=
  (Ioc 0 N).filter (fun n=>∃p∈Q,p*p∣n)
def d311 (N:ℕ) (Q:Finset ℕ):Finset ℕ:=
  (Ioc 0 N).filter (fun n=> d314 Q n=0)
theorem d317 (Q:Finset ℕ) (n:ℕ):
    0< d314 Q n ↔ ∃p∈Q,d318 p n:=by
  simp only [d314,card_pos,Finset.nonempty_def,mem_filter]
theorem d313 (N:ℕ) (Q:Finset ℕ):
    d311 N Q⊆d307 N Q∪d349 N Q:=by
  classical
  intro n hn
  obtain ⟨hnN,hn0⟩:=mem_filter.mp hn
  by_cases hall:∀p∈Q,¬p∣n
  · exact mem_union_left _ (mem_filter.mpr ⟨hnN,hall⟩)
  · push_neg at hall
    obtain ⟨p,hp,hd⟩:=hall
    have hsq:p*p∣n:=by
      by_contra hs
      have hpos:0< d314 Q n:=
        (d317 Q n).mpr ⟨p,hp,hd,hs⟩
      omega
    exact mem_union_right _ (mem_filter.mpr ⟨hnN,p,hp,hsq⟩)
theorem d34a (N:ℕ) (Q:Finset ℕ):
    ((d349 N Q).card:ℝ)≤(N:ℝ)*(∑p∈Q,1/(p:ℝ)^2):=by
  classical
  have he:d349 N Q=
      Q.biUnion (fun p=>(Ioc 0 N).filter (fun n=> p*p∣n)):=by
    ext n
    simp only [d349,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hn,p,hp,hd⟩
      exact ⟨p,hp,hn,hd⟩
    · rintro ⟨p,hp,hn,hd⟩
      exact ⟨hn,p,hp,hd⟩
  have hNat:(d349 N Q).card≤∑p∈Q,N/(p*p):=by
    rw [he]
    exact card_biUnion_le.trans (sum_le_sum (fun p hp=>
      (Nat.Ioc_filter_dvd_card_eq_div N (p*p)).le))
  have h88:((d349 N Q).card:ℝ)≤
      ∑p∈Q,((N/(p*p):ℕ):ℝ):=by exact_mod_cast hNat
  calc
    _≤∑p∈Q,((N/(p*p):ℕ):ℝ):=h88
    _≤∑p∈Q,(N:ℝ)/((p:ℝ)*(p:ℝ)):=by
      apply sum_le_sum
      intro p hp
      simpa only [Nat.cast_mul] using (Nat.cast_div_le (m:=N) (n:=p*p) (α:=ℝ))
    _=(N:ℝ)*(∑p∈Q,1/(p:ℝ)^2):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
theorem d2b4 (Q:Finset ℕ) (Y:ℝ) (hY:0< Y)
    (hQ:∀p∈Q,Y≤(p:ℝ)):
    (∑p∈Q,1/(p:ℝ)^2)≤(∑p∈Q,1/(p:ℝ))/Y:=by
  calc
    _≤∑p∈Q,(1/(p:ℝ))*(1/Y):=by
      apply sum_le_sum
      intro p hp
      have hp0:0<(p:ℝ):=hY.trans_le (hQ p hp)
      have hInv:1/(p:ℝ)≤1/Y:=one_div_le_one_div_of_le hY (hQ p hp)
      have h:=mul_le_mul_of_nonneg_left hInv (one_div_nonneg.mpr hp0.le)
      simpa only [one_div,mul_inv_rev,pow_two] using h
    _=(∑p∈Q,1/(p:ℝ))/Y:=by rw [←sum_mul];ring
theorem d312 (N:ℕ) (Q:Finset ℕ):
    ((d311 N Q).card:ℝ)≤((d307 N Q).card:ℝ)+
      (N:ℝ)*(∑p∈Q,1/(p:ℝ)^2):=by
  have hNat:(d311 N Q).card≤
      (d307 N Q).card+(d349 N Q).card:=
    (card_le_card (d313 N Q)).trans (card_union_le _ _)
  have h88:((d311 N Q).card:ℝ)≤
      ((d307 N Q).card:ℝ)+((d349 N Q).card:ℝ):=by
    exact_mod_cast hNat
  exact h88.trans (add_le_add (le_refl _) (d34a N Q))
theorem d124 (N:ℕ) (Q:Finset ℕ)
    (hQ:∀p∈Q,p.Prime) (s:ℕ)
    (hbudget:3*(∑p∈Q,1/(p:ℝ))≤((2*s+2:ℕ):ℝ)*Real.log 2)
    (Y:ℝ) (hY:0< Y) (hlower:∀p∈Q,Y≤(p:ℝ)):
    ((d311 N Q).card:ℝ)≤
      2*(N:ℝ)*Real.exp (-(∑p∈Q,1/(p:ℝ)))+
        ((d326 Q (2*s+2)).card:ℝ)+(N:ℝ)/Y*(∑p∈Q,1/(p:ℝ)):=by
  have hs:=d120 N Q hQ s hbudget
  have hsq:=mul_le_mul_of_nonneg_left (d2b4 Q Y hY hlower)
    (Nat.cast_nonneg N)
  have h:= (d312 N Q).trans (add_le_add hs hsq)
  calc
    _≤(2*(N:ℝ)*Real.exp (-(∑p∈Q,1/(p:ℝ)))+
        ((d326 Q (2*s+2)).card:ℝ))+(N:ℝ)*((∑p∈Q,1/(p:ℝ))/Y):=h
    _=2*(N:ℝ)*Real.exp (-(∑p∈Q,1/(p:ℝ)))+
        ((d326 Q (2*s+2)).card:ℝ)+(N:ℝ)/Y*(∑p∈Q,1/(p:ℝ)):=by ring
end Nd8

namespace Nd7
open Finset Nd8 Nbd N15
theorem d3ab (N:ℕ) (I J:Finset ℕ) (F:ℕ→ℂ)
    (hF:∀n∈Ioc 0 N,‖F n‖≤1):
    ‖∑n∈Ioc 0 N,F n‖≤
      ‖∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0‖+
        ((d311 N I).card:ℝ)+((d311 N J).card:ℝ):=by
  classical
  let B:=d311 N I∪d311 N J
  have hB:B⊆Ioc 0 N:=by
    intro n hn
    rcases mem_union.mp hn with hn|hn
    · exact (mem_filter.mp hn).1
    · exact (mem_filter.mp hn).1
  have he:(∑n∈Ioc 0 N,F n)-
      (∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0)=
        ∑n∈B,F n:=by
    rw [←sum_sub_distrib]
    calc
      _=∑n∈Ioc 0 N,if n∈B then F n else 0:=by
        apply sum_congr rfl
        intro n hn
        have hb:n∈B↔¬(0< d314 I n ∧ 0< d314 J n):=by
          simp only [B,d311,mem_union,mem_filter,hn,true_and]
          omega
        by_cases hg:0< d314 I n ∧ 0< d314 J n
        · simp [hg,not_congr hb]
        · simp [hg,hb.mpr hg]
      _=∑n∈B,F n:=by
        rw [←sum_filter]
        congr 1
        ext n
        exact ⟨fun h=>(mem_filter.mp h).2,fun h=> mem_filter.mpr ⟨hB h,h⟩⟩
  have herr:‖∑n∈B,F n‖≤((d311 N I).card:ℝ)+((d311 N J).card:ℝ):=by
    calc
      _≤∑n∈B,‖F n‖:=norm_sum_le _ _
      _≤∑n∈B,(1:ℝ):=sum_le_sum (fun n hn=> hF n (hB hn))
      _=(B.card:ℝ):=by simp
      _≤((d311 N I).card:ℝ)+((d311 N J).card:ℝ):=by
        exact_mod_cast card_union_le (d311 N I) (d311 N J)
  calc
    _=‖(∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0)+
        ((∑n∈Ioc 0 N,F n)-(∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0))‖:=by
      congr 1
      abel
    _≤‖∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0‖+
        ‖(∑n∈Ioc 0 N,F n)-(∑n∈Ioc 0 N,if 0< d314 I n ∧ 0< d314 J n then F n else 0)‖:=norm_add_le _ _
    _≤ _:=by rw [he];linarith
theorem d3aa (N:ℕ) (I J:Finset ℕ)
    (hI:∀p∈I,p.Prime) (hJ:∀q∈J,q.Prime) (hIJ:Disjoint I J)
    (F:ℕ→ℂ) (hF:∀n∈Ioc 0 N,‖F n‖≤1):
    ‖∑n∈Ioc 0 N,F n‖≤
      ‖∑m∈Ioc 0 N,(d50 I J m:ℂ)*(∑p∈I,∑q∈J,
        if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖+
          ((d311 N I).card:ℝ)+((d311 N J).card:ℝ):=by
  simpa only [d31a N I J hI hJ hIJ F] using
    d3ab N I J F hF
end Nd7

namespace Na7
open Finset Nab N17
  Nd7 Nbd N14
  Nd8
structure d1 (P U V:ℕ) (eta eps:ℝ) where
  k:ℕ
  l:ℕ
  k_pos:0< k
  l_pos:0< l
  a_first:(1/2+4*eta)*Real.log (P:ℝ)≤(k:ℝ)*Real.log (U:ℝ)
  a_previous:(1/2+4*eta)*Real.log (P:ℝ)≤
    Real.log (P:ℝ)-((k-1:ℕ):ℝ)*Real.log (U:ℝ)
  b_first:(1/2:ℝ)*Real.log (P:ℝ)≤(l:ℝ)*Real.log (V:ℝ)
  b_previous:(1/2:ℝ)*Real.log (P:ℝ)≤
    Real.log (P:ℝ)-((l-1:ℕ):ℝ)*Real.log (V:ℝ)
  k_budget:1000*(k:ℝ)^2≤ eta*Real.log (P:ℝ)
  l_budget:1000*(l:ℝ)^2≤ eta*Real.log (P:ℝ)
  saving:Real.exp (-eta*Real.log (P:ℝ)/((k:ℝ)*(l:ℝ)))≤ eps
theorem d11f (P N:ℕ) [Fact P.Prime]
    (hOdd:Odd P) (hN:N< P) (I J S T:Finset ℕ) (bi bj A B U V:ℕ→ℕ)
    (hI:∀p∈I,p.Prime ∧ p< P) (hJ:∀q∈J,q.Prime ∧ q< P)
    (hIJ:Disjoint I J) (hbi:∀p∈I,bi p∈S) (hbj:∀q∈J,bj q∈T)
    (h55:∀p∈I,A (bi p)≤ p ∧ p≤ U (bi p))
    (h5b:∀q∈J,B (bj q)≤ q ∧ q≤ V (bj q))
    (c eta eps:ℝ) (hc:0≤ c)
    (hS:∀i∈S,0< A i ∧ 0< U i ∧ (U i:ℝ)≤ c*(A i:ℝ))
    (hT:∀j∈T,0< B j ∧ 0< V j ∧ (V j:ℝ)≤ c*(B j:ℝ))
    (budget:(i:↥S)→(j:↥T)→d1 P (U i.val) (V j.val) eta eps)
    (ψ:AddChar (ZMod P) ℂ) (hψ:ψ≠1) (a:ZMod P) (ha:a≠0):
    ‖∑n∈Ioc 0 N,ψ (a*(n:ZMod P)⁻¹)‖≤
      (S.card:ℝ)*(T.card:ℝ)*((N:ℝ)*c^2*eps*(2+Real.log (P:ℝ)))+
        ((d311 N I).card:ℝ)+((d311 N J).card:ℝ):=by
  classical
  let w:ℕ→ℂ:=fun m=>(d50 I J m:ℂ)
  let F:ℕ→ℂ:=fun n=> ψ (a*(n:ZMod P)⁻¹)
  have hw:∀m∈Ioc 0 N,‖w m‖≤1:=fun m hm=> d52 I J m
  have hlog:0≤2+Real.log (P:ℝ):=by have:=Real.log_natCast_nonneg P;linarith
  have hrect:∀i∈S,∀j∈T,
      ‖∑m∈Ioc 0 N,w m*(∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),
        if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖≤
          (N:ℝ)*c^2*eps*(2+Real.log (P:ℝ)):=by
    intro i hi j hj
    let d:=budget ⟨i,hi⟩ ⟨j,hj⟩
    have hiS:=hS i hi
    have hjT:=hT j hj
    have hip:∀p∈I.filter (fun p=> bi p=i),p.Prime ∧ A i≤ p ∧ p≤ U i ∧ p< P:=by
      intro p hp
      obtain ⟨hpI,hpbin⟩:=mem_filter.mp hp
      exact ⟨(hI p hpI).1,by simpa only [hpbin] using (h55 p hpI).1,
        by simpa only [hpbin] using (h55 p hpI).2,(hI p hpI).2⟩
    have hjp:∀q∈J.filter (fun q=> bj q=j),q.Prime ∧ B j≤ q ∧ q≤ V j ∧ q< P:=by
      intro q hq
      obtain ⟨hqJ,hqbin⟩:=mem_filter.mp hq
      exact ⟨(hJ q hqJ).1,by simpa only [hqbin] using (h5b q hqJ).1,
        by simpa only [hqbin] using (h5b q hqJ).2,(hJ q hqJ).2⟩
    have h:=d278 P N (A i) (B j) (U i) (V j) d.k d.l
      hOdd hN hiS.1 hjT.1 hiS.2.1 hjT.2.1
      (I.filter (fun p=> bi p=i)) (J.filter (fun q=> bj q=j)) hip hjp w hw
      ψ hψ a ha d.k_pos d.l_pos eta d.a_first d.a_previous d.b_first d.b_previous
      d.k_budget d.l_budget
    have hAB:0<(A i:ℝ)*(B j:ℝ):=mul_pos (by exact_mod_cast hiS.1) (by exact_mod_cast hjT.1)
    have hcap:((U i:ℝ)*(V j:ℝ))/((A i:ℝ)*(B j:ℝ))≤ c^2:=by
      apply (div_le_iff₀ hAB).mpr
      calc
        _≤(c*(A i:ℝ))*(c*(B j:ℝ)):=
          mul_le_mul hiS.2.2 hjT.2.2 (Nat.cast_nonneg _) (mul_nonneg hc (Nat.cast_nonneg _))
        _=c^2*((A i:ℝ)*(B j:ℝ)):=by ring
    have heps:=mul_le_mul hcap d.saving (Real.exp_pos _).le (sq_nonneg c)
    have hcost:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left heps (Nat.cast_nonneg N)) hlog
    have h':‖∑m∈Ioc 0 N,w m*(∑p∈I.filter (fun p=> bi p=i),∑q∈J.filter (fun q=> bj q=j),
        if ¬p∣m ∧ ¬q∣m ∧ m*p*q≤ N then F (m*p*q) else 0)‖≤
          (N:ℝ)*c^2*eps*(2+Real.log (P:ℝ)):=by
      dsimp only [F]
      exact h.trans (by simpa only [mul_assoc] using hcost)
    exact h'
  have hg:=d57 N I J S T bi bj hbi hbj w F
    ((N:ℝ)*c^2*eps*(2+Real.log (P:ℝ))) hrect
  have hu:=d3aa N I J (fun p hp=>(hI p hp).1)
    (fun q hq=>(hJ q hq).1) hIJ F (fun n hn=>(AddChar.norm_apply ψ _).le)
  exact hu.trans (by dsimp only [w] at hg;linarith)
end Na7

namespace N8b
end N8b

namespace N54
theorem dfa (e:ℝ) (he:0< e):
    ∃k:ℕ,0< k ∧ (1/2:ℝ)<(k:ℝ)*e ∧ ((k-1:ℕ):ℝ)*e≤1/2 ∧
      (k:ℝ)*e≤1/2+e:=by
  let x:ℝ:=(1/2:ℝ)/e
  let m:ℕ:=⌊x⌋₊
  have hx:0≤ x:=by dsimp [x];positivity
  have hL:(m:ℝ)≤ x:=Nat.floor_le hx
  have hR:x<(m:ℝ)+1:=Nat.lt_floor_add_one x
  have hid:x*e=(1/2:ℝ):=by dsimp [x];field_simp [ne_of_gt he]
  have hlo:=mul_le_mul_of_nonneg_right hL he.le
  have hhi:=mul_lt_mul_of_pos_right hR he
  rw [hid] at hlo hhi
  refine ⟨m+1,by omega,?_,?_,?_⟩
  · push_cast
    nlinarith
  · simpa only [Nat.add_sub_cancel] using hlo
  · push_cast
    nlinarith
theorem dff (e eta:ℝ) (he:0< e) (heta:0< eta)
    (hetaU:eta<1/8)
    (hnr:∀j:ℕ,0< j→8*eta < |(2*(j:ℝ))*e-1|):
    ∃k:ℕ,0< k ∧ ((k-1:ℕ):ℝ)*e≤1/2 ∧
      1/2+4*eta< min ((k:ℝ)*e) (1-((k-1:ℕ):ℝ)*e):=by
  obtain ⟨k,hk,hlo,hprev,hup⟩:=dfa e he
  have hnrK:=hnr k hk
  have hpos:0<(2*(k:ℝ))*e-1:=by nlinarith
  rw [abs_of_pos hpos] at hnrK
  have hK:(1/2:ℝ)+4*eta<(k:ℝ)*e:=by nlinarith
  have h7e:(1/2:ℝ)+4*eta<1-((k-1:ℕ):ℝ)*e:=by
    by_cases h1:k=1
    · have hm:k-1=0:=by omega
      rw [hm]
      norm_num
      linarith
    · have hm:0< k-1:=by omega
      have hnrM:=hnr (k-1) hm
      have hnonpos:(2*((k-1:ℕ):ℝ))*e-1≤0:=by nlinarith
      rw [abs_of_nonpos hnonpos] at hnrM
      nlinarith
  exact ⟨k,hk,hprev,lt_min hK h7e⟩
end N54

namespace N45
open N54
theorem d88 (e emin:ℝ) (hemin:0< emin) (he:emin≤ e)
    (k:ℕ) (hk:0< k) (hprev:((k-1:ℕ):ℝ)*e≤1/2):
    (k:ℝ)≤1/(2*emin)+1:=by
  have hsub:((k-1:ℕ):ℝ)=(k:ℝ)-1:=by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hkR:1≤(k:ℝ):=by exact_mod_cast (show 1≤ k by omega)
  have hnonneg:0≤(k:ℝ)-1:=by linarith
  have hm:=mul_le_mul_of_nonneg_left he hnonneg
  rw [hsub] at hprev
  have hh:((k:ℝ)-1)*(2*emin)≤1:=by nlinarith
  have hd:(k:ℝ)-1≤1/(2*emin):=(le_div_iff₀ (by positivity)).mpr hh
  linarith
theorem df9 (e emin eta:ℝ) (K:ℕ)
    (hemin:0< emin) (he:emin≤ e) (heta:0< eta) (hetaU:eta<1/8)
    (hK:1≤(K:ℝ)*emin)
    (hnr:∀j:ℕ,0< j→j≤ K→8*eta < |2*(j:ℝ)*e-1|):
    ∃k:ℕ,0< k ∧ (k:ℝ)≤1/(2*emin)+1 ∧
      ((k-1:ℕ):ℝ)*e≤1/2 ∧
      1/2+4*eta< min ((k:ℝ)*e) (1-((k-1:ℕ):ℝ)*e):=by
  have he0:0< e:=hemin.trans_le he
  have hnrAll:∀j:ℕ,0< j→8*eta < |2*(j:ℝ)*e-1|:=by
    intro j hj
    by_cases hjK:j≤ K
    · exact hnr j hj hjK
    · have hKj:(K:ℝ)≤ j:=by exact_mod_cast (show K≤ j by omega)
      have hje:(K:ℝ)*emin≤(j:ℝ)*e:=
        mul_le_mul hKj he hemin.le (Nat.cast_nonneg j)
      have hpos:0≤2*(j:ℝ)*e-1:=by linarith
      rw [abs_of_nonneg hpos]
      linarith
  obtain ⟨k,hk,hprev,hmargin⟩:=dff e eta he0 heta hetaU hnrAll
  exact ⟨k,hk,d88 e emin hemin he k hk hprev,hprev,hmargin⟩
theorem df7 (e emin:ℝ) (hemin:0< emin) (he:emin≤ e):
    ∃k:ℕ,0< k ∧ (k:ℝ)≤1/(2*emin)+1 ∧
      1/2<(k:ℝ)*e ∧ ((k-1:ℕ):ℝ)*e≤1/2:=by
  obtain ⟨k,hk,hnext,hprev,hupper⟩:=dfa e (hemin.trans_le he)
  exact ⟨k,hk,d88 e emin hemin he k hk hprev,hnext,hprev⟩
end N45

namespace Nb5
open Na7 N45
theorem d102 (P U V K:ℕ) (L emin1 emin2 eta:ℝ)
    (hLog:Real.log (P:ℝ)=L) (hL:0< L)
    (hemin1:0< emin1) (hemin2:0< emin2)
    (he1:emin1≤ Real.log (U:ℝ)/L) (he2:emin2≤ Real.log (V:ℝ)/L)
    (heta:0< eta) (hetaU:eta<1/8) (hK:1≤(K:ℝ)*emin1)
    (hnr:∀j:ℕ,0< j→j≤ K→8*eta < |2*(j:ℝ)*(Real.log (U:ℝ)/L)-1|)
    (hbudget1:1000*(1/(2*emin1)+1)^2≤ eta*L)
    (hbudget2:1000*(1/(2*emin2)+1)^2≤ eta*L):
    ∃d:d1 P U V eta
      (Real.exp (-eta*L/((1/(2*emin1)+1)*(1/(2*emin2)+1)))),
      (d.k:ℝ)≤1/(2*emin1)+1 ∧ (d.l:ℝ)≤1/(2*emin2)+1:=by
  let e1:ℝ:=Real.log (U:ℝ)/L
  let e2:ℝ:=Real.log (V:ℝ)/L
  have hid1:e1*L=Real.log (U:ℝ):=by dsimp [e1];field_simp [ne_of_gt hL]
  have hid2:e2*L=Real.log (V:ℝ):=by dsimp [e2];field_simp [ne_of_gt hL]
  obtain ⟨k,hk,hkCap,hkPrev,hkMargin⟩:=
    df9 e1 emin1 eta K hemin1 he1 heta hetaU hK hnr
  obtain ⟨l,hl,hlCap,hlNext,hlPrev⟩:=df7 e2 emin2 hemin2 he2
  obtain ⟨hkNext,hkRemaining⟩:=lt_min_iff.mp hkMargin
  have hA1:(1/2+4*eta)*L≤(k:ℝ)*Real.log (U:ℝ):=by
    have h:=mul_le_mul_of_nonneg_right hkNext.le hL.le
    simpa only [mul_assoc,hid1] using h
  have hA2:(1/2+4*eta)*L≤ L-((k-1:ℕ):ℝ)*Real.log (U:ℝ):=by
    calc
      _≤(1-((k-1:ℕ):ℝ)*e1)*L:=mul_le_mul_of_nonneg_right hkRemaining.le hL.le
      _=L-((k-1:ℕ):ℝ)*Real.log (U:ℝ):=by rw [sub_mul,one_mul,mul_assoc,hid1]
  have hB1:(1/2:ℝ)*L≤(l:ℝ)*Real.log (V:ℝ):=by
    have h:=mul_le_mul_of_nonneg_right hlNext.le hL.le
    simpa only [mul_assoc,hid2] using h
  have hB2:(1/2:ℝ)*L≤ L-((l-1:ℕ):ℝ)*Real.log (V:ℝ):=by
    have h:=mul_le_mul_of_nonneg_right hlPrev hL.le
    rw [mul_assoc,hid2] at h
    linarith
  have h61:1000*(k:ℝ)^2≤ eta*L:=by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg k) hkCap 2)
      (by norm_num:(0:ℝ)≤1000)).trans hbudget1
  have h64:1000*(l:ℝ)^2≤ eta*L:=by
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg l) hlCap 2)
      (by norm_num:(0:ℝ)≤1000)).trans hbudget2
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hlR:0<(l:ℝ):=by exact_mod_cast hl
  have hden:(k:ℝ)*(l:ℝ)≤(1/(2*emin1)+1)*(1/(2*emin2)+1):=
    mul_le_mul hkCap hlCap hlR.le (by positivity)
  have hratio:eta*L/((1/(2*emin1)+1)*(1/(2*emin2)+1))≤ eta*L/((k:ℝ)*(l:ℝ)):=
    div_le_div_of_nonneg_left (by positivity) (mul_pos hkR hlR) hden
  have hsave:Real.exp (-eta*L/((k:ℝ)*(l:ℝ)))≤
      Real.exp (-eta*L/((1/(2*emin1)+1)*(1/(2*emin2)+1))):=by
    apply Real.exp_le_exp.mpr
    simpa only [neg_mul,neg_div] using neg_le_neg hratio
  let d:d1 P U V eta
      (Real.exp (-eta*L/((1/(2*emin1)+1)*(1/(2*emin2)+1)))):=
    {k:=k,l:=l,k_pos:=hk,l_pos:=hl,
     a_first:=by simpa only [hLog] using hA1,
     a_previous:=by simpa only [hLog] using hA2,
     b_first:=by simpa only [hLog] using hB1,
     b_previous:=by simpa only [hLog] using hB2,
     k_budget:=by simpa only [hLog] using h61,
     l_budget:=by simpa only [hLog] using h64,
     saving:=by simpa only [hLog] using hsave}
  exact ⟨d,hkCap,hlCap⟩
end Nb5

namespace N36
open Finset
theorem dc0 (t:ℕ) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ 2^t≤ q ∧ q≤2^(t+1)):
    t*Q.card≤4*2^t:=by
  have hsub:Q⊆Nat.primesLE (2^(t+1)):=by
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(hp q hq).2.2,(hp q hq).1⟩
  have hprod:∏q∈Q,q≤ primorial (2^(t+1)):=by
    rw [primorial_eq_prod_primesLE]
    exact prod_le_prod_of_subset_of_one_le' hsub (fun q hq hnot=>
      (Nat.prime_of_mem_primesLE hq).one_le)
  have hlo:(2^t)^Q.card≤∏q∈Q,q:=by
    calc
      (2^t)^Q.card=∏q∈Q,(2^t:ℕ):=by simp
      _≤∏q∈Q,q:=prod_le_prod' (fun q hq=>(hp q hq).2.1)
  have hpow:(2:ℕ)^(t*Q.card)≤2^(2*2^(t+1)):=by
    calc
      (2:ℕ)^(t*Q.card)=(2^t)^Q.card:=pow_mul _ _ _
      _≤ primorial (2^(t+1)):=hlo.trans hprod
      _≤4^(2^(t+1)):=primorial_le_four_pow _
      _=2^(2*2^(t+1)):=by rw [show (4:ℕ)=2^2 by decide,←pow_mul]
  have h:t*Q.card≤2*2^(t+1):=(Nat.pow_le_pow_iff_right (by decide:1<(2:ℕ))).mp hpow
  calc
    t*Q.card≤2*2^(t+1):=h
    _=4*2^t:=by rw [pow_succ];ring
theorem dc1 (t:ℕ) (ht:0< t) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ 2^t≤ q ∧ q≤2^(t+1)):
    (∑q∈Q,1/(q:ℝ))≤4/(t:ℝ):=by
  have htR:0<(t:ℝ):=by exact_mod_cast ht
  have hx:0<(2:ℝ)^t:=by positivity
  have hc:(t:ℝ)*(Q.card:ℝ)≤4*(2:ℝ)^t:=by
    exact_mod_cast dc0 t Q hp
  have hsum:(∑q∈Q,1/(q:ℝ))≤(Q.card:ℝ)/(2:ℝ)^t:=by
    calc
      (∑q∈Q,1/(q:ℝ))≤∑q∈Q,1/(2:ℝ)^t:=by
        apply sum_le_sum
        intro q hq
        apply one_div_le_one_div_of_le hx
        exact_mod_cast (hp q hq).2.1
      _=(Q.card:ℝ)/(2:ℝ)^t:=by simp [div_eq_mul_inv]
  refine hsum.trans ?_
  apply (div_le_div_iff₀ hx htR).mpr
  nlinarith [hc]
end N36

namespace N34
open Finset N36
theorem d270 (a b:ℕ) (ha:0< a) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ 2^a≤ q ∧ q≤2^b):
    (∑q∈Q,1/(q:ℝ))≤((Icc a b).card:ℝ)*(4/(a:ℝ)):=by
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hm:∀q∈Q,q.log2∈Icc a b:=by
    intro q hq
    have hq0:q≠0:=(hp q hq).1.ne_zero
    refine mem_Icc.mpr ⟨(Nat.le_log2 hq0).mpr (hp q hq).2.1,?_⟩
    rw [Nat.log2_eq_log_two]
    have h:=Nat.log_mono_right (b:=2) (hp q hq).2.2
    simpa only [Nat.log_pow (by decide:1<(2:ℕ))] using h
  have hs:∀t∈Icc a b,(∑q∈Q.filter (fun q=> q.log2=t),1/(q:ℝ))≤4/(a:ℝ):=by
    intro t ht
    have hta:a≤ t:=(mem_Icc.mp ht).1
    have ht0:0< t:=ha.trans_le hta
    have htR:(a:ℝ)≤ t:=by exact_mod_cast hta
    have hbnd:=dc1 t ht0 (Q.filter (fun q=> q.log2=t)) (by
      intro q hq
      rcases mem_filter.mp hq with ⟨hqQ,hl⟩
      have hlo:=Nat.log2_self_le (hp q hqQ).1.ne_zero
      have hhi:q<2^(q.log2+1):=Nat.lt_log2_self
      rw [hl] at hlo hhi
      exact ⟨(hp q hqQ).1,hlo,hhi.le⟩)
    exact hbnd.trans (by
      have h:=one_div_le_one_div_of_le haR htR
      simpa only [mul_one_div] using
        mul_le_mul_of_nonneg_left h (by norm_num:(0:ℝ)≤4))
  have he:=sum_fiberwise_of_maps_to hm (fun q=>1/(q:ℝ))
  rw [←he]
  calc
    _≤∑t∈Icc a b,4/(a:ℝ):=sum_le_sum hs
    _=((Icc a b).card:ℝ)*(4/(a:ℝ)):=by simp
theorem d273 (a b:ℕ) (ha:0< a) (hab:a≤ b) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ 2^a≤ q ∧ q≤2^b):
    (∑q∈Q,1/(q:ℝ))≤4*((b-a+1:ℕ):ℝ)/(a:ℝ):=by
  have h:=d270 a b ha Q hp
  have hc:(Icc a b).card=b-a+1:=by rw [Nat.card_Icc];omega
  rw [hc] at h
  convert h using 1 <;> ring
end N34

namespace N5
open Finset N34
lemma d25 (t:ℕ):(16:ℕ)^t=2^(4*t):=by
  rw [show (16:ℕ)=2^4 by decide,←pow_mul]
theorem d21 (p:ℕ) (hp:0< p):
    16^(Nat.log 16 p)≤ p ∧ p<16^(Nat.log 16 p+1):=by
  exact ⟨Nat.pow_log_le_self 16 hp.ne',Nat.lt_pow_succ_log_self (by decide) p⟩
theorem d26 (t:ℕ) (ht:0< t) (Q:Finset ℕ)
    (hQ:∀p∈Q,p.Prime ∧ 16^t≤ p ∧ p≤16^(t+1)):
    (∑p∈Q,1/(p:ℝ))≤5/(t:ℝ):=by
  have h:=d273 (4*t) (4*(t+1)) (by omega) (by omega) Q (by
    intro p hp
    obtain ⟨hprime,hlo,hhi⟩:=hQ p hp
    rw [d25] at hlo hhi
    exact ⟨hprime,hlo,hhi⟩)
  have hd:4*(t+1)-4*t+1=5:=by omega
  rw [hd] at h
  have htR:(t:ℝ)≠0:=by exact_mod_cast ne_of_gt ht
  have he:4*((5:ℕ):ℝ)/((4*t:ℕ):ℝ)=5/(t:ℝ):=by
    push_cast
    field_simp [htR]
    <;> ring
  rwa [he] at h
end N5

namespace Nc7
open Finset
theorem d205 (S:Finset ℕ) (lo hi:ℝ)
    (hlohi:lo≤ hi) (hb:∀i∈S,lo≤(i:ℝ) ∧ (i:ℝ)≤ hi):
    (S.card:ℝ)≤ hi-lo+1:=by
  classical
  by_cases hs:S.Nonempty
  · let a:=S.min' hs
    let b:=S.max' hs
    have ha:a∈S:=min'_mem S hs
    have hb':b∈S:=max'_mem S hs
    have hab:a≤ b:=le_max' S a ha
    have hsub:S⊆Icc a b:=fun i hi=> mem_Icc.mpr
      ⟨min'_le S i hi,le_max' S i hi⟩
    have hc:S.card≤ b+1-a:=by simpa only [Nat.card_Icc] using card_le_card hsub
    have hcR:(S.card:ℝ)≤((b+1-a:ℕ):ℝ):=by exact_mod_cast hc
    have hcast:((b+1-a:ℕ):ℝ)=(b:ℝ)+1-(a:ℝ):=by
      rw [Nat.cast_sub (by omega)]
      push_cast
      rfl
    rw [hcast] at hcR
    linarith [(hb a ha).1,(hb b hb').2]
  · have he:S=∅:=not_nonempty_iff_eq_empty.mp hs
    rw [he]
    simp only [card_empty,Nat.cast_zero]
    linarith
theorem d232 (S:Finset ℕ) (L c eta:ℝ)
    (hL:0< L) (hc:0< c) (heta:0≤ eta) (j:ℕ) (hj:0< j):
    ((S.filter (fun i:ℕ=>|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta)).card:ℝ)≤
      8*eta*L/((j:ℝ)*c)+1:=by
  classical
  let d:ℝ:=2*(j:ℝ)*c
  have hjR:0<(j:ℝ):=by exact_mod_cast hj
  have hd:0< d:=by dsimp [d];positivity
  let lo:ℝ:=(1-8*eta)*L/d-1
  let hi:ℝ:=(1+8*eta)*L/d-1
  have hlohi:lo≤ hi:=by
    dsimp [lo,hi]
    exact sub_le_sub_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith:1-8*eta≤1+8*eta) hL.le) hd.le) 1
  have hbound:∀i∈S.filter (fun i:ℕ=>|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta),
      lo≤(i:ℝ) ∧ (i:ℝ)≤ hi:=by
    intro i hiS
    have hx:=abs_le.mp (mem_filter.mp hiS).2
    have hlo:(1-8*eta)*L≤ d*((i:ℝ)+1):=by
      apply (le_div_iff₀ hL).mp
      dsimp [d]
      linarith
    have hhi:d*((i:ℝ)+1)≤(1+8*eta)*L:=by
      apply (div_le_iff₀ hL).mp
      dsimp [d]
      linarith
    constructor
    · have h:(1-8*eta)*L/d≤(i:ℝ)+1:=
        (div_le_iff₀ hd).mpr (by simpa only [mul_comm d] using hlo)
      dsimp [lo]
      linarith
    · have h:(i:ℝ)+1≤(1+8*eta)*L/d:=
        (le_div_iff₀ hd).mpr (by simpa only [mul_comm d] using hhi)
      dsimp [hi]
      linarith
  have h:=d205 _ lo hi hlohi hbound
  have he:hi-lo+1=8*eta*L/((j:ℝ)*c)+1:=by
    dsimp [lo,hi,d]
    field_simp [ne_of_gt hjR,ne_of_gt hc]
    <;> ring
  rwa [he] at h
end Nc7

namespace Nc8
open Finset Nc7
noncomputable def d2c6 (S:Finset ℕ) (K:ℕ) (L c eta:ℝ):Finset ℕ:=by
  classical
  exact S.filter (fun i:ℕ=>∃j∈Icc 1 K,|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta)
theorem d2c7 (S:Finset ℕ) (K:ℕ) (L c eta:ℝ)
    (hL:0< L) (hc:0< c) (heta:0≤ eta):
    ((d2c6 S K L c eta).card:ℝ)≤
      (8*eta*L/c)*(∑j∈Icc 1 K,1/(j:ℝ))+(K:ℝ):=by
  classical
  have he:d2c6 S K L c eta=
      (Icc 1 K).biUnion (fun j=> S.filter (fun i:ℕ=>|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta)):=by
    ext i
    simp only [d2c6,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨hi,j,hj,hr⟩
      exact ⟨j,hj,hi,hr⟩
    · rintro ⟨j,hj,hi,hr⟩
      exact ⟨hi,j,hj,hr⟩
  have hcount:((d2c6 S K L c eta).card:ℝ)≤
      ∑j∈Icc 1 K,((S.filter (fun i:ℕ=>|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta)).card:ℝ):=by
    rw [he]
    have hn:=card_biUnion_le (s:=Icc 1 K)
      (t:=fun j=> S.filter (fun i:ℕ=>|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta))
    have hr:(((Icc 1 K).biUnion (fun j=> S.filter (fun i:ℕ=>
        |2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta))).card:ℝ)≤
        ((∑j∈Icc 1 K,(S.filter (fun i:ℕ=>|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta)).card:ℕ):ℝ):=
      Nat.cast_le.mpr hn
    simpa only [Nat.cast_sum] using hr
  calc
    _≤∑j∈Icc 1 K,((S.filter (fun i:ℕ=>|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta)).card:ℝ):=hcount
    _≤∑j∈Icc 1 K,(8*eta*L/((j:ℝ)*c)+1):=by
      apply sum_le_sum
      intro j hj
      exact d232 S L c eta hL hc heta j (mem_Icc.mp hj).1
    _=(8*eta*L/c)*(∑j∈Icc 1 K,1/(j:ℝ))+(K:ℝ):=by
      rw [sum_add_distrib,mul_sum]
      congr 1
      · apply sum_congr rfl
        intro j hj
        ring
      · simp [Nat.card_Icc]
end Nc8

namespace N12
open Filter Real
theorem df8:
    ∃T:ℕ,∀n:ℕ,T≤ n→(Real.log 2/2)*(n:ℝ)≤ Chebyshev.theta (n:ℝ):=by
  have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
  have heps:0< Real.log 2/8:=by positivity
  obtain ⟨X,hX⟩:=Filter.eventually_atTop.mp (Real.isLittleO_log_id_atTop.bound heps)
  obtain ⟨C,hC⟩:=Chebyshev.psi_sub_theta_le_mul_sqrt
  obtain ⟨T,hT⟩:=exists_nat_ge (max (1:ℝ) (max X ((4*|C|/Real.log 2)^2)))
  refine ⟨T,?_⟩
  intro n hn
  have hTn:(T:ℝ)≤ n:=by exact_mod_cast hn
  have hbig:max (1:ℝ) (max X ((4*|C|/Real.log 2)^2))≤ n:=hT.trans hTn
  have hn1:(1:ℝ)≤ n:=(le_max_left _ _).trans hbig
  have hXn:X≤ n:=(le_max_left _ _).trans ((le_max_right _ _).trans hbig)
  have hsq:(4*|C|/Real.log 2)^2≤ n:=(le_max_right _ _).trans ((le_max_right _ _).trans hbig)
  have hn0:0≤(n:ℝ):=Nat.cast_nonneg _
  have hlogAbs:|Real.log ((n:ℝ)+1)|≤(Real.log 2/8)*((n:ℝ)+1):=by
    have h:=hX ((n:ℝ)+1) (by linarith)
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (show 0≤(n:ℝ)+1 by positivity)] using h
  have hlog:Real.log ((n:ℝ)+1)≤(Real.log 2/4)*(n:ℝ):=by
    have hp:0≤ Real.log 2*((n:ℝ)-1):=mul_nonneg hlog2.le (sub_nonneg.mpr hn1)
    nlinarith [le_abs_self (Real.log ((n:ℝ)+1)),hp]
  have hsqrt:4*|C|/Real.log 2≤ Real.sqrt (n:ℝ):=
    (Real.le_sqrt (by positivity) hn0).mpr hsq
  have hm:=mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg (n:ℝ))
  rw [Real.mul_self_sqrt hn0] at hm
  have hm':4*|C| *Real.sqrt (n:ℝ)≤(n:ℝ)*Real.log 2:=by
    apply (div_le_iff₀ hlog2).mp
    simpa only [div_mul_eq_mul_div] using hm
  have hroot:|C| *Real.sqrt (n:ℝ)≤(Real.log 2/4)*(n:ℝ):=by nlinarith
  have hdiff:Chebyshev.psi (n:ℝ)-Chebyshev.theta (n:ℝ)≤|C| *Real.sqrt (n:ℝ):=
    (hC (n:ℝ)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _))
  have hpsi:=Chebyshev.psi_ge n
  nlinarith
end N12

namespace N13
open Finset Real N12
noncomputable def d26b (x y:ℕ):ℝ:=
  ∑p∈Nat.primesLE y\Nat.primesLE x,1/(p:ℝ)
theorem d1b3 (x y:ℕ) (hxy:x≤ y) (hy:2≤ y) (c:ℝ)
    (h6c:c*(y:ℝ)≤ Chebyshev.theta (y:ℝ))
    (ha4:Chebyshev.theta (x:ℝ)≤ c*(y:ℝ)/2):
    c/(2*Real.log (y:ℝ))≤ d26b x y:=by
  have hy0:0<(y:ℝ):=by exact_mod_cast (show 0< y by omega)
  have hy1:1<(y:ℝ):=by exact_mod_cast (show 1< y by omega)
  have hlog:0< Real.log (y:ℝ):=Real.log_pos hy1
  have hsum:(∑p∈Nat.primesLE y\Nat.primesLE x,Real.log (p:ℝ))=
      Chebyshev.theta (y:ℝ)-Chebyshev.theta (x:ℝ):=by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
    exact sum_sdiff_eq_sub (Nat.primesLE_mono hxy)
  have hterm:∀p∈Nat.primesLE y\Nat.primesLE x,
      Real.log (p:ℝ)≤(y:ℝ)*Real.log (y:ℝ)*(1/(p:ℝ)):=by
    intro p hp
    have hpLE:p∈Nat.primesLE y:=(mem_sdiff.mp hp).1
    have hpPrime:p.Prime:=Nat.prime_of_mem_primesLE hpLE
    have hp0:0<(p:ℝ):=by exact_mod_cast hpPrime.pos
    have hpy:(p:ℝ)≤ y:=by exact_mod_cast Nat.le_of_mem_primesLE hpLE
    have hlogp:Real.log (p:ℝ)≤ Real.log (y:ℝ):=Real.log_le_log hp0 hpy
    have hratio:1≤(y:ℝ)/(p:ℝ):=(one_le_div hp0).mpr hpy
    calc
      Real.log (p:ℝ)≤ Real.log (y:ℝ):=hlogp
      _=1*Real.log (y:ℝ):=by ring
      _≤((y:ℝ)/(p:ℝ))*Real.log (y:ℝ):=mul_le_mul_of_nonneg_right hratio hlog.le
      _=(y:ℝ)*Real.log (y:ℝ)*(1/(p:ℝ)):=by ring
  have hcompare:(∑p∈Nat.primesLE y\Nat.primesLE x,Real.log (p:ℝ))≤
      (y:ℝ)*Real.log (y:ℝ)*d26b x y:=by
    calc
      _≤∑p∈Nat.primesLE y\Nat.primesLE x,(y:ℝ)*Real.log (y:ℝ)*(1/(p:ℝ)):=sum_le_sum hterm
      _=(y:ℝ)*Real.log (y:ℝ)*d26b x y:=by rw [d26b,mul_sum]
  have hl:c*(y:ℝ)/2≤∑p∈Nat.primesLE y\Nat.primesLE x,Real.log (p:ℝ):=by
    rw [hsum]
    linarith
  apply (div_le_iff₀ (show 0<2*Real.log (y:ℝ) by positivity)).mpr
  apply (mul_le_mul_iff_of_pos_left hy0).mp
  nlinarith
theorem dfc:
    ∃Y:ℕ,∀t:ℕ,Y≤16^(t+1)→
      1/(16*((t:ℝ)+1))≤ d26b (16^t) (16^(t+1)):=by
  obtain ⟨Y,hY⟩:=df8
  refine ⟨Y,?_⟩
  intro t ht
  have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
  have hlog4:Real.log 4=2*Real.log 2:=by
    have h:=Real.log_pow (2:ℝ) 2
    norm_num at h
    exact h
  have hlog16:Real.log 16=4*Real.log 2:=by
    have h:=Real.log_pow (2:ℝ) 4
    norm_num at h
    exact h
  have hxy:16^t≤16^(t+1):=Nat.pow_le_pow_right (by decide) (by omega)
  have hy:2≤16^(t+1):=by
    have hp:0<(16:ℕ)^t:=by positivity
    rw [pow_succ]
    omega
  have hcast:((16^(t+1):ℕ):ℝ)=16*((16^t:ℕ):ℝ):=by push_cast;rw [pow_succ];ring
  have ha4:Chebyshev.theta (((16^t:ℕ):ℝ))≤(Real.log 2/2)*((16^(t+1):ℕ):ℝ)/2:=by
    have h:=Chebyshev.theta_le_log4_mul_x (x:=((16^t:ℕ):ℝ)) (Nat.cast_nonneg _)
    rw [hlog4] at h
    rw [hcast]
    nlinarith [mul_nonneg hlog2.le (Nat.cast_nonneg (16^t))]
  have h:=d1b3 (16^t) (16^(t+1)) hxy hy (Real.log 2/2)
    (hY _ ht) ha4
  have hid:(Real.log 2/2)/(2*Real.log ((16^(t+1):ℕ):ℝ))=
      1/(16*((t:ℝ)+1)):=by
    rw [Nat.cast_pow,Real.log_pow]
    push_cast
    rw [hlog16]
    have htnz:(t:ℝ)+1≠0:=by positivity
    field_simp [ne_of_gt hlog2,htnz]
    <;> ring
  rwa [hid] at h
end N13

namespace N85
open Finset N5 Nc8 N13
def d2a5 (a b:ℕ):Finset ℕ:=Nat.primesLE (16^b)\Nat.primesLE (16^a)
theorem d1e4 (a b p:ℕ):
    p∈d2a5 a b ↔ p.Prime ∧ 16^a< p ∧ p≤16^b:=by
  constructor
  · intro hp
    obtain ⟨ha4,h75⟩:=mem_sdiff.mp hp
    have h7f:=Nat.prime_of_mem_primesLE ha4
    have h6c:16^a< p:=by
      by_contra h
      exact h75 (Nat.mem_primesLE.mpr ⟨by omega,h7f⟩)
    exact ⟨h7f,h6c,Nat.le_of_mem_primesLE ha4⟩
  · rintro ⟨h7f,h6c,ha4⟩
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨ha4,h7f⟩,
      fun h=>(not_le_of_gt h6c) (Nat.le_of_mem_primesLE h)⟩
theorem d2a6 (a b p:ℕ) (hp:p∈d2a5 a b):
    Nat.log 16 p∈Icc a b:=by
  obtain ⟨h7f,h6c,ha4⟩:= (d1e4 a b p).mp hp
  have hlo:a≤ Nat.log 16 p:=Nat.le_log_of_pow_le (by decide) h6c.le
  have hhi:Nat.log 16 p≤ b:=by
    have h:=Nat.log_mono_right (b:=16) ha4
    simpa only [Nat.log_pow (by decide:1<(16:ℕ))] using h
  exact mem_Icc.mpr ⟨hlo,hhi⟩
noncomputable def d2c9 (a b K:ℕ) (L eta:ℝ):Finset ℕ:=by
  classical
  exact (Icc a b).filter (fun i=> i∉d2c6 (Icc a b) K L (Real.log 16) eta)
noncomputable def d2ca (a b K:ℕ) (L eta:ℝ):Finset ℕ:=by
  classical
  exact (d2a5 a b).filter (fun p=> Nat.log 16 p∈d2c9 a b K L eta)
theorem d1e5 (a b K p:ℕ) (L eta:ℝ):
    p∈d2ca a b K L eta ↔
      p∈d2a5 a b ∧ Nat.log 16 p∉d2c6 (Icc a b) K L (Real.log 16) eta:=by
  classical
  simp only [d2ca,d2c9,mem_filter]
  constructor
  · rintro ⟨hp,hbin,hnr⟩
    exact ⟨hp,hnr⟩
  · rintro ⟨hp,hnr⟩
    exact ⟨hp,d2a6 a b p hp,hnr⟩
theorem d2cc (a b K i:ℕ) (L eta:ℝ)
    (hi:i∈d2c9 a b K L eta):
    ∀j:ℕ,0< j→j≤ K→8*eta < |2*(j:ℝ)*Real.log 16*((i:ℝ)+1)/L-1|:=by
  classical
  intro j hj hjK
  have hbin:=mem_filter.mp hi
  apply lt_of_not_ge
  intro hbad
  apply hbin.2
  simp only [d2c6,mem_filter]
  exact ⟨hbin.1,j,mem_Icc.mpr ⟨hj,hjK⟩,hbad⟩
theorem d2a7 (a b K:ℕ) (L eta:ℝ):
    d26b (16^a) (16^b)=
      (∑p∈d2ca a b K L eta,1/(p:ℝ))+
      ∑p∈(d2a5 a b).filter
        (fun p=> Nat.log 16 p∈d2c6 (Icc a b) K L (Real.log 16) eta),1/(p:ℝ):=by
  classical
  have he:d2ca a b K L eta=(d2a5 a b).filter
      (fun p=> Nat.log 16 p∉d2c6 (Icc a b) K L (Real.log 16) eta):=by
    ext p
    simp only [d1e5,mem_filter]
  rw [he]
  exact (sum_filter_not_add_sum_filter (d2a5 a b)
    (fun p=> Nat.log 16 p∈d2c6 (Icc a b) K L (Real.log 16) eta) (fun p=>1/(p:ℝ))).symm
end N85

namespace N87
open Finset N85
noncomputable def d12f (L:ℝ):ℕ:=⌈L^(7/8:ℝ)/Real.log 16⌉₊
noncomputable def d133 (L:ℝ):ℕ:=⌊L^(29/32:ℝ)/Real.log 16⌋₊
noncomputable def d2f2 (L:ℝ):ℕ:=⌈L^(27/32:ℝ)/Real.log 16⌉₊
noncomputable def d2f4 (L:ℝ):ℕ:=⌊L^(7/8:ℝ)/Real.log 16⌋₊
noncomputable def d2c5 (L:ℝ):ℕ:=⌈L^(1/8:ℝ)⌉₊
noncomputable def eta (L:ℝ):ℝ:=L^(-(1/4:ℝ))
noncomputable def d12b (L:ℝ):Finset ℕ:=
  d2c9 (d12f L) (d133 L) (d2c5 L) L (eta L)
noncomputable def d2ee (L:ℝ):Finset ℕ:=Icc (d2f2 L) (d2f4 L)
noncomputable def d132 (L:ℝ):Finset ℕ:=
  d2ca (d12f L) (d133 L) (d2c5 L) L (eta L)
noncomputable def d2f3 (L:ℝ):Finset ℕ:=d2a5 (d2f2 L) (d2f4 L)
theorem d140 (L:ℝ) (p:ℕ) (hp:p∈d132 L):
    p.Prime ∧ 16^(d12f L)< p ∧ p≤16^(d133 L) ∧ Nat.log 16 p∈d12b L:=by
  classical
  have hmem:p∈d2a5 (d12f L) (d133 L) ∧ Nat.log 16 p∈d12b L:=by
    simpa only [d132,d2ca,d12b,mem_filter] using hp
  have hd:=(d1e4 _ _ _).mp hmem.1
  exact ⟨hd.1,hd.2.1,hd.2.2,hmem.2⟩
theorem d2f8 (L:ℝ) (p:ℕ) (hp:p∈d2f3 L):
    p.Prime ∧ 16^(d2f2 L)< p ∧ p≤16^(d2f4 L) ∧ Nat.log 16 p∈d2ee L:=by
  have hd:=(d1e4 _ _ _).mp hp
  exact ⟨hd.1,hd.2.1,hd.2.2,d2a6 _ _ _ hp⟩
theorem d1ff (L:ℝ):Disjoint (d132 L) (d2f3 L):=by
  apply disjoint_left.mpr
  intro p hp hq
  have hlo:16^(d12f L)< p:=(d140 L p hp).2.1
  have hhi:p≤16^(d2f4 L):=(d2f8 L p hq).2.2.1
  have hindices:d2f4 L≤ d12f L:=Nat.floor_le_ceil _
  have hpow:16^(d2f4 L)≤16^(d12f L):=Nat.pow_le_pow_right (by decide) hindices
  omega
theorem d134 (L:ℝ) (i:ℕ) (hi:i∈d12b L):
    d12f L ≤ i ∧ i≤ d133 L:=by
  classical
  have hmem:i∈Icc (d12f L) (d133 L) ∧
      i∉Nc8.d2c6 (Icc (d12f L) (d133 L))
        (d2c5 L) L (Real.log 16) (eta L):=by
    simpa only [d12b,d2c9,mem_filter] using hi
  exact mem_Icc.mp hmem.1
theorem d2f5 (L:ℝ) (i:ℕ) (hi:i∈d2ee L):
    d2f2 L ≤ i ∧ i≤ d2f4 L:=mem_Icc.mp hi
theorem d135 (L:ℝ) (i:ℕ) (hi:i∈d12b L):
    ∀j:ℕ,0< j→j≤ d2c5 L→
      8*eta L < |2*(j:ℝ)*Real.log 16*((i:ℝ)+1)/L-1|:=by
  exact d2cc _ _ _ _ _ _ hi
end N87

namespace N0
open Filter
open scoped Topology
theorem de3 (c a epsilon:ℝ) (ha:0< a) (he:0< epsilon):
    ∀ᶠL:ℝ in atTop,c+Real.log L≤ epsilon*L^a:=by
  have hlog:Tendsto (fun L:ℝ=> Real.log L/L^a) atTop (𝓝 0):=
    (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero
  have hconst:Tendsto (fun L:ℝ=> c/L^a) atTop (𝓝 0):=
    (tendsto_rpow_atTop ha).const_div_atTop c
  have ht:Tendsto (fun L:ℝ=>(c+Real.log L)/L^a) atTop (𝓝 0):=by
    simpa only [add_div,zero_add] using hconst.add hlog
  filter_upwards [ht.eventually (gt_mem_nhds he),eventually_gt_atTop (0:ℝ)] with L hsmall hL
  exact ((div_lt_iff₀ (Real.rpow_pos_of_pos hL a)).mp hsmall).le
theorem dd3 (gamma epsilon:ℝ) (hg:0< gamma) (he:0< epsilon):
    ∀ᶠL:ℝ in atTop,L^(gamma/2)*Real.log (2*(⌈4*L⌉₊:ℝ))≤ epsilon*L^gamma:=by
  have ha:0< gamma/2:=by linarith
  filter_upwards [de3 (Real.log 10) (gamma/2) epsilon ha he,
    eventually_ge_atTop (1:ℝ)] with L hbudget hL
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hNlo:4*L≤(⌈4*L⌉₊:ℝ):=Nat.le_ceil _
  have hNhi:(⌈4*L⌉₊:ℝ)<4*L+1:=Nat.ceil_lt_add_one (by positivity)
  have h76:0<(⌈4*L⌉₊:ℝ):=by linarith
  have hlog:Real.log (2*(⌈4*L⌉₊:ℝ))≤ Real.log 10+Real.log L:=by
    have h:=Real.log_le_log (by positivity:0<2*(⌈4*L⌉₊:ℝ)) (by linarith:2*(⌈4*L⌉₊:ℝ)≤10*L)
    rwa [Real.log_mul (by norm_num:(10:ℝ)≠0) (ne_of_gt hL0)] at h
  calc
    _≤ L^(gamma/2)*(epsilon*L^(gamma/2)):=
      mul_le_mul_of_nonneg_left (hlog.trans hbudget) (Real.rpow_nonneg hL0.le _)
    _=epsilon*(L^(gamma/2)*L^(gamma/2)):=by ring
    _=epsilon*L^(gamma/2+gamma/2):=by rw [Real.rpow_add hL0]
    _=epsilon*L^gamma:=by congr 2;ring
end N0

namespace Na6
open Filter
open scoped Topology
theorem de9 (a b C epsilon:ℝ) (hab:a< b)
    (hC:0< C) (heps:0< epsilon):
    ∀ᶠL:ℝ in atTop,C*L^a≤ epsilon*L^b:=by
  have ht:=tendsto_rpow_neg_atTop (sub_pos.mpr hab)
  have he:-(b-a)=a-b:=by ring
  rw [he] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (div_pos heps hC)),
    eventually_gt_atTop (0:ℝ)] with L hsmall hL
  have hcoef:C*L^(a-b)≤ epsilon:=by
    have h:L^(a-b)*C< epsilon:=(lt_div_iff₀ hC).mp hsmall
    nlinarith
  calc
    _=(C*L^(a-b))*L^b:=by
      rw [mul_assoc,←Real.rpow_add hL]
      congr 2
      ring
    _≤ epsilon*L^b:=mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hL.le b)
end Na6

namespace N83
open Filter Na6
open scoped Topology
noncomputable def d86 (L r:ℝ):ℝ:=1/(2*L^(-r))+1
theorem d87 (L r:ℝ) (hL:1≤ L) (hr:0≤ r):
    0< d86 L r ∧ d86 L r≤2*L^r:=by
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hp:0< L^r:=Real.rpow_pos_of_pos hL0 r
  have hone:1≤ L^r:=Real.one_le_rpow hL hr
  have he:1/(2*L^(-r))=L^r/2:=by
    rw [Real.rpow_neg hL0.le]
    field_simp [ne_of_gt hp]
  dsimp only [d86]
  rw [he]
  constructor <;> linarith
theorem dd7 (r:ℝ) (hr:0≤ r) (hrU:2*r<3/4):
    ∀ᶠL:ℝ in atTop,1000*(d86 L r)^2≤ L^(-(1/4:ℝ))*L:=by
  filter_upwards [de9 (2*r) (3/4) 4000 1 hrU (by norm_num) (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L hbudget hL
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  obtain ⟨hcap0,hcap⟩:=d87 L r hL hr
  have he:(L^r)^2=L^(2*r):=by
    rw [←Real.rpow_mul_natCast hL0.le r 2]
    congr 1
    ring
  have heta:L^(-(1/4:ℝ))*L=L^(3/4:ℝ):=by
    calc
      _=L^(-(1/4:ℝ))*L^(1:ℝ):=by rw [Real.rpow_one]
      _=L^(-(1/4:ℝ)+1):=(Real.rpow_add hL0 _ _).symm
      _=L^(3/4:ℝ):=by congr 1;norm_num
  calc
    _≤1000*(2*L^r)^2:=mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hcap0.le hcap 2) (by norm_num)
    _=4000*L^(2*r):=by rw [show (2*L^r)^2=4*(L^r)^2 by ring,he];ring
    _≤ L^(3/4:ℝ):=by simpa only [one_mul] using hbudget
    _=L^(-(1/4:ℝ))*L:=heta.symm
theorem d200 (L:ℝ) (hL:1≤ L):
    Real.exp (-L^(-(1/4:ℝ))*L/(d86 L (1/8)*d86 L (5/32)))≤
      Real.exp (-(1/4:ℝ)*L^(15/32:ℝ)):=by
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  obtain ⟨hc1,hc1U⟩:=d87 L (1/8) hL (by norm_num)
  obtain ⟨hc2,hc2U⟩:=d87 L (5/32) hL (by norm_num)
  have hden:d86 L (1/8)*d86 L (5/32)≤4*L^(9/32:ℝ):=by
    calc
      _≤(2*L^(1/8:ℝ))*(2*L^(5/32:ℝ)):=mul_le_mul hc1U hc2U hc2.le (by positivity)
      _=4*(L^(1/8:ℝ)*L^(5/32:ℝ)):=by ring
      _=4*L^(9/32:ℝ):=by rw [←Real.rpow_add hL0];congr 2;norm_num
  have hratio:=div_le_div_of_nonneg_left
    (show 0≤ L^(-(1/4:ℝ))*L by positivity) (mul_pos hc1 hc2) hden
  have he:L^(-(1/4:ℝ))*L/(4*L^(9/32:ℝ))=(1/4:ℝ)*L^(15/32:ℝ):=by
    calc
      _=(1/4:ℝ)*(L^(-(1/4:ℝ)+1)/L^(9/32:ℝ)):=by
        rw [Real.rpow_add hL0,Real.rpow_one]
        ring
      _=(1/4:ℝ)*L^(15/32:ℝ):=by rw [←Real.rpow_sub hL0];congr 2;norm_num
  rw [he] at hratio
  apply Real.exp_le_exp.mpr
  simpa only [neg_mul,neg_div] using neg_le_neg hratio
theorem d3c (L:ℝ) (hL:1≤ L):
    0<⌈L^(1/8:ℝ)⌉₊ ∧
      (⌈L^(1/8:ℝ)⌉₊:ℝ)≤2*L^(1/8:ℝ) ∧
      1≤(⌈L^(1/8:ℝ)⌉₊:ℝ)*L^(-(1/8:ℝ)):=by
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hp:0< L^(1/8:ℝ):=Real.rpow_pos_of_pos hL0 _
  have h1:1≤ L^(1/8:ℝ):=Real.one_le_rpow hL (by norm_num)
  have hlo:L^(1/8:ℝ)≤(⌈L^(1/8:ℝ)⌉₊:ℝ):=Nat.le_ceil _
  have hup:(⌈L^(1/8:ℝ)⌉₊:ℝ)< L^(1/8:ℝ)+1:=Nat.ceil_lt_add_one hp.le
  have hpos:0<⌈L^(1/8:ℝ)⌉₊:=by exact_mod_cast hp.trans_le hlo
  have he:L^(1/8:ℝ)*L^(-(1/8:ℝ))=1:=by rw [←Real.rpow_add hL0];norm_num
  refine ⟨hpos,by linarith,?_⟩
  have h:=mul_le_mul_of_nonneg_right hlo (Real.rpow_nonneg hL0.le (-(1/8:ℝ)))
  rwa [he] at h
end N83

namespace N81
open Finset Filter N87 N83
open scoped Topology
theorem d1d1 (i:ℕ):
    Real.log ((16^(i+1):ℕ):ℝ)=((i:ℝ)+1)*Real.log 16:=by
  rw [Nat.cast_pow,Real.log_pow]
  push_cast
  norm_num
theorem d38 (L gamma:ℝ) (hL:0< L) (i:ℕ)
    (hi:⌈L^gamma/Real.log 16⌉₊ ≤ i):
    L^(gamma-1)≤ Real.log ((16^(i+1):ℕ):ℝ)/L:=by
  have hc:0< Real.log 16:=Real.log_pos (by norm_num)
  have hceil:L^gamma/Real.log 16≤(i:ℝ):=
    (Nat.le_ceil _).trans (by exact_mod_cast hi)
  have hmul:L^gamma≤(i:ℝ)*Real.log 16:=(div_le_iff₀ hc).mp hceil
  have hlog:L^gamma≤ Real.log ((16^(i+1):ℕ):ℝ):=by
    rw [d1d1]
    nlinarith
  have hid:L^(gamma-1)=L^gamma/L:=by rw [Real.rpow_sub hL,Real.rpow_one]
  rw [hid]
  exact div_le_div_of_nonneg_right hlog hL.le
theorem d136 (L:ℝ) (hL:0< L) (i:ℕ) (hi:i∈d12b L):
    L^(-(1/8:ℝ))≤ Real.log ((16^(i+1):ℕ):ℝ)/L:=by
  have h:=d38 L (7/8) hL i (d134 L i hi).1
  norm_num only [show (7/8-1:ℝ)=-(1/8:ℝ) by norm_num] at h
  exact h
theorem d2f6 (L:ℝ) (hL:0< L) (i:ℕ) (hi:i∈d2ee L):
    L^(-(5/32:ℝ))≤ Real.log ((16^(i+1):ℕ):ℝ)/L:=by
  have h:=d38 L (27/32) hL i (d2f5 L i hi).1
  norm_num only [show (27/32-1:ℝ)=-(5/32:ℝ) by norm_num] at h
  exact h
theorem d137 (L:ℝ) (i:ℕ) (hi:i∈d12b L):
    ∀j:ℕ,0< j→j≤ d2c5 L→
      8*eta L < |2*(j:ℝ)*(Real.log ((16^(i+1):ℕ):ℝ)/L)-1|:=by
  intro j hj hjK
  have h:=d135 L i hi j hj hjK
  have he:2*(j:ℝ)*(Real.log ((16^(i+1):ℕ):ℝ)/L)-1=
      2*(j:ℝ)*Real.log 16*((i:ℝ)+1)/L-1:=by
    rw [d1d1]
    ring
  rwa [he]
theorem d2a (i:ℕ):
    0<(16:ℕ)^i ∧ 0<(16:ℕ)^(i+1) ∧
      ((16^(i+1):ℕ):ℝ)≤16*((16^i:ℕ):ℝ):=by
  refine ⟨by positivity,by positivity,?_⟩
  rw [pow_succ,Nat.cast_mul]
  ring_nf
  exact le_rfl
theorem dd6:
    ∀ᶠL:ℝ in atTop,((d12b L).card:ℝ)≤ L^2 ∧ ((d2ee L).card:ℝ)≤ L^2:=by
  have hc:0< Real.log 16:=Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (1/Real.log 16+1)] with L hL h63
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hI:(d12b L).card≤ d133 L+1:=by
    have hsub:d12b L⊆range (d133 L+1):=fun i hi=>
      mem_range.mpr (Nat.lt_succ_of_le (d134 L i hi).2)
    simpa only [card_range] using card_le_card hsub
  have hJ:(d2ee L).card≤ d2f4 L+1:=by
    have hsub:d2ee L⊆range (d2f4 L+1):=fun i hi=>
      mem_range.mpr (Nat.lt_succ_of_le (d2f5 L i hi).2)
    simpa only [card_range] using card_le_card hsub
  have hcap:∀alpha:ℝ,alpha≤1→
      ((⌊L^alpha/Real.log 16⌋₊:ℕ):ℝ)+1≤ L^2:=by
    intro alpha h8
    have hpow:L^alpha≤ L:=by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL h8
    have hfloor:((⌊L^alpha/Real.log 16⌋₊:ℕ):ℝ)≤ L/Real.log 16:=
      (Nat.floor_le (by positivity)).trans (div_le_div_of_nonneg_right hpow hc.le)
    have hmul:(1/Real.log 16+1)*L≤ L*L:=mul_le_mul_of_nonneg_right h63 hL0.le
    calc
      _≤ L/Real.log 16+1:=by linarith
      _≤ L/Real.log 16+L:=by linarith
      _=(1/Real.log 16+1)*L:=by ring
      _≤ L^2:=by simpa only [pow_two] using hmul
  have hIR:((d12b L).card:ℝ)≤(d133 L:ℝ)+1:=by exact_mod_cast hI
  have hJR:((d2ee L).card:ℝ)≤(d2f4 L:ℝ)+1:=by exact_mod_cast hJ
  exact ⟨hIR.trans (hcap (29/32) (by norm_num)),hJR.trans (hcap (7/8) (by norm_num))⟩
end N81

namespace N59
theorem d3a (X Y c:ℝ) (hc:0< c) (hX:c≤ X) (hXY:2*X≤ Y):
    let a:=⌈X/c⌉₊
    let b:=⌊Y/c⌋₊
    0< a ∧ a≤ b ∧ (a:ℝ)≤2*X/c ∧ Y/(2*X)≤((b:ℝ)+1)/(a:ℝ):=by
  dsimp only
  let a:=⌈X/c⌉₊
  let b:=⌊Y/c⌋₊
  have hX0:0< X:=hc.trans_le hX
  have hY0:0< Y:=lt_of_lt_of_le (by positivity:(0:ℝ)<2*X) hXY
  have hAlo:X/c≤(a:ℝ):=Nat.le_ceil _
  have hAhi:(a:ℝ)< X/c+1:=Nat.ceil_lt_add_one (div_nonneg hX0.le hc.le)
  have hAr:0<(a:ℝ):=(div_pos hX0 hc).trans_le hAlo
  have ha:0< a:=by exact_mod_cast hAr
  have h10:(a:ℝ)≤2*X/c:=by
    have hx:1≤ X/c:=(one_le_div hc).mpr hX
    have h:(a:ℝ)≤2*(X/c):=by linarith
    calc
      _≤2*(X/c):=h
      _=2*X/c:=by ring
  have hAy:(a:ℝ)≤ Y/c:=h10.trans (div_le_div_of_nonneg_right hXY hc.le)
  have hab:a≤ b:=Nat.le_floor hAy
  have hBlo:Y/c≤(b:ℝ)+1:=(Nat.lt_floor_add_one (Y/c)).le
  have h7:(a:ℝ)*c≤2*X:=(le_div_iff₀ hc).mp h10
  have h15:Y≤((b:ℝ)+1)*c:=(div_le_iff₀ hc).mp hBlo
  have hnum:Y*(a:ℝ)≤((b:ℝ)+1)*(2*X):=by
    calc
      _≤(((b:ℝ)+1)*c)*(a:ℝ):=mul_le_mul_of_nonneg_right h15 hAr.le
      _=((a:ℝ)*c)*((b:ℝ)+1):=by ring
      _≤(2*X)*((b:ℝ)+1):=mul_le_mul_of_nonneg_right h7 (by positivity)
      _=((b:ℝ)+1)*(2*X):=by ring
  have h86:Y/(2*X)≤((b:ℝ)+1)/(a:ℝ):=
    (div_le_div_iff₀ (by positivity) hAr).mpr hnum
  exact ⟨ha,hab,h10,h86⟩
theorem d26a (L alpha beta c:ℝ) (hL:0< L) (hc:0< c)
    (hX:c≤ L^alpha) (hXY:2*L^alpha≤ L^beta):
    let a:=⌈L^alpha/c⌉₊
    let b:=⌊L^beta/c⌋₊
    0< a ∧ a≤ b ∧
      (beta-alpha)*Real.log L-Real.log 2≤ Real.log (((b:ℝ)+1)/(a:ℝ)):=by
  obtain ⟨ha,hab,haUpper,h86⟩:=d3a (L^alpha) (L^beta) c hc hX hXY
  refine ⟨ha,hab,?_⟩
  have he:L^beta/(2*L^alpha)=L^(beta-alpha)/2:=by
    rw [Real.rpow_sub hL]
    ring
  rw [he] at h86
  have hlog:=Real.log_le_log (by positivity:(0:ℝ)< L^(beta-alpha)/2) h86
  rwa [Real.log_div (ne_of_gt (Real.rpow_pos_of_pos hL (beta-alpha))) (by norm_num:(2:ℝ)≠0),
    Real.log_rpow hL] at hlog
end N59

namespace N11
open Finset N13
lemma d26d (x y:ℕ) (hxy:x≤ y):
    d26b x y=(∑p∈Nat.primesLE y,1/(p:ℝ))-
      (∑p∈Nat.primesLE x,1/(p:ℝ)):=by
  exact sum_sdiff_eq_sub (Nat.primesLE_mono hxy)
lemma d26c (x y z:ℕ) (hxy:x≤ y) (hyz:y≤ z):
    d26b x z=d26b x y+d26b y z:=by
  rw [d26d x z (hxy.trans hyz),d26d x y hxy,
    d26d y z hyz]
  ring
theorem d16c (a b:ℕ) (hab:a≤ b):
    (∑t∈Ico a b,d26b (16^t) (16^(t+1)))=
      d26b (16^a) (16^b):=by
  induction b with
  | zero=>
    have ha:a=0:=by omega
    subst a
    simp [d26b]
  | succ b ih=>
    by_cases ha:a≤ b
    · rw [sum_Ico_succ_top ha,ih ha]
      exact (d26c (16^a) (16^b) (16^(b+1))
        (Nat.pow_le_pow_right (by decide) ha)
        (Nat.pow_le_pow_right (by decide) (by omega))).symm
    · have he:a=b+1:=by omega
      subst a
      simp [d26b]
lemma d189 (a b:ℕ) (hab:a≤ b):
    (∑t∈Ico a b,1/((t:ℝ)+1))=(harmonic b:ℝ)-(harmonic a:ℝ):=by
  have hrepr:∀n:ℕ,(harmonic n:ℝ)=∑t∈range n,1/((t:ℝ)+1):=by
    intro n
    simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,
      Nat.cast_add,Nat.cast_one,one_div]
  rw [hrepr a,hrepr b]
  have h:=sum_range_add_sum_Ico (f:=fun t:ℕ=>1/((t:ℝ)+1)) hab
  linarith
theorem d18a (a b:ℕ) (ha:0< a) (hab:a≤ b):
    Real.log (((b:ℝ)+1)/(a:ℝ))-1≤∑t∈Ico a b,1/((t:ℝ)+1):=by
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hbR:0<(b:ℝ)+1:=by positivity
  have hlo:=log_add_one_le_harmonic b
  have hup:=harmonic_le_one_add_log a
  push_cast at hlo
  rw [d189 a b hab,Real.log_div (ne_of_gt hbR) (ne_of_gt haR)]
  linarith
theorem dfb:
    ∃Y:ℕ,∀a b:ℕ,0< a→a≤ b→Y≤16^(a+1)→
      (Real.log (((b:ℝ)+1)/(a:ℝ))-1)/16≤ d26b (16^a) (16^b):=by
  obtain ⟨Y,hY⟩:=dfc
  refine ⟨Y,?_⟩
  intro a b ha hab hYa
  have hlo:(∑t∈Ico a b,1/(16*((t:ℝ)+1)))≤
      ∑t∈Ico a b,d26b (16^t) (16^(t+1)):=by
    apply sum_le_sum
    intro t ht
    have hat:a≤ t:=(mem_Ico.mp ht).1
    exact hY t (hYa.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hid:(∑t∈Ico a b,1/(16*((t:ℝ)+1)))=
      (1/16:ℝ)*(∑t∈Ico a b,1/((t:ℝ)+1)):=by
    rw [mul_sum]
    apply sum_congr rfl
    intro t ht
    simp only [one_div,mul_inv_rev]
    ring
  rw [hid,d16c a b hab] at hlo
  have hlog:=d18a a b ha hab
  linarith
end N11

namespace N84
open Filter N59 N11
  N13 Na6
open scoped Topology
theorem ddd (alpha beta:ℝ)
    (halpha:0< alpha) (hab:alpha< beta):
    ∀ᶠL:ℝ in atTop,
      let a:=⌈L^alpha/Real.log 16⌉₊
      let b:=⌊L^beta/Real.log 16⌋₊
      0< a ∧ a≤ b ∧
        ((beta-alpha)*Real.log L-Real.log 2-1)/16≤
          d26b (16^a) (16^b):=by
  obtain ⟨Y,hY⟩:=dfb
  have hc:0< Real.log 16:=Real.log_pos (by norm_num)
  have hpow:Tendsto (fun L:ℝ=> L^alpha) atTop atTop:=tendsto_rpow_atTop halpha
  filter_upwards [de9 alpha beta 2 1 hab (by norm_num) (by norm_num),
    hpow.eventually (eventually_ge_atTop (Real.log 16)),
    hpow.eventually (eventually_ge_atTop (Real.log ((Y:ℝ)+1))),
    eventually_gt_atTop (0:ℝ)] with L hgap hbase hthreshold hL
  simp only [one_mul] at hgap
  let a:=⌈L^alpha/Real.log 16⌉₊
  let b:=⌊L^beta/Real.log 16⌋₊
  obtain ⟨ha,hab',hlogRatio⟩:=d26a L alpha beta (Real.log 16) hL hc hbase hgap
  have hceil:L^alpha≤(a:ℝ)*Real.log 16:=
    (div_le_iff₀ hc).mp (Nat.le_ceil (L^alpha/Real.log 16))
  have hnatPow:0<((16^a:ℕ):ℝ):=by positivity
  have hlogPow:Real.log ((16^a:ℕ):ℝ)=(a:ℝ)*Real.log 16:=by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have hexp:Real.exp (L^alpha)≤((16^a:ℕ):ℝ):=by
    calc
      _≤ Real.exp ((a:ℝ)*Real.log 16):=Real.exp_le_exp.mpr hceil
      _=((16^a:ℕ):ℝ):=by rw [←hlogPow,Real.exp_log hnatPow]
  have hac:(Y:ℝ)≤((16^a:ℕ):ℝ):=by
    have hyPos:0<(Y:ℝ)+1:=by positivity
    have hy:(Y:ℝ)+1≤ Real.exp (L^alpha):=by
      simpa only [Real.exp_log hyPos] using Real.exp_le_exp.mpr hthreshold
    linarith
  have hYa:Y≤16^(a+1):=by
    have hy:Y≤16^a:=by exact_mod_cast hac
    exact hy.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h6e:=hY a b ha hab' hYa
  refine ⟨ha,hab',?_⟩
  change ((beta-alpha)*Real.log L-Real.log 2-1)/16≤ d26b (16^a) (16^b)
  linarith
end N84

namespace N35
open Finset N36
theorem d271 (a b:ℕ) (ha:0< a) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ 2^a≤ q ∧ q≤2^b):
    (∑q∈Q,1/(q:ℝ))≤4*(harmonic b:ℝ):=by
  have hm:∀q∈Q,q.log2∈Icc a b:=by
    intro q hq
    have hq0:q≠0:=(hp q hq).1.ne_zero
    refine mem_Icc.mpr ⟨(Nat.le_log2 hq0).mpr (hp q hq).2.1,?_⟩
    rw [Nat.log2_eq_log_two]
    have h:=Nat.log_mono_right (b:=2) (hp q hq).2.2
    simpa only [Nat.log_pow (by decide:1<(2:ℕ))] using h
  have hs:∀t∈Icc a b,(∑q∈Q.filter (fun q=> q.log2=t),1/(q:ℝ))≤4/(t:ℝ):=by
    intro t ht
    have ht0:0< t:=ha.trans_le (mem_Icc.mp ht).1
    exact dc1 t ht0 (Q.filter (fun q=> q.log2=t)) (by
      intro q hq
      obtain ⟨hqQ,hl⟩:=mem_filter.mp hq
      have hlo:=Nat.log2_self_le (hp q hqQ).1.ne_zero
      have hhi:q<2^(q.log2+1):=Nat.lt_log2_self
      rw [hl] at hlo hhi
      exact ⟨(hp q hqQ).1,hlo,hhi.le⟩)
  have he:=sum_fiberwise_of_maps_to hm (fun q=>1/(q:ℝ))
  rw [←he]
  calc
    _≤∑t∈Icc a b,4/(t:ℝ):=sum_le_sum hs
    _≤∑t∈Icc 1 b,4/(t:ℝ):=by
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        exact mem_Icc.mpr ⟨ha.trans_le (mem_Icc.mp ht).1,(mem_Icc.mp ht).2⟩
      · intro t ht hnot
        positivity
    _=4*(harmonic b:ℝ):=by
      simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
        mul_sum,div_eq_mul_inv]
theorem d272 (a b:ℕ) (ha:0< a) (Q:Finset ℕ)
    (hp:∀q∈Q,q.Prime ∧ 2^a≤ q ∧ q≤2^b):
    (∑q∈Q,1/(q:ℝ))≤4*(1+Real.log (b:ℝ)):=by
  exact (d271 a b ha Q hp).trans
    (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log b) (by norm_num))
end N35

namespace Naf
open Finset Filter N35 N5
open scoped Topology
theorem d27e (Q:Finset ℕ) (B:ℕ)
    (hQ:∀p∈Q,p.Prime ∧ p≤ B):Q.card≤ B:=by
  have hsub:Q⊆Ioc 0 B:=fun p hp=> mem_Ioc.mpr ⟨(hQ p hp).1.pos,(hQ p hp).2⟩
  simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hsub
theorem dea (alpha:ℝ) (ha:0< alpha) (haU:alpha≤1):
    ∀ᶠL:ℝ in atTop,∀b:ℕ,∀Q:Finset ℕ,0< b→
      (∀p∈Q,p.Prime ∧ p≤16^b)→(b:ℝ)*Real.log 16≤ L^alpha→
      (∑p∈Q,1/(p:ℝ))≤16*Real.log L ∧
        Real.log ((Q.card:ℝ)+1)≤2*L^alpha:=by
  have hc:0< Real.log 16:=Real.log_pos (by norm_num)
  have hpow:Tendsto (fun L:ℝ=> L^alpha) atTop atTop:=tendsto_rpow_atTop ha
  filter_upwards [Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop (1+|Real.log (4/Real.log 16)|)),
    hpow.eventually (eventually_ge_atTop (Real.log 2)),
    eventually_ge_atTop (1:ℝ)] with L hLog hPow hL
  intro b Q hb hQ h8e
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hbR:0<(b:ℝ):=by exact_mod_cast hb
  have h7a:L^alpha≤ L:=by
    have h:=Real.rpow_le_rpow_of_exponent_le hL haU
    simpa only [Real.rpow_one] using h
  have hbL:(b:ℝ)≤ L/Real.log 16:=
    (le_div_iff₀ hc).mpr (h8e.trans h7a)
  have h4b:4*(b:ℝ)≤(4/Real.log 16)*L:=by
    have h:=mul_le_mul_of_nonneg_left hbL (by norm_num:(0:ℝ)≤4)
    calc
      _≤4*(L/Real.log 16):=h
      _=(4/Real.log 16)*L:=by ring
  have h69:Real.log (4*(b:ℝ))≤ Real.log (4/Real.log 16)+Real.log L:=by
    have h:=Real.log_le_log (by positivity:(0:ℝ)<4*(b:ℝ)) h4b
    rwa [Real.log_mul (by positivity:4/Real.log 16≠0) (ne_of_gt hL0)] at h
  have h6e:=d272 1 (4*b) (by decide) Q (by
    intro p hp
    obtain ⟨h7f,ha4⟩:=hQ p hp
    rw [d25] at ha4
    exact ⟨h7f,by simpa only [pow_one] using h7f.two_le,ha4⟩)
  have hcast:((4*b:ℕ):ℝ)=4*(b:ℝ):=by push_cast;rfl
  rw [hcast] at h6e
  have h68:0≤ Real.log L:=Real.log_nonneg hL
  have hAbs:Real.log (4/Real.log 16)≤|Real.log (4/Real.log 16)|:=le_abs_self _
  have h6f:(∑p∈Q,1/(p:ℝ))≤16*Real.log L:=by linarith
  have h20:Q.card≤16^b:=d27e Q (16^b) hQ
  have h22:(Q.card:ℝ)≤((16^b:ℕ):ℝ):=by exact_mod_cast h20
  have hB1:(1:ℝ)≤((16^b:ℕ):ℝ):=by exact_mod_cast (show 1≤(16:ℕ)^b from one_le_pow₀ (by decide))
  have hlogPow:Real.log ((16^b:ℕ):ℝ)=(b:ℝ)*Real.log 16:=by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have h21:Real.log ((Q.card:ℝ)+1)≤ Real.log 2+(b:ℝ)*Real.log 16:=by
    have h:=Real.log_le_log (by positivity:(0:ℝ)<(Q.card:ℝ)+1)
      (by linarith:(Q.card:ℝ)+1≤2*((16^b:ℕ):ℝ))
    rwa [Real.log_mul (by norm_num:(2:ℝ)≠0) (by positivity:((16^b:ℕ):ℝ)≠0),hlogPow] at h
  exact ⟨h6f,by linarith⟩
end Naf

namespace N82
open Finset Filter N87 N84
  Naf
open scoped Topology
theorem d22 (X:ℝ):
    Real.exp X≤((16^⌈X/Real.log 16⌉₊:ℕ):ℝ):=by
  have hc:0< Real.log 16:=Real.log_pos (by norm_num)
  have hceil:X≤(⌈X/Real.log 16⌉₊:ℝ)*Real.log 16:=
    (div_le_iff₀ hc).mp (Nat.le_ceil _)
  have hlog:Real.log ((16^⌈X/Real.log 16⌉₊:ℕ):ℝ)=
      (⌈X/Real.log 16⌉₊:ℝ)*Real.log 16:=by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have hpos:0<((16^⌈X/Real.log 16⌉₊:ℕ):ℝ):=by positivity
  calc
    _≤ Real.exp ((⌈X/Real.log 16⌉₊:ℝ)*Real.log 16):=Real.exp_le_exp.mpr hceil
    _=((16^⌈X/Real.log 16⌉₊:ℕ):ℝ):=by rw [←hlog,Real.exp_log hpos]
theorem d23 (X:ℝ) (hX:0≤ X):
    (⌊X/Real.log 16⌋₊:ℝ)*Real.log 16≤ X:=by
  have hc:0< Real.log 16:=Real.log_pos (by norm_num)
  exact (le_div_iff₀ hc).mp (Nat.floor_le (div_nonneg hX hc.le))
theorem d24 (X:ℝ) (hX:0≤ X):
    ((16^⌊X/Real.log 16⌋₊:ℕ):ℝ)≤ Real.exp X:=by
  have hlog:Real.log ((16^⌊X/Real.log 16⌋₊:ℕ):ℝ)=
      (⌊X/Real.log 16⌋₊:ℝ)*Real.log 16:=by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have hpos:0<((16^⌊X/Real.log 16⌋₊:ℕ):ℝ):=by positivity
  calc
    _=Real.exp ((⌊X/Real.log 16⌋₊:ℝ)*Real.log 16):=by rw [←hlog,Real.exp_log hpos]
    _≤ Real.exp X:=Real.exp_le_exp.mpr (d23 X hX)
theorem d138 (L:ℝ) (hL:1≤ L) (p:ℕ) (hp:p∈d132 L):
    p.Prime ∧ Real.exp (L^(27/32:ℝ))≤(p:ℝ) ∧ (p:ℝ)≤ Real.exp (L^(29/32:ℝ)):=by
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hd:=d140 L p hp
  have hlow:((16^(d12f L):ℕ):ℝ)≤(p:ℝ):=by exact_mod_cast hd.2.1.le
  have hhigh:(p:ℝ)≤((16^(d133 L):ℕ):ℝ):=by exact_mod_cast hd.2.2.1
  have hpow:L^(27/32:ℝ)≤ L^(7/8:ℝ):=Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  exact ⟨hd.1,(Real.exp_le_exp.mpr hpow).trans ((d22 (L^(7/8:ℝ))).trans hlow),
    hhigh.trans (d24 (L^(29/32:ℝ)) (Real.rpow_nonneg hL0.le _))⟩
theorem d2f7 (L:ℝ) (hL:1≤ L) (p:ℕ) (hp:p∈d2f3 L):
    p.Prime ∧ Real.exp (L^(27/32:ℝ))≤(p:ℝ) ∧ (p:ℝ)≤ Real.exp (L^(29/32:ℝ)):=by
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hd:=d2f8 L p hp
  have hlow:((16^(d2f2 L):ℕ):ℝ)≤(p:ℝ):=by exact_mod_cast hd.2.1.le
  have hhigh:(p:ℝ)≤((16^(d2f4 L):ℕ):ℝ):=by exact_mod_cast hd.2.2.1
  have hpow:L^(7/8:ℝ)≤ L^(29/32:ℝ):=Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  exact ⟨hd.1,(d22 (L^(27/32:ℝ))).trans hlow,
    (hhigh.trans (d24 (L^(7/8:ℝ)) (Real.rpow_nonneg hL0.le _))).trans
      (Real.exp_le_exp.mpr hpow)⟩
theorem dda:
    ∀ᶠL:ℝ in atTop,
      ((∑p∈d132 L,1/(p:ℝ))≤16*Real.log L ∧
        Real.log (((d132 L).card:ℝ)+1)≤2*L^(29/32:ℝ)) ∧
      ((∑p∈d2f3 L,1/(p:ℝ))≤16*Real.log L ∧
        Real.log (((d2f3 L).card:ℝ)+1)≤2*L^(29/32:ℝ)):=by
  filter_upwards [dea (29/32) (by norm_num) (by norm_num),
    ddd (7/8) (29/32) (by norm_num) (by norm_num),
    ddd (27/32) (7/8) (by norm_num) (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L ha4 hI hJ hL
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hbI:0< d133 L:=hI.1.trans_le hI.2.1
  have hbJ:0< d2f4 L:=hJ.1.trans_le hJ.2.1
  have h8f:(d133 L:ℝ)*Real.log 16≤ L^(29/32:ℝ):=
    d23 _ (Real.rpow_nonneg hL0.le _)
  have h90:(d2f4 L:ℝ)*Real.log 16≤ L^(29/32:ℝ):=
    (d23 _ (Real.rpow_nonneg hL0.le _)).trans
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num:(7/8:ℝ)≤29/32))
  exact ⟨ha4 (d133 L) (d132 L) hbI
      (fun p hp=>⟨(d140 L p hp).1,(d140 L p hp).2.2.1⟩) h8f,
    ha4 (d2f4 L) (d2f3 L) hbJ
      (fun p hp=>⟨(d2f8 L p hp).1,(d2f8 L p hp).2.2.1⟩) h90⟩
theorem d10b (L:ℝ) (hL:1< L) (P:ℕ) (hP:0< P)
    (hLog:Real.log (P:ℝ)=L):
    (∀p∈d132 L,p< P) ∧ (∀p∈d2f3 L,p< P):=by
  have hPR:0<(P:ℝ):=by exact_mod_cast hP
  have hExp:Real.exp (L^(29/32:ℝ))<(P:ℝ):=by
    have hpow:L^(29/32:ℝ)< L:=by
      simpa only [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt hL (by norm_num:(29/32:ℝ)<1)
    calc
      _< Real.exp L:=Real.exp_lt_exp.mpr hpow
      _=(P:ℝ):=by rw [←hLog,Real.exp_log hPR]
  constructor
  · intro p hp
    exact_mod_cast ((d138 L hL.le p hp).2.2.trans_lt hExp)
  · intro p hp
    exact_mod_cast ((d2f7 L hL.le p hp).2.2.trans_lt hExp)
end N82

namespace N86
open Finset Filter Nb5 Na7
  N87 N81 N82
  N83 Na6 N5
  Nd8
open scoped Topology
noncomputable def d305 (L:ℝ):ℝ:=
  Real.exp (-eta L*L/(d86 L (1/8)*d86 L (5/32)))
theorem d306 (L:ℝ) (hL:1≤ L):
    d305 L≤ Real.exp (-(1/4:ℝ)*L^(15/32:ℝ)):=d200 L hL
theorem de7:
    ∀ᶠL:ℝ in atTop,∀P:ℕ,Real.log (P:ℝ)=L→
      Nonempty ((i:↥(d12b L))→(j:↥(d2ee L))→
        d1 P (16^(i.val+1)) (16^(j.val+1)) (eta L) (d305 L)):=by
  filter_upwards [dd7 (1/8) (by norm_num) (by norm_num),
    dd7 (5/32) (by norm_num) (by norm_num),
    de9 (-(1/4)) 0 1 (1/16) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L h1c h1d h3e hL
  intro P hLog
  classical
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hEta:0< eta L:=Real.rpow_pos_of_pos hL0 _
  have h3f:eta L<1/8:=by
    simp only [Real.rpow_zero,one_mul,mul_one] at h3e
    change L^(-(1/4:ℝ))<1/8
    linarith
  have hK:1≤(d2c5 L:ℝ)*L^(-(1/8:ℝ)):=
    (d3c L hL).2.2
  have h3a:∀i:↥(d12b L),∀j:↥(d2ee L),
      Nonempty (d1 P (16^(i.val+1)) (16^(j.val+1)) (eta L) (d305 L)):=by
    intro i j
    obtain ⟨d,hk,hl⟩:=d102 P (16^(i.val+1)) (16^(j.val+1))
      (d2c5 L) L (L^(-(1/8:ℝ))) (L^(-(5/32:ℝ))) (eta L) hLog hL0
      (Real.rpow_pos_of_pos hL0 _) (Real.rpow_pos_of_pos hL0 _)
      (d136 L hL0 i.val i.property)
      (d2f6 L hL0 j.val j.property) hEta h3f hK
      (d137 L i.val i.property)
      h1c h1d
    exact ⟨d⟩
  exact ⟨fun i j=> Classical.choice (h3a i j)⟩
theorem de2:
    ∀ᶠL:ℝ in atTop,∀P:ℕ,∀hP:P.Prime,Odd P→Real.log (P:ℝ)=L→
      ∀N:ℕ,N< P→∀ψ:AddChar (ZMod P) ℂ,ψ≠1→∀a:ZMod P,a≠0→
      ‖∑n∈Ioc 0 N,ψ (a*(n:ZMod P)⁻¹)‖≤
        ((d12b L).card:ℝ)*((d2ee L).card:ℝ)*
          ((N:ℝ)*256*d305 L*(2+L))+
        ((d311 N (d132 L)).card:ℝ)+
        ((d311 N (d2f3 L)).card:ℝ):=by
  filter_upwards [de7,eventually_gt_atTop (1:ℝ)] with L h1e hL
  intro P hP hOdd hLog N hN ψ hψ a ha
  letI:Fact P.Prime:=⟨hP⟩
  obtain ⟨budget⟩:=h1e P hLog
  obtain ⟨h45,h93⟩:=d10b L hL P hP.pos hLog
  have hI:∀p∈d132 L,p.Prime ∧ p< P:=fun p hp=>⟨(d140 L p hp).1,h45 p hp⟩
  have hJ:∀q∈d2f3 L,q.Prime ∧ q< P:=fun q hq=>⟨(d2f8 L q hq).1,h93 q hq⟩
  have h:=d11f P N hOdd hN
    (d132 L) (d2f3 L) (d12b L) (d2ee L)
    (Nat.log 16) (Nat.log 16) (fun i=>16^i) (fun i=>16^i)
    (fun i=>16^(i+1)) (fun i=>16^(i+1)) hI hJ (d1ff L)
    (fun p hp=>(d140 L p hp).2.2.2)
    (fun q hq=>(d2f8 L q hq).2.2.2)
    (fun p hp=> let h:=d21 p (hI p hp).1.pos;⟨h.1,h.2.le⟩)
    (fun q hq=> let h:=d21 q (hJ q hq).1.pos;⟨h.1,h.2.le⟩)
    16 (eta L) (d305 L) (by norm_num)
    (fun i hi=> d2a i) (fun j hj=> d2a j) budget ψ hψ a ha
  simpa only [show (16:ℝ)^2=256 by norm_num,hLog] using h
end N86

namespace N9f
open Filter N0
open scoped Topology
noncomputable def d332 (L:ℝ):ℝ:=Real.exp 8*(5*L)^8
theorem dd4 (c d gamma epsilon:ℝ)
    (hg:0< gamma) (he:0< epsilon) (hd:0≤ d):
    ∀ᶠL:ℝ in atTop,c+d*Real.log L≤ epsilon*L^gamma:=by
  have hD:0< d+1:=by linarith
  filter_upwards [de3 (c/(d+1)) gamma (epsilon/(d+1)) hg (div_pos he hD),
    eventually_ge_atTop (1:ℝ)] with L hbudget hL
  have hlog:0≤ Real.log L:=Real.log_nonneg hL
  have hmul:=mul_le_mul_of_nonneg_left hbudget hD.le
  have hleft:(d+1)*(c/(d+1)+Real.log L)=c+(d+1)*Real.log L:=by
    field_simp [ne_of_gt hD]
  have hright:(d+1)*(epsilon/(d+1)*L^gamma)=epsilon*L^gamma:=by
    field_simp [ne_of_gt hD]
  rw [hleft,hright] at hmul
  linarith
theorem ddc (gamma epsilon:ℝ)
    (hg:0< gamma) (hg1:gamma<1) (he:0< epsilon):
    ∀ᶠL:ℝ in atTop,(1-(2:ℝ)^(gamma/2-1))⁻¹*L^(gamma/2)*(3+Real.log L)≤
      epsilon*L^gamma:=by
  have ha:0< gamma/2:=by linarith
  have hc:gamma/2-1<0:=by linarith
  have hC:0<(1-(2:ℝ)^(gamma/2-1))⁻¹:=inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hc))
  let C:ℝ:=(1-(2:ℝ)^(gamma/2-1))⁻¹
  filter_upwards [de3 3 (gamma/2) (epsilon/C) ha (div_pos he hC),
    eventually_gt_atTop (0:ℝ)] with L hbudget hL
  have hmul:=mul_le_mul_of_nonneg_left hbudget
    (mul_nonneg hC.le (Real.rpow_nonneg hL.le (gamma/2)))
  have hC0:C≠0:=ne_of_gt hC
  change C*L^(gamma/2)*(3+Real.log L)≤ C*L^(gamma/2)*((epsilon/C)*L^(gamma/2)) at hmul
  have hid:(C*L^(gamma/2))*((epsilon/C)*L^(gamma/2))=epsilon*L^gamma:=by
    calc
      _=epsilon*(L^(gamma/2)*L^(gamma/2)):=by field_simp [hC0] <;> ring
      _=epsilon*L^(gamma/2+gamma/2):=by rw [Real.rpow_add hL]
      _=epsilon*L^gamma:=by congr 2;ring
  simpa only [hid] using hmul
theorem d333 (L:ℝ) (hL:0< L):
    Real.log (d332 L)=8+8*Real.log 5+8*Real.log L:=by
  have hfive:0<5*L:=by positivity
  unfold d332
  rw [Real.log_mul (ne_of_gt (Real.exp_pos _)) (ne_of_gt (pow_pos hfive 8)),
    Real.log_exp,Real.log_pow,Real.log_mul (by norm_num:(5:ℝ)≠0) (ne_of_gt hL)]
  norm_num
  ring
theorem d334 (L:ℝ) (hL:1≤ L):1≤ d332 L:=by
  have hE:1≤ Real.exp 8:=Real.one_le_exp (by norm_num)
  have hp:1≤(5*L)^8:=one_le_pow₀ (by linarith:(1:ℝ)≤5*L)
  exact (show (1:ℝ)=1*1 by ring).trans_le (mul_le_mul hE hp (by norm_num) (Real.exp_nonneg _))
theorem df1 (gamma epsilon:ℝ) (hg:0< gamma) (he:0< epsilon):
    ∀ᶠL:ℝ in atTop,Real.log 3+1+Real.log (d332 L)≤ epsilon*L^gamma:=by
  filter_upwards [dd4 (Real.log 3+9+8*Real.log 5) 8 gamma epsilon
    hg he (by norm_num),eventually_gt_atTop (0:ℝ)] with L hbudget hL
  rw [d333 L hL]
  linarith
theorem dd8 (gamma epsilon:ℝ) (J:ℕ)
    (hg:0< gamma) (he:0< epsilon):
    ∀ᶠL:ℝ in atTop,Real.log (2*((J:ℝ)+1))+(J:ℝ)*Real.log (d332 L)≤
      epsilon*L^gamma:=by
  filter_upwards [dd4
    (Real.log (2*((J:ℝ)+1))+(J:ℝ)*(8+8*Real.log 5)) (8*(J:ℝ)) gamma epsilon hg he
    (by positivity),eventually_gt_atTop (0:ℝ)] with L hbudget hL
  rw [d333 L hL]
  nlinarith
end N9f

namespace N3c
open Filter N9f
open scoped Topology
theorem dd9 (a c epsilon d:ℝ)
    (ha:0< a) (hc:0< c) (heps:0< epsilon) (hd:0≤ d):
    ∀ᶠL:ℝ in atTop,Real.exp (-c*L^a)≤ epsilon*L^(-d):=by
  filter_upwards [dd4 (-Real.log epsilon) d a c ha hc hd,
    eventually_gt_atTop (0:ℝ)] with L hbudget hL
  calc
    _≤ Real.exp (Real.log epsilon+Real.log L*(-d)):=Real.exp_le_exp.mpr (by nlinarith)
    _=epsilon*L^(-d):=by
      rw [Real.exp_add,Real.exp_log heps,Real.rpow_def_of_pos hL]
end N3c

namespace Nb1
open Filter N86 N81
  N87 N3c
open scoped Topology
theorem dde:
    ∀ᶠL:ℝ in atTop,∀N:ℕ,
      ((d12b L).card:ℝ)*((d2ee L).card:ℝ)*
        ((N:ℝ)*256*d305 L*(2+L))≤(N:ℝ)*L^(-(1/2048:ℝ)):=by
  filter_upwards [dd6,
    dd9 (15/32) (1/4) (1/768) (5+1/2048)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L h17 hExp hL
  intro N
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have h8c:0≤ d305 L:=Real.exp_nonneg _
  have h25:0≤(N:ℝ)*256*d305 L*(2+L):=by positivity
  have h23:((d12b L).card:ℝ)*((d2ee L).card:ℝ)≤ L^4:=by
    calc
      _≤ L^2*L^2:=mul_le_mul h17.1 h17.2 (Nat.cast_nonneg _) (sq_nonneg L)
      _=L^4:=by ring
  have h89:(N:ℝ)*256*d305 L*(2+L)≤
      (N:ℝ)*768*L*Real.exp (-(1/4:ℝ)*L^(15/32:ℝ)):=by
    calc
      _≤(N:ℝ)*256*Real.exp (-(1/4:ℝ)*L^(15/32:ℝ))*(2+L):=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (d306 L hL) (by positivity)) (by linarith)
      _≤(N:ℝ)*256*Real.exp (-(1/4:ℝ)*L^(15/32:ℝ))*(3*L):=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _=(N:ℝ)*768*L*Real.exp (-(1/4:ℝ)*L^(15/32:ℝ)):=by ring
  have he:L^5*L^(-(5+1/2048:ℝ))=L^(-(1/2048:ℝ)):=by
    rw [←Real.rpow_natCast L 5,←Real.rpow_add hL0]
    congr 1
    norm_num
  calc
    _≤ L^4*((N:ℝ)*768*L*Real.exp (-(1/4:ℝ)*L^(15/32:ℝ))):=
      mul_le_mul h23 h89 h25 (pow_nonneg hL0.le 4)
    _=(N:ℝ)*768*L^5*Real.exp (-(1/4:ℝ)*L^(15/32:ℝ)):=by ring
    _≤(N:ℝ)*768*L^5*((1/768:ℝ)*L^(-(5+1/2048:ℝ))):=
      mul_le_mul_of_nonneg_left hExp (by positivity)
    _=(N:ℝ)*(L^5*L^(-(5+1/2048:ℝ))):=by ring
    _=(N:ℝ)*L^(-(1/2048:ℝ)):=by rw [he]
end Nb1

namespace Nd4
open Finset N46
noncomputable def d38a (H:ℝ):ℕ:=⌈2*H/Real.log 2⌉₊
theorem d38b (H:ℝ) (hH:0≤ H):
    3*H≤((2*d38a H+2:ℕ):ℝ)*Real.log 2:=by
  have hlog:0< Real.log 2:=Real.log_pos (by norm_num)
  have hceil:2*H/Real.log 2≤(d38a H:ℝ):=Nat.le_ceil _
  have hm:=mul_le_mul_of_nonneg_right hceil hlog.le
  rw [div_mul_cancel₀ _ (ne_of_gt hlog)] at hm
  push_cast
  nlinarith
theorem d38c (H:ℝ) (hH:0≤ H):
    ((2*d38a H+2:ℕ):ℝ)≤4*H/Real.log 2+4:=by
  have hlog:0< Real.log 2:=Real.log_pos (by norm_num)
  have hceil:(d38a H:ℝ)<2*H/Real.log 2+1:=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) hlog.le)
  have hmul:=mul_lt_mul_of_pos_left hceil (by norm_num:(0:ℝ)<2)
  have hid:2*(2*H/Real.log 2+1)+2=4*H/Real.log 2+4:=by ring
  push_cast
  linarith
end Nd4

namespace Nd3
open Filter N0
open scoped Topology
theorem d268 (q t:ℕ):
    Real.log (((t+1)*(q+1)^t:ℕ):ℝ)≤(t:ℝ)*(1+Real.log ((q:ℝ)+1)):=by
  have hq:0<(q:ℝ)+1:=by positivity
  have ht:0<(t:ℝ)+1:=by positivity
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  rw [Real.log_mul (ne_of_gt ht) (ne_of_gt (pow_pos hq t)),Real.log_pow]
  have h:=Real.log_le_sub_one_of_pos ht
  nlinarith
theorem de8 (C alpha beta:ℝ)
    (hC:0< C) (halpha:0≤ alpha) (hab:alpha< beta):
    ∀ᶠL:ℝ in atTop,∀q t:ℕ,
      (t:ℝ)≤ C*Real.log L→Real.log ((q:ℝ)+1)≤2*L^alpha→
        Real.log (((t+1)*(q+1)^t:ℕ):ℝ)≤(1/2:ℝ)*L^beta:=by
  have hgap:0< beta-alpha:=sub_pos.mpr hab
  have hsmall:0<1/(6*C):=by positivity
  filter_upwards [de3 0 (beta-alpha) (1/(6*C)) hgap hsmall,
    eventually_ge_atTop (1:ℝ)] with L hlogBudget hL
  intro q t ht hq
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hlog:0≤ Real.log L:=Real.log_nonneg hL
  have hpow:1≤ L^alpha:=Real.one_le_rpow hL halpha
  have hqlog:0≤ Real.log ((q:ℝ)+1):=Real.log_nonneg (by have hq0:(0:ℝ)≤ q:=Nat.cast_nonneg q;linarith)
  have hcoef:(3*C)*(1/(6*C))=(1/2:ℝ):=by field_simp [ne_of_gt hC];ring
  have hbud:3*C*Real.log L≤(1/2:ℝ)*L^(beta-alpha):=by
    have h:=mul_le_mul_of_nonneg_left hlogBudget (by positivity:(0:ℝ)≤3*C)
    simp only [zero_add] at h
    simpa only [←mul_assoc,hcoef] using h
  calc
    _≤(t:ℝ)*(1+Real.log ((q:ℝ)+1)):=d268 q t
    _≤(C*Real.log L)*(3*L^alpha):=
      mul_le_mul ht (by linarith) (by linarith) (mul_nonneg hC.le hlog)
    _=(3*C*Real.log L)*L^alpha:=by ring
    _≤((1/2:ℝ)*L^(beta-alpha))*L^alpha:=
      mul_le_mul_of_nonneg_right hbud (Real.rpow_nonneg hL0.le alpha)
    _=(1/2:ℝ)*L^beta:=by
      rw [mul_assoc,←Real.rpow_add hL0]
      congr 2
      ring
theorem d269 (q t:ℕ) (L beta N:ℝ)
    (hLog:Real.log (((t+1)*(q+1)^t:ℕ):ℝ)≤(1/2:ℝ)*L^beta)
    (hN:Real.exp (L^beta)≤ N):
    (((t+1)*(q+1)^t:ℕ):ℝ)≤ N*Real.exp (-(1/2:ℝ)*L^beta):=by
  have hpos:0<(((t+1)*(q+1)^t:ℕ):ℝ):=by positivity
  have h1:(((t+1)*(q+1)^t:ℕ):ℝ)≤ Real.exp ((1/2:ℝ)*L^beta):=by
    simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hLog
  have he:Real.exp (L^beta)*Real.exp (-(1/2:ℝ)*L^beta)=Real.exp ((1/2:ℝ)*L^beta):=by
    rw [←Real.exp_add]
    congr 1
    ring
  calc
    _≤ Real.exp ((1/2:ℝ)*L^beta):=h1
    _=Real.exp (L^beta)*Real.exp (-(1/2:ℝ)*L^beta):=he.symm
    _≤ N*Real.exp (-(1/2:ℝ)*L^beta):=mul_le_mul_of_nonneg_right hN (Real.exp_nonneg _)
end Nd3

namespace Nd9
open Finset Filter Nd8 Nd4
  Nd3 N3c Na6
  N9f Ndc
open scoped Topology
theorem df0 (C h alpha beta nu:ℝ)
    (hC:0< C) (hh:0< h) (ha:0≤ alpha) (hab:alpha< beta) (hnu:0< nu):
    ∀ᶠL:ℝ in atTop,∀N:ℕ,∀Q:Finset ℕ,
      (∀p∈Q,p.Prime)→
      h*Real.log L≤(∑p∈Q,1/(p:ℝ))→(∑p∈Q,1/(p:ℝ))≤ C*Real.log L→
      Real.log ((Q.card:ℝ)+1)≤2*L^alpha→
      (∀p∈Q,Real.exp (L^nu)≤(p:ℝ))→Real.exp (L^beta)≤(N:ℝ)→
        ((d311 N Q).card:ℝ)≤(N:ℝ)*L^(-h/2):=by
  let D:ℝ:=4*C/Real.log 2+4
  have hlog2:0< Real.log 2:=Real.log_pos (by norm_num)
  have hD:0< D:=by dsimp [D];positivity
  have hbeta:0< beta:=lt_of_le_of_lt ha hab
  filter_upwards [de8 D alpha beta hD ha hab,
    dd9 beta (1/2) (1/3) (h/2) hbeta (by norm_num) (by norm_num) (by linarith),
    dd9 nu (1/2) (1/3) (h/2) hnu (by norm_num) (by norm_num) (by linarith),
    de9 (-h) (-h/2) 2 (1/3) (by linarith) (by norm_num) (by norm_num),
    dd4 (Real.log C) 1 nu (1/2) hnu (by norm_num) (by norm_num),
    eventually_ge_atTop (Real.exp 1)] with L hpoly hsmallBeta hsmallNu hmainRate h1f hL
  intro N Q hQ h53 h54 h20 h6c hN
  have hL0:0< L:=(Real.exp_pos 1).trans_le hL
  have hL1:1≤ L:=(Real.one_le_exp (by norm_num:(0:ℝ)≤1)).trans hL
  have h6b:1≤ Real.log L:=by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hL
  let H:ℝ:=∑p∈Q,1/(p:ℝ)
  let s:=d38a H
  let t:=2*s+2
  have hH0:0≤ H:=sum_nonneg (fun p hp=> one_div_nonneg.mpr (Nat.cast_nonneg _))
  have ht:(t:ℝ)≤ D*Real.log L:=by
    have hs:(t:ℝ)≤4*H/Real.log 2+4:=d38c H hH0
    have hHU:H≤ C*Real.log L:=h54
    have hm:4*H/Real.log 2≤(4*C/Real.log 2)*Real.log L:=by
      calc
        _=(4/Real.log 2)*H:=by ring
        _≤(4/Real.log 2)*(C*Real.log L):=
          mul_le_mul_of_nonneg_left hHU (div_nonneg (by norm_num) hlog2.le)
        _=(4*C/Real.log 2)*Real.log L:=by ring
    dsimp only [D]
    nlinarith
  have hpLog:=hpoly Q.card t ht h20
  have hpRel:=d269 Q.card t L beta (N:ℝ) hpLog hN
  have h9e:((d326 Q t).card:ℝ)≤(N:ℝ)*Real.exp (-(1/2:ℝ)*L^beta):=by
    have hc:((d326 Q t).card:ℝ)≤(((t+1)*(Q.card+1)^t:ℕ):ℝ):=by
      exact_mod_cast d327 Q t
    exact hc.trans hpRel
  have h4d:H≤ Real.exp ((1/2:ℝ)*L^nu):=by
    have hlog:Real.log L≤ L:=by have:=Real.log_le_sub_one_of_pos hL0;linarith
    calc
      H≤ C*Real.log L:=h54
      _≤ C*L:=mul_le_mul_of_nonneg_left hlog hC.le
      _=Real.exp (Real.log C+Real.log L):=by rw [Real.exp_add,Real.exp_log hC,Real.exp_log hL0]
      _≤ Real.exp ((1/2:ℝ)*L^nu):=Real.exp_le_exp.mpr (by simpa only [one_mul] using h1f)
  have h9d:(N:ℝ)/Real.exp (L^nu)*H≤(N:ℝ)*Real.exp (-(1/2:ℝ)*L^nu):=by
    calc
      _=(N:ℝ)*(H/Real.exp (L^nu)):=by ring
      _≤(N:ℝ)*(Real.exp ((1/2:ℝ)*L^nu)/Real.exp (L^nu)):=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4d (Real.exp_nonneg _)) (Nat.cast_nonneg N)
      _=(N:ℝ)*Real.exp (-(1/2:ℝ)*L^nu):=by
        rw [←Real.exp_sub]
        congr 2
        ring
  have h6d:Real.exp (-H)≤ L^(-h):=by
    calc
      _≤ Real.exp (-h*Real.log L):=Real.exp_le_exp.mpr (by dsimp only [H];linarith)
      _=L^(-h):=by rw [Real.rpow_def_of_pos hL0];congr 1;ring
  have hsieve:=d124 N Q hQ s (d38b H hH0)
    (Real.exp (L^nu)) (Real.exp_pos _) h6c
  simp only [neg_div] at hmainRate ⊢
  have h1:=mul_le_mul_of_nonneg_left h6d (by positivity:(0:ℝ)≤2*(N:ℝ))
  have h2:=mul_le_mul_of_nonneg_left hmainRate (Nat.cast_nonneg N)
  have h2':2*(N:ℝ)*L^(-h)≤(N:ℝ)*((1/3:ℝ)*L^(-(h/2))):=by
    calc
      2*(N:ℝ)*L^(-h)=(N:ℝ)*(2*L^(-h)):=by ring
      _≤(N:ℝ)*((1/3:ℝ)*L^(-(h/2))):=h2
  have h3:=mul_le_mul_of_nonneg_left hsmallBeta (Nat.cast_nonneg N)
  have h4:=mul_le_mul_of_nonneg_left hsmallNu (Nat.cast_nonneg N)
  change ((d311 N Q).card:ℝ)≤2*(N:ℝ)*Real.exp (-H)+
    ((d326 Q t).card:ℝ)+(N:ℝ)/Real.exp (L^nu)*H at hsieve
  calc
    _≤2*(N:ℝ)*Real.exp (-H)+((d326 Q t).card:ℝ)+(N:ℝ)/Real.exp (L^nu)*H:=hsieve
    _≤2*(N:ℝ)*L^(-h)+(N:ℝ)*Real.exp (-(1/2:ℝ)*L^beta)+(N:ℝ)*Real.exp (-(1/2:ℝ)*L^nu):=
      add_le_add (add_le_add h1 h9e) h9d
    _≤(N:ℝ)*((1/3:ℝ)*L^(-(h/2)))+(N:ℝ)*((1/3:ℝ)*L^(-(h/2)))+
        (N:ℝ)*((1/3:ℝ)*L^(-(h/2))):=add_le_add (add_le_add h2' h3) h4
    _=(N:ℝ)*L^(-(h/2)):=by ring
end Nd9

namespace Nca
open Finset N5 Nc8
theorem d2c8 (Q S:Finset ℕ) (b:ℕ→ℕ) (a K:ℕ)
    (ha:0< a) (hS:∀ i ∈ S, a ≤ i)
    (hQ:∀p∈Q,p.Prime ∧ 16^(b p)≤ p ∧ p≤16^(b p+1))
    (L c eta:ℝ) (hL:0< L) (hc:0< c) (heta:0≤ eta):
    (∑p∈Q.filter (fun p=> b p∈d2c6 S K L c eta),1/(p:ℝ))≤
      (5/(a:ℝ))*((8*eta*L/c)*(∑j∈Icc 1 K,1/(j:ℝ))+(K:ℝ)):=by
  classical
  let R:=d2c6 S K L c eta
  let Qbad:=Q.filter (fun p=> b p∈R)
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hmap:∀p∈Qbad,b p∈R:=fun p hp=>(mem_filter.mp hp).2
  have hbin:∀i∈R,(∑p∈Qbad.filter (fun p=> b p=i),1/(p:ℝ))≤5/(a:ℝ):=by
    intro i hi
    have hiS:i∈S:=by
      have hmem:i∈S ∧ ∃j∈Icc 1 K,|2*(j:ℝ)*c*((i:ℝ)+1)/L-1|≤8*eta:=by
        simpa only [R,d2c6,mem_filter] using hi
      exact hmem.1
    have hai:a ≤ i:=hS i hiS
    have hi0:0< i:=ha.trans_le hai
    have hmass:=d26 i hi0 (Qbad.filter (fun p=> b p=i)) (by
      intro p hp
      obtain ⟨hpBad,hpi⟩:=mem_filter.mp hp
      have hpQ:p∈Q:=(mem_filter.mp hpBad).1
      simpa only [hpi] using hQ p hpQ)
    have hInv:=one_div_le_one_div_of_le haR (by exact_mod_cast hai:(a:ℝ)≤ i)
    exact hmass.trans (by
      have hmul:=mul_le_mul_of_nonneg_left hInv (by norm_num:(0:ℝ)≤5)
      simpa only [mul_one_div] using hmul)
  have hsum:(∑p∈Qbad,1/(p:ℝ))≤(R.card:ℝ)*(5/(a:ℝ)):=by
    rw [←sum_fiberwise_of_maps_to hmap (fun p=>1/(p:ℝ))]
    calc
      _≤∑i∈R,5/(a:ℝ):=sum_le_sum hbin
      _=(R.card:ℝ)*(5/(a:ℝ)):=by simp
  have hcR:=d2c7 S K L c eta hL hc heta
  have hprod:=mul_le_mul_of_nonneg_right hcR (by positivity:(0:ℝ)≤5/(a:ℝ))
  exact hsum.trans (by simpa only [mul_comm] using hprod)
end Nca

namespace Nc9
open Finset Filter Nca Na6
  N0
open scoped Topology
theorem d11d (a K:ℕ) (ha:0< a) (hK:0< K)
    (L c eta X Z:ℝ) (hL:0≤ L) (hc:0< c) (heta:0≤ eta)
    (hX:0< X) (hZ:0< Z) (haLower:X/c≤(a:ℝ)) (h60:(K:ℝ)≤2*Z):
    (5/(a:ℝ))*((8*eta*L/c)*(∑j∈Icc 1 K,1/(j:ℝ))+(K:ℝ))≤
      (40*eta*L/X)*(1+Real.log 2+Real.log Z)+10*c*Z/X:=by
  have haR:0<(a:ℝ):=by exact_mod_cast ha
  have hKR:0<(K:ℝ):=by exact_mod_cast hK
  have hlogK:Real.log (K:ℝ)≤ Real.log 2+Real.log Z:=by
    have h:=Real.log_le_log hKR h60
    rwa [Real.log_mul (by norm_num:(2:ℝ)≠0) (ne_of_gt hZ)] at h
  have hHeq:(∑j∈Icc 1 K,1/(j:ℝ))=(harmonic K:ℝ):=by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  have hH:(∑j∈Icc 1 K,1/(j:ℝ))≤1+Real.log 2+Real.log Z:=by
    rw [hHeq]
    have h:=harmonic_le_one_add_log K
    linarith
  have hInv:1/(a:ℝ)≤ c/X:=by
    apply (div_le_div_iff₀ haR hX).mpr
    have h:X≤(a:ℝ)*c:=(div_le_iff₀ hc).mp haLower
    nlinarith
  have h5:5/(a:ℝ)≤5*c/X:=by
    calc
      _=5*(1/(a:ℝ)):=by ring
      _≤5*(c/X):=mul_le_mul_of_nonneg_left hInv (by norm_num)
      _=5*c/X:=by ring
  have h56:(8*eta*L/c)*(∑j∈Icc 1 K,1/(j:ℝ))+(K:ℝ)≤
      (8*eta*L/c)*(1+Real.log 2+Real.log Z)+2*Z:=
    add_le_add (mul_le_mul_of_nonneg_left hH (by positivity)) h60
  have h57:0≤(8*eta*L/c)*(∑j∈Icc 1 K,1/(j:ℝ))+(K:ℝ):=by
    exact add_nonneg (mul_nonneg (by positivity)
      (sum_nonneg (fun j hj=> one_div_nonneg.mpr (Nat.cast_nonneg _)))) (Nat.cast_nonneg K)
  calc
    _≤(5*c/X)*((8*eta*L/c)*(1+Real.log 2+Real.log Z)+2*Z):=
      mul_le_mul h5 h56 h57 (by positivity)
    _=(40*eta*L/X)*(1+Real.log 2+Real.log Z)+10*c*Z/X:=by
      field_simp [ne_of_gt hc,ne_of_gt hX]
      <;> ring
theorem dd2 (c:ℝ) (hc:0< c):
    ∀ᶠL:ℝ in atTop,
      40*L^(-(1/8:ℝ))*(1+Real.log 2+(1/8:ℝ)*Real.log L)+10*c*L^(-(3/4:ℝ))≤1:=by
  have hC:0<40*(1+Real.log 2):=by have:=Real.log_pos (by norm_num:(1:ℝ)<2);positivity
  filter_upwards [de9 (-(1/8)) 0 (40*(1+Real.log 2)) (1/3)
      (by norm_num) hC (by norm_num),
    de9 (-(3/4)) 0 (10*c) (1/3) (by norm_num) (by positivity) (by norm_num),
    de3 0 (1/8) (1/15) (by norm_num) (by norm_num),
    eventually_gt_atTop (0:ℝ)] with L h1 h2 hlog hL
  simp only [Real.rpow_zero,mul_one] at h1 h2
  simp only [zero_add] at hlog
  have hmul:L^(-(1/8:ℝ))*L^(1/8:ℝ)=1:=by
    rw [←Real.rpow_add hL]
    norm_num
  have h3:5*L^(-(1/8:ℝ))*Real.log L≤(1/3:ℝ):=by
    have h:=mul_le_mul_of_nonneg_left hlog (by positivity:(0:ℝ)≤5*L^(-(1/8:ℝ)))
    have he:5*L^(-(1/8:ℝ))*((1/15:ℝ)*L^(1/8:ℝ))=(1/3:ℝ):=by
      calc
        _=(1/3:ℝ)*(L^(-(1/8:ℝ))*L^(1/8:ℝ)):=by ring
        _=(1/3:ℝ):=by rw [hmul];ring
    simpa only [he] using h
  nlinarith
theorem dec (c:ℝ) (hc:0< c):
    ∀ᶠL:ℝ in atTop,∀Q S:Finset ℕ,∀b:ℕ→ℕ,∀a K:ℕ,
      0< a→0< K→(∀ i ∈ S, a ≤ i)→
      (∀p∈Q,p.Prime ∧ 16^(b p)≤ p ∧ p≤16^(b p+1))→
      L^(7/8:ℝ)/c≤(a:ℝ)→(K:ℝ)≤2*L^(1/8:ℝ)→
        (∑p∈Q.filter (fun p=> b p∈Nc8.d2c6 S K L c (L^(-(1/4:ℝ)))),1/(p:ℝ))≤1:=by
  filter_upwards [dd2 c hc,eventually_gt_atTop (0:ℝ)] with L hsmall hL
  intro Q S b a K ha hK hS hQ haLower h60
  have h6e:=d2c8 Q S b a K ha hS hQ L c (L^(-(1/4:ℝ))) hL hc
    (Real.rpow_nonneg hL.le _)
  have h4a:=d11d a K ha hK L c (L^(-(1/4:ℝ))) (L^(7/8:ℝ)) (L^(1/8:ℝ))
    hL.le hc (Real.rpow_nonneg hL.le _) (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hL _)
    haLower h60
  have h1:L^(-(1/4:ℝ))*L/L^(7/8:ℝ)=L^(-(1/8:ℝ)):=by
    calc
      _=L^(-(1/4:ℝ)+1-(7/8:ℝ)):=by
        rw [Real.rpow_sub hL,Real.rpow_add hL,Real.rpow_one]
      _=L^(-(1/8:ℝ)):=by congr 1;norm_num
  have h2:L^(1/8:ℝ)/L^(7/8:ℝ)=L^(-(3/4:ℝ)):=by
    rw [←Real.rpow_sub hL]
    congr 1
    norm_num
  have he:(40*L^(-(1/4:ℝ))*L/L^(7/8:ℝ))*(1+Real.log 2+Real.log (L^(1/8:ℝ)))+
      10*c*L^(1/8:ℝ)/L^(7/8:ℝ)=
      40*L^(-(1/8:ℝ))*(1+Real.log 2+(1/8:ℝ)*Real.log L)+10*c*L^(-(3/4:ℝ)):=by
    calc
      _=40*(L^(-(1/4:ℝ))*L/L^(7/8:ℝ))*(1+Real.log 2+Real.log (L^(1/8:ℝ)))+
        10*c*(L^(1/8:ℝ)/L^(7/8:ℝ)):=by ring
      _=_:=by rw [h1,h2,Real.log_rpow hL]
  exact h6e.trans (h4a.trans (by rwa [he]))
end Nc9

namespace Ncb
open Finset Filter N87 N85
  N84 Nc9 N83
  N5 N13
open scoped Topology
theorem ddb:
    ∀ᶠL:ℝ in atTop,(1/1024:ℝ)*Real.log L≤∑p∈d132 L,1/(p:ℝ):=by
  have hc:0< Real.log 16:=Real.log_pos (by norm_num)
  filter_upwards [ddd (7/8) (29/32) (by norm_num) (by norm_num),
    dec (Real.log 16) hc,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (64*(Real.log 2+1)+1024)),
    eventually_ge_atTop (1:ℝ)] with L hRaw h8b hLog hL
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  obtain ⟨h62,h60,h5d⟩:=d3c L hL
  have hQ:∀p∈d2a5 (d12f L) (d133 L),
      p.Prime ∧ 16^(Nat.log 16 p)≤ p ∧ p≤16^(Nat.log 16 p+1):=by
    intro p hp
    have hprime:=((d1e4 _ _ _).mp hp).1
    have hb:=d21 p hprime.pos
    exact ⟨hprime,hb.1,hb.2.le⟩
  have hBad:(∑p∈(d2a5 (d12f L) (d133 L)).filter
      (fun p=> Nat.log 16 p∈Nc8.d2c6
        (Icc (d12f L) (d133 L)) (d2c5 L) L (Real.log 16) (eta L)),1/(p:ℝ))≤1:=by
    exact h8b (d2a5 (d12f L) (d133 L))
      (Icc (d12f L) (d133 L)) (Nat.log 16) (d12f L) (d2c5 L)
      hRaw.1 h62 (fun i hi=>(mem_Icc.mp hi).1) hQ (Nat.le_ceil _) h60
  have hEq:=d2a7 (d12f L) (d133 L)
    (d2c5 L) L (eta L)
  change d26b (16^(d12f L)) (16^(d133 L))=
    (∑p∈d132 L,1/(p:ℝ))+
    ∑p∈(d2a5 (d12f L) (d133 L)).filter
      (fun p=> Nat.log 16 p∈Nc8.d2c6
        (Icc (d12f L) (d133 L)) (d2c5 L) L (Real.log 16) (eta L)),1/(p:ℝ) at hEq
  have h6e:((29/32-7/8:ℝ)*Real.log L-Real.log 2-1)/16≤
      d26b (16^(d12f L)) (16^(d133 L)):=hRaw.2.2
  linarith
theorem dee:
    ∀ᶠL:ℝ in atTop,(1/1024:ℝ)*Real.log L≤∑p∈d2f3 L,1/(p:ℝ):=by
  filter_upwards [ddd (27/32) (7/8) (by norm_num) (by norm_num),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (64*(Real.log 2+1)+1024))] with L hRaw hLog
  change (1/1024:ℝ)*Real.log L≤ d26b (16^(d2f2 L)) (16^(d2f4 L))
  have h6e:((7/8-27/32:ℝ)*Real.log L-Real.log 2-1)/16≤
      d26b (16^(d2f2 L)) (16^(d2f4 L)):=hRaw.2.2
  linarith
end Ncb

namespace N88
open Finset Filter Nd9 Ncb
  N82 N87 Nd8
open scoped Topology
theorem de6:
    ∀ᶠL:ℝ in atTop,∀N:ℕ,Real.exp (L^(15/16:ℝ))≤(N:ℝ)→
      ((d311 N (d132 L)).card:ℝ)≤(N:ℝ)*L^(-(1/2048:ℝ)) ∧
      ((d311 N (d2f3 L)).card:ℝ)≤(N:ℝ)*L^(-(1/2048:ℝ)):=by
  filter_upwards [df0 16 (1/1024) (29/32) (15/16) (27/32)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    ddb,dee,dda,
    eventually_ge_atTop (1:ℝ)] with L h96 h44 h92 ha4 hL
  intro N hN
  have hI:=h96 N (d132 L) (fun p hp=>(d140 L p hp).1)
    h44 ha4.1.1 ha4.1.2 (fun p hp=>(d138 L hL p hp).2.1) hN
  have hJ:=h96 N (d2f3 L) (fun p hp=>(d2f8 L p hp).1)
    h92 ha4.2.1 ha4.2.2 (fun p hp=>(d2f7 L hL p hp).2.1) hN
  have he:(-(1/1024:ℝ)/2)=-(1/2048:ℝ):=by norm_num
  exact ⟨by simpa only [he] using hI,by simpa only [he] using hJ⟩
end N88

namespace Nf0
open Finset Filter Nb1 N88
  N86 N87 Nd8
  Na6
open scoped Topology
theorem deb:
    ∀ᶠL:ℝ in atTop,∀P:ℕ,∀hP:P.Prime,Odd P→Real.log (P:ℝ)=L→
      ∀N:ℕ,Real.exp (L^(15/16:ℝ))≤(N:ℝ)→N< P→
      ∀ψ:AddChar (ZMod P) ℂ,ψ≠1→∀a:ZMod P,a≠0→
      ‖∑n∈Ioc 0 N,ψ (a*(n:ZMod P)⁻¹)‖≤(N:ℝ)*L^(-(1/4096:ℝ)):=by
  filter_upwards [de2,dde,
    de6,
    de9 (-(1/2048)) (-(1/4096)) 3 1
      (by norm_num) (by norm_num) (by norm_num)] with L h59 h49 hBad ha7
  intro P hP hOdd hLog N h73 hN ψ hψ a ha
  have h:=h59 P hP hOdd hLog N hN ψ hψ a ha
  obtain ⟨h11,h12⟩:=hBad N h73
  have h29:=h49 N
  calc
    _≤((d12b L).card:ℝ)*((d2ee L).card:ℝ)*
        ((N:ℝ)*256*d305 L*(2+L))+
        ((d311 N (d132 L)).card:ℝ)+
        ((d311 N (d2f3 L)).card:ℝ):=h
    _≤(N:ℝ)*(3*L^(-(1/2048:ℝ))):=by nlinarith [h29,h11,h12]
    _≤(N:ℝ)*L^(-(1/4096:ℝ)):=by
      have hm:=mul_le_mul_of_nonneg_left ha7 (Nat.cast_nonneg N)
      simpa only [one_mul] using hm
theorem d3a6:
    ∀ᶠP:ℕ in atTop,∀hP:P.Prime,Odd P→
      ∀N:ℕ,Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤(N:ℝ)→N< P→
      ∀ψ:AddChar (ZMod P) ℂ,ψ≠1→∀a:ZMod P,a≠0→
      ‖∑n∈Ioc 0 N,ψ (a*(n:ZMod P)⁻¹)‖≤
        (N:ℝ)*(Real.log (P:ℝ))^(-(1/4096:ℝ)):=by
  have hlog:Tendsto (fun P:ℕ=> Real.log (P:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually deb] with P h
  intro hP hOdd N h73 hN ψ hψ a ha
  exact h P hP hOdd rfl N h73 hN ψ hψ a ha
end Nf0

namespace N8f
open Finset Filter N90 Nf0
open scoped Topology
theorem d226 {F:Type*} [Field F]
    (ψ:AddChar F ℂ) (a:F) (K L U:ℕ) (hLU:L≤ U) (hUK:U≤2*K)
    (E:ℝ) (hE:0≤ E)
    (hU:‖d1b6 ψ a U‖≤(U:ℝ)*E)
    (hL:‖d1b6 ψ a L‖≤(L:ℝ)*E)
    (hUh:‖d1b6 ψ (a*(2:F)⁻¹) (U/2)‖≤((U/2:ℕ):ℝ)*E)
    (hLh:‖d1b6 ψ (a*(2:F)⁻¹) (L/2)‖≤((L/2:ℕ):ℝ)*E):
    ‖d21a ψ a L U‖≤6*(K:ℝ)*E:=by
  have hsplit:‖d21a ψ a L U‖≤
      ‖d1b6 ψ a U‖+‖d1b6 ψ (a*(2:F)⁻¹) (U/2)‖+
        ‖d1b6 ψ a L‖+‖d1b6 ψ (a*(2:F)⁻¹) (L/2)‖:=by
    rw [d225 ψ a L U hLU,d229,d229]
    have h:=norm_sub_le (d1b6 ψ a U-d1b6 ψ (a*(2:F)⁻¹) (U/2))
      (d1b6 ψ a L-d1b6 ψ (a*(2:F)⁻¹) (L/2))
    have h1:=norm_sub_le (d1b6 ψ a U) (d1b6 ψ (a*(2:F)⁻¹) (U/2))
    have h2:=norm_sub_le (d1b6 ψ a L) (d1b6 ψ (a*(2:F)⁻¹) (L/2))
    linarith only [h,h1,h2]
  have hUk:((U/2:ℕ):ℝ)≤(K:ℝ):=by exact_mod_cast (show U/2≤ K by omega)
  have hLk:((L/2:ℕ):ℝ)≤(K:ℝ):=by exact_mod_cast (show L/2≤ K by omega)
  have hUr:(U:ℝ)≤2*(K:ℝ):=by exact_mod_cast hUK
  have hLr:(L:ℝ)≤2*(K:ℝ):=by exact_mod_cast (show L≤2*K by omega)
  have hbudget:(U:ℝ)+((U/2:ℕ):ℝ)+(L:ℝ)+((L/2:ℕ):ℝ)≤6*(K:ℝ):=by linarith
  have hmul:=mul_le_mul_of_nonneg_right hbudget hE
  nlinarith only [hsplit,hU,hL,hUh,hLh,hmul]
theorem d3a4:
    ∀ᶠP:ℕ in atTop,∀hP:P.Prime,letI:Fact P.Prime:=⟨hP⟩;Odd P→∀K L U:ℕ,L≤ U→U≤2*K→U< P→
      Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((L/2:ℕ):ℝ)→
      ∀ψ:AddChar (ZMod P) ℂ,ψ≠1→∀a:ZMod P,a≠0→
      ‖d21a ψ a L U‖≤6*(K:ℝ)*(Real.log (P:ℝ))^(-(1/4096:ℝ)):=by
  filter_upwards [d3a6] with P h
  intro hP
  letI:Fact P.Prime:=⟨hP⟩
  intro hOdd K L U hLU hUK hUP hmin ψ hψ a ha
  have hp3:3≤ P:=by have hp2:=hP.two_le;have hodd:=Nat.odd_iff.mp hOdd;omega
  have h2:(2:ZMod P)≠0:=by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt (by omega) hp3)
      ((ZMod.natCast_eq_zero_iff 2 P).mp hz)
  have ha2:a*(2:ZMod P)⁻¹≠0:=mul_ne_zero ha (inv_ne_zero h2)
  have hLL:L/2≤ L:=Nat.div_le_self _ _
  have hUL:L/2≤ U:=hLL.trans hLU
  have hhalf:L/2≤ U/2:=Nat.div_le_div_right hLU
  have hminL:Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤(L:ℝ):=
    hmin.trans (by exact_mod_cast hLL)
  have hminU:Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤(U:ℝ):=
    hmin.trans (by exact_mod_cast hUL)
  have hminUh:Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((U/2:ℕ):ℝ):=
    hmin.trans (by exact_mod_cast hhalf)
  apply d226 ψ a K L U hLU hUK _ (Real.rpow_nonneg (Real.log_natCast_nonneg P) _)
  · exact h hP hOdd U hminU hUP ψ hψ a ha
  · exact h hP hOdd L hminL (hLU.trans_lt hUP) ψ hψ a ha
  · exact h hP hOdd (U/2) hminUh ((Nat.div_le_self _ _).trans_lt hUP) ψ hψ _ ha2
  · exact h hP hOdd (L/2) hmin (hLL.trans_lt (hLU.trans_lt hUP)) ψ hψ _ ha2
end N8f

namespace N2b
open Finset N2c N7c N67
  Nc Ne4 Ne2
theorem d95 (P K:ℕ) [NeZero P] (hK:K≤ P)
    (ψ:AddChar (ZMod P) ℂ) (s:ZMod P):
    d1d8 ψ (d8f P K) s=∑j∈range K,(ψ s)^j:=by
  classical
  unfold d1d8 d8f
  rw [sum_image]
  · apply sum_congr rfl
    intro j hj
    have hmul:s*(j:ZMod P)=j•s:=by simp [nsmul_eq_mul,mul_comm]
    rw [hmul,AddChar.map_nsmul_eq_pow]
  · intro i hi j hj he
    have hiP:i< P:=(mem_range.mp hi).trans_le hK
    have hjP:j< P:=(mem_range.mp hj).trans_le hK
    have hv:=congrArg ZMod.val he
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hiP,Nat.mod_eq_of_lt hjP] using hv
theorem d94 (P K:ℕ) [NeZero P] (hK:K≤ P)
    (ψ:AddChar (ZMod P) ℂ) (s:ZMod P) (hs:ψ s≠1):
    ‖d1d8 ψ (d8f P K) s‖≤2/‖ψ s-1‖:=by
  rw [d95 P K hK ψ s]
  exact d3a8 (ψ s) (AddChar.norm_apply ψ s) hs K
theorem d97 (P K j:ℕ) [NeZero P] (hK:K≤ P)
    (hj:0< j) (hjP:2*j≤ P):
    ‖d1d8 ZMod.stdAddChar (d8f P K) (j:ZMod P)‖≤(P:ℝ)/(2*(j:ℝ)):=by
  exact (d94 P K hK ZMod.stdAddChar (j:ZMod P)
    (d356 P j hj (by omega))).trans (d358 P j hj hjP)
theorem d96 (P K j:ℕ) [NeZero P] (hK:K≤ P)
    (hj:0< j) (hjP:j< P) (hhigh:P≤2*j):
    ‖d1d8 ZMod.stdAddChar (d8f P K) (j:ZMod P)‖≤
      (P:ℝ)/(2*((P-j:ℕ):ℝ)):=by
  have hrel:(j:ZMod P)=-((P-j:ℕ):ZMod P):=by
    apply eq_neg_of_add_eq_zero_left
    rw [←Nat.cast_add,Nat.add_sub_of_le hjP.le]
    exact (ZMod.natCast_eq_zero_iff P P).mpr dvd_rfl
  rw [hrel,d1db]
  exact d97 P K (P-j) hK (by omega) (by omega)
theorem d93 (P K j:ℕ) [NeZero P] (hK:K≤ P)
    (hj:0< j) (hjP:j< P):
    ‖d1d8 ZMod.stdAddChar (d8f P K) (j:ZMod P)‖≤
      (P:ℝ)/(2*((min j (P-j):ℕ):ℝ)):=by
  by_cases h:2*j≤ P
  · have hm:min j (P-j)=j:=min_eq_left (by omega)
    rw [hm]
    exact d97 P K j hK hj h
  · have hm:min j (P-j)=P-j:=min_eq_right (by omega)
    rw [hm]
    exact d96 P K j hK hj hjP (by omega)
end N2b

namespace Nc3
open Finset
theorem d2b5 (n:ℕ) (hn:0< n):
    1/((n:ℝ)+1)^2≤1/(n:ℝ)-1/((n:ℝ)+1):=by
  have hnR:0<(n:ℝ):=by exact_mod_cast hn
  have hp:0<(n:ℝ)+1:=by positivity
  calc
    _≤1/((n:ℝ)*((n:ℝ)+1)):=
      one_div_le_one_div_of_le (mul_pos hnR hp) (by nlinarith)
    _=1/(n:ℝ)-1/((n:ℝ)+1):=by
      field_simp [ne_of_gt hnR,ne_of_gt hp]
      <;> ring
theorem d2b7 (M N:ℕ) (hM:0< M) (hMN:M≤ N):
    (∑j∈Ioc M N,1/(j:ℝ)^2)≤1/(M:ℝ)-1/(N:ℝ):=by
  induction N with
  | zero=> omega
  | succ N ih=>
    by_cases h:M≤ N
    · rw [sum_Ioc_succ_top h]
      have hprev:=ih h
      have hstep:=d2b5 N (lt_of_lt_of_le hM h)
      push_cast
      linarith
    · have he:M=N+1:=by omega
      subst M
      simp
theorem d2b6 (M N:ℕ) (hM:0< M):
    (∑j∈Ioc M N,1/(j:ℝ)^2)≤1/(M:ℝ):=by
  by_cases hMN:M≤ N
  · have h:=d2b7 M N hM hMN
    have hpos:0≤1/(N:ℝ):=one_div_nonneg.mpr (Nat.cast_nonneg _)
    linarith
  · have hem:Ioc M N=∅:=Ioc_eq_empty_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hMN))
    rw [hem]
    simp only [sum_empty]
    positivity
end Nc3

namespace N28
open Finset Nc3
def db1 (P M:ℕ):Finset ℕ:=
  (Ico 1 P).filter (fun j=> M< min j (P-j))
theorem db2 (P M j:ℕ) (hj:j∈db1 P M):
    M< j ∧ j≤ P-1:=by
  obtain ⟨hI,hmin⟩:=mem_filter.mp hj
  have hlo:M< j:=(lt_min_iff.mp hmin).1
  have hjP:j< P:=(mem_Ico.mp hI).2
  exact ⟨hlo,by omega⟩
theorem db3 (P M j:ℕ) (hj:j∈db1 P M):
    M< P-j ∧ P-j≤ P-1:=by
  obtain ⟨hI,hmin⟩:=mem_filter.mp hj
  have hlo:M< P-j:=(lt_min_iff.mp hmin).2
  have hj1:1≤ j:=(mem_Ico.mp hI).1
  exact ⟨hlo,by omega⟩
theorem db4 (P M:ℕ) (hM:0< M):
    (∑j∈db1 P M,1/((min j (P-j):ℕ):ℝ)^2)≤2/(M:ℝ):=by
  classical
  let S:Finset ℕ:=db1 P M
  have hsub:S⊆Ioc M (P-1):=by
    intro j hj
    exact mem_Ioc.mpr (db2 P M j hj)
  have hleft:(∑j∈S,1/(j:ℝ)^2)≤1/(M:ℝ):=by
    exact (sum_le_sum_of_subset_of_nonneg hsub
      (fun j hj hn=> one_div_nonneg.mpr (sq_nonneg _))).trans (d2b6 M (P-1) hM)
  have hinj:Set.InjOn (fun j:ℕ=> P-j) (↑S):=by
    intro i hi j hj he
    have hiP:i< P:=(mem_Ico.mp (mem_filter.mp hi).1).2
    have hjP:j< P:=(mem_Ico.mp (mem_filter.mp hj).1).2
    change P-i=P-j at he
    omega
  have himage:S.image (fun j=> P-j)⊆Ioc M (P-1):=by
    intro k hk
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hk
    exact mem_Ioc.mpr (db3 P M j hj)
  have hright:(∑j∈S,1/((P-j:ℕ):ℝ)^2)≤1/(M:ℝ):=by
    calc
      _=∑k∈S.image (fun j=> P-j),1/(k:ℝ)^2:=by rw [sum_image hinj]
      _≤∑k∈Ioc M (P-1),1/(k:ℝ)^2:=sum_le_sum_of_subset_of_nonneg himage
        (fun k hk hn=> one_div_nonneg.mpr (sq_nonneg _))
      _≤1/(M:ℝ):=d2b6 M (P-1) hM
  have hpoint:∀j∈S,1/((min j (P-j):ℕ):ℝ)^2≤
      1/(j:ℝ)^2+1/((P-j:ℕ):ℝ)^2:=by
    intro j hj
    by_cases h:j≤ P-j
    · rw [min_eq_left h]
      exact le_add_of_nonneg_right (one_div_nonneg.mpr (sq_nonneg _))
    · rw [min_eq_right (le_of_not_ge h)]
      exact le_add_of_nonneg_left (one_div_nonneg.mpr (sq_nonneg _))
  calc
    _≤∑j∈S,(1/(j:ℝ)^2+1/((P-j:ℕ):ℝ)^2):=sum_le_sum hpoint
    _=(∑j∈S,1/(j:ℝ)^2)+(∑j∈S,1/((P-j:ℕ):ℝ)^2):=sum_add_distrib
    _≤2/(M:ℝ):=by
      have hid:2/(M:ℝ)=2*(1/(M:ℝ)):=by ring
      rw [hid]
      linarith
end N28

namespace N27
open Finset N2b N28 N7c
  N2c Ne4
def d8d (P:ℕ) (s:ZMod P):ℕ:=min s.val (P-s.val)
theorem db0 (P M:ℕ) [NeZero P] (hM:0< M):
    (∑s∈(univ:Finset (ZMod P)).filter (fun s=> M< d8d P s),
      1/(d8d P s:ℝ)^2)≤2/(M:ℝ):=by
  classical
  let f:ℕ→ℝ:=fun j=> if M< min j (P-j) then 1/((min j (P-j):ℕ):ℝ)^2 else 0
  have hP:1≤ P:=Nat.pos_of_ne_zero (NeZero.ne P)
  have hcast:(∑s∈(univ:Finset (ZMod P)).filter (fun s=> M< d8d P s),
      1/(d8d P s:ℝ)^2)=∑j∈range P,f j:=by
    rw [sum_filter,sum_zmod_range]
    apply sum_congr rfl
    intro j hj
    simp only [d8d,ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hj),f]
  have hzero:f 0=0:=by simp [f]
  have hremove:(∑j∈range P,f j)=∑j∈Ico 1 P,f j:=by
    have h:=sum_range_add_sum_Ico (f:=f) hP
    simpa only [sum_range_one,hzero,zero_add] using h.symm
  have hfiltered:(∑j∈Ico 1 P,f j)=
      ∑j∈db1 P M,1/((min j (P-j):ℕ):ℝ)^2:=by
    simp only [db1,sum_filter,f]
  rw [hcast,hremove,hfiltered]
  exact db4 P M hM
theorem d1b1 (P K W:ℕ) [NeZero P]
    (hK:K≤ P) (hW:W≤ P) (s:ZMod P) (hs:s≠0):
    ‖d1d8 ZMod.stdAddChar (d8f P K) s‖*
      ‖d1d8 ZMod.stdAddChar (d8f P W) s‖≤
        ((P:ℝ)^2/4)*(1/(d8d P s:ℝ)^2):=by
  have hj:0< s.val:=by
    by_contra h
    have hz:s.val=0:=Nat.eq_zero_of_not_pos h
    have he:=ZMod.natCast_zmod_val s
    rw [hz,Nat.cast_zero] at he
    exact hs he.symm
  have hjP:s.val< P:=ZMod.val_lt s
  have h1:=d93 P K s.val hK hj hjP
  have h2:=d93 P W s.val hW hj hjP
  simp only [ZMod.natCast_zmod_val] at h1 h2
  have hpos:0≤(P:ℝ)/(2*((min s.val (P-s.val):ℕ):ℝ)):=by positivity
  have hm:=mul_le_mul h1 h2 (norm_nonneg _) hpos
  calc
    _≤((P:ℝ)/(2*((min s.val (P-s.val):ℕ):ℝ)))*
        ((P:ℝ)/(2*((min s.val (P-s.val):ℕ):ℝ))):=hm
    _=((P:ℝ)^2/4)*(1/(d8d P s:ℝ)^2):=by dsimp [d8d];ring
theorem d1b2 (P K W M:ℕ) [NeZero P]
    (hK:K≤ P) (hW:W≤ P) (hM:0< M):
    (∑s∈(univ:Finset (ZMod P)).filter (fun s=> M< d8d P s),
      ‖d1d8 ZMod.stdAddChar (d8f P K) s‖*
        ‖d1d8 ZMod.stdAddChar (d8f P W) s‖)≤(P:ℝ)^2/(2*(M:ℝ)):=by
  classical
  calc
    _≤∑s∈(univ:Finset (ZMod P)).filter (fun s=> M< d8d P s),
        ((P:ℝ)^2/4)*(1/(d8d P s:ℝ)^2):=by
      apply sum_le_sum
      intro s hs
      have hs0:s≠0:=by
        intro hz
        have h:M< d8d P s:=(mem_filter.mp hs).2
        simp [hz,d8d] at h
      exact d1b1 P K W hK hW s hs0
    _=((P:ℝ)^2/4)*(∑s∈(univ:Finset (ZMod P)).filter (fun s=> M< d8d P s),
        1/(d8d P s:ℝ)^2):=by rw [mul_sum]
    _≤((P:ℝ)^2/4)*(2/(M:ℝ)):=mul_le_mul_of_nonneg_left
      (db0 P M hM) (by positivity)
    _=(P:ℝ)^2/(2*(M:ℝ)):=by ring
end N27

namespace N64
open Finset Filter N8c N91
open N90 N8f
open Ndf N27
theorem d199 (P k n:ℕ) [Fact P.Prime]
    (h77:Odd P) (hk0:0< k) (hkP:k< P) (hkOdd:Odd k)
    (s:ZMod (2*P)):
    (ZMod.stdAddChar:AddChar (ZMod (2*P)) ℂ)
      (s*((n:ZMod (2*P))*(k:ZMod (2*P))⁻¹))=
      (-1:ℂ)^(s.val*n)*(ZMod.stdAddChar:AddChar (ZMod P) ℂ)
        ((((s.val:ZMod P)*(n:ZMod P))*(((P+1)/2:ℕ):ZMod P))*(k:ZMod P)⁻¹):=by
  obtain ⟨v,hv0,hvlt,hvOdd,hvP,hv2P⟩:=d100 P k hk0 hkP hkOdd
  have hinv:(k:ZMod (2*P))⁻¹=(v:ZMod (2*P)):=
    ZMod.inv_eq_of_mul_eq_one (2*P) _ _ hv2P
  rw [hinv]
  have h:=d1b8 P k v (s.val*n) h77 hvOdd hvP
  simpa only [Nat.cast_mul,ZMod.natCast_zmod_val,mul_assoc] using h
theorem d19a (P n L U:ℕ) [Fact P.Prime]
    (h77:Odd P) (hUP:U< P) (s:ZMod (2*P)):
    ‖d2e4 ((Ioc L U).filter Odd)
      (fun k:ℕ=>(n:ZMod (2*P))*(k:ZMod (2*P))⁻¹) ZMod.stdAddChar s‖=
      ‖d21a (ZMod.stdAddChar:AddChar (ZMod P) ℂ)
        (((s.val:ZMod P)*(n:ZMod P))*(((P+1)/2:ℕ):ZMod P)) L U‖:=by
  classical
  have he:d2e4 ((Ioc L U).filter Odd)
      (fun k:ℕ=>(n:ZMod (2*P))*(k:ZMod (2*P))⁻¹) ZMod.stdAddChar s=
      (-1:ℂ)^(s.val*n)*d21a (ZMod.stdAddChar:AddChar (ZMod P) ℂ)
        (((s.val:ZMod P)*(n:ZMod P))*(((P+1)/2:ℕ):ZMod P)) L U:=by
    unfold d2e4 d21a
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    obtain ⟨hkI,hkOdd⟩:=mem_filter.mp hk
    have hk0:0< k:=lt_of_le_of_lt (Nat.zero_le L) (mem_Ioc.mp hkI).1
    exact d199 P k n h77 hk0 ((mem_Ioc.mp hkI).2.trans_lt hUP) hkOdd s
  rw [he,norm_mul,norm_pow]
  norm_num
theorem d1d7 (P n M:ℕ) [Fact P.Prime]
    (h77:Odd P) (hn0:0< n) (hnP:n< P) (hMP:M< P)
    (s:ZMod (2*P)) (hs:s≠0) (h33:d8d (2*P) s≤ M):
    ((s.val:ZMod P)*(n:ZMod P))*(((P+1)/2:ℕ):ZMod P)≠0:=by
  have hp:P.Prime:=Fact.out
  have hP0:0< P:=hp.pos
  have hs0:0< s.val:=ZMod.val_pos.mpr hs
  have hs2:s.val<2*P:=ZMod.val_lt s
  have hsP:s.val≠P:=by
    intro h
    have hD:d8d (2*P) s=P:=by dsimp [d8d];rw [h];omega
    rw [hD] at h33
    omega
  have hsC:(s.val:ZMod P)≠0:=by
    intro hz
    have hd:P∣s.val:=(ZMod.natCast_eq_zero_iff s.val P).mp hz
    obtain ⟨t,ht⟩:=hd
    have ht0:0< t:=by
      by_contra h
      have ht':t=0:=by omega
      rw [ht',Nat.mul_zero] at ht
      omega
    have ht2:t<2:=by
      by_contra h
      have hm:=Nat.mul_le_mul_left P (show 2≤ t by omega)
      nlinarith only [ht,hm,hs2]
    have ht1:t=1:=by omega
    rw [ht1,Nat.mul_one] at ht
    exact hsP ht
  have hnC:(n:ZMod P)≠0:=by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt hn0 hnP) ((ZMod.natCast_eq_zero_iff n P).mp hz)
  have hq0:0<(P+1)/2:=by have h:=hp.two_le;omega
  have hqP:(P+1)/2< P:=by have h:=hp.two_le;omega
  have hqC:(((P+1)/2:ℕ):ZMod P)≠0:=by
    intro hz
    exact (Nat.not_dvd_of_pos_of_lt hq0 hqP)
      ((ZMod.natCast_eq_zero_iff ((P+1)/2) P).mp hz)
  exact mul_ne_zero (mul_ne_zero hsC hnC) hqC
theorem d3a0:
    ∀ᶠP:ℕ in atTop,∀hP:P.Prime,letI:Fact P.Prime:=⟨hP⟩;Odd P→
      ∀K L U n M:ℕ,L≤ U→U≤2*K→U< P→0< n→n< P→M< P→
      Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((L/2:ℕ):ℝ)→
      ∀s:ZMod (2*P),s≠0→d8d (2*P) s≤ M→
      ‖d2e4 ((Ioc L U).filter Odd)
        (fun k:ℕ=>(n:ZMod (2*P))*(k:ZMod (2*P))⁻¹) ZMod.stdAddChar s‖≤
        6*(K:ℝ)*(Real.log (P:ℝ))^(-(1/4096:ℝ)):=by
  filter_upwards [d3a4] with P h
  intro hP
  letI:Fact P.Prime:=⟨hP⟩
  intro hOdd K L U n M hLU hUK hUP hn0 hnP hMP hmin s hs h33
  rw [d19a P n L U hOdd hUP s]
  have hchar:(ZMod.stdAddChar:AddChar (ZMod P) ℂ)≠1:=by
    intro he
    have hz:(1:ZMod P)=0:=ZMod.injective_stdAddChar (by rw [he];simp)
    exact one_ne_zero hz
  exact h hP hOdd K L U hLU hUK hUP hmin ZMod.stdAddChar hchar _
    (d1d7 P n M hOdd hn0 hnP hMP s hs h33)
end N64

namespace Ned
open Finset Ndf N67 N7c
variable {F A:Type*} [CommRing F] [Fintype F] [DecidableEq F]
theorem d2e5 (X:Finset A) (v:A→F)
    (ψ:AddChar F ℂ) (s:F):‖d2e4 X v ψ s‖≤(X.card:ℝ):=by
  calc
    _≤∑x∈X,‖ψ (s*v x)‖:=norm_sum_le _ _
    _=(X.card:ℝ):=by simp only [AddChar.norm_apply,sum_const,nsmul_eq_mul,mul_one]
theorem d387 (X:Finset A) (v:A→F) (E W:Finset F)
    (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive) (Low:Finset F)
    (hLow:Low⊆(univ:Finset F).erase 0) (B H:ℝ) (hB:0≤ B)
    (hS:∀s∈Low,‖d2e4 X v ψ (-s)‖≤ B)
    (h51:(∑s∈((univ:Finset F).erase 0)\Low,
      ‖d1d8 ψ E s‖*‖d1d8 ψ W s‖)≤ H):
    (Fintype.card F:ℝ)*d33c X v E W≤
      (X.card:ℝ)*(E.card:ℝ)*(W.card:ℝ)+
        B*(Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ))+(X.card:ℝ)*H:=by
  classical
  let U:Finset F:=(univ:Finset F).erase 0
  let f:F→ℂ:=fun s=> d1d8 ψ E s*d1d8 ψ W (-s)*d2e4 X v ψ (-s)
  have hf0:f 0=((X.card*E.card*W.card:ℕ):ℂ):=by
    simp only [f,d1d8,d2e4,neg_zero,zero_mul,
      AddChar.map_zero_eq_one,sum_const,nsmul_eq_mul,mul_one,Nat.cast_mul]
    ring
  have he:(Fintype.card F:ℂ)*d33a X v E W=f 0+∑s∈U,f s:=by
    calc
      _=∑s:F,f s:=(d33f X v E W ψ hψ).symm
      _=f 0+∑s∈U,f s:=(add_sum_erase _ f (mem_univ 0)).symm
  rw [hf0] at he
  have heR:=congrArg Complex.re he
  simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero,
    Complex.add_re,d33b] at heR
  push_cast at heR
  have hlow:‖∑s∈Low,f s‖≤ B*(Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ)):=by
    calc
      _≤∑s∈Low,‖f s‖:=norm_sum_le _ _
      _≤∑s∈Low,B*(‖d1d8 ψ E s‖*‖d1d8 ψ W s‖):=by
        apply sum_le_sum
        intro s hs
        simp only [f,norm_mul,d1db]
        have h:=mul_le_mul_of_nonneg_left (hS s hs)
          (mul_nonneg (norm_nonneg (d1d8 ψ E s)) (norm_nonneg (d1d8 ψ W s)))
        nlinarith
      _=B*(∑s∈Low,‖d1d8 ψ E s‖*‖d1d8 ψ W s‖):=by rw [mul_sum]
      _≤ B*(∑s:F,‖d1d8 ψ E s‖*‖d1d8 ψ W s‖):=by
        apply mul_le_mul_of_nonneg_left _ hB
        exact sum_le_sum_of_subset_of_nonneg (subset_univ Low)
          (fun s hs hn=> mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _≤ B*((Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ))):=
        mul_le_mul_of_nonneg_left (d153 ψ hψ E W) hB
      _=B*(Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ)):=by ring
  have hhigh:‖∑s∈U\Low,f s‖≤(X.card:ℝ)*H:=by
    calc
      _≤∑s∈U\Low,‖f s‖:=norm_sum_le _ _
      _≤∑s∈U\Low,(X.card:ℝ)*(‖d1d8 ψ E s‖*‖d1d8 ψ W s‖):=by
        apply sum_le_sum
        intro s hs
        simp only [f,norm_mul,d1db]
        have h:=mul_le_mul_of_nonneg_left (d2e5 X v ψ (-s))
          (mul_nonneg (norm_nonneg (d1d8 ψ E s)) (norm_nonneg (d1d8 ψ W s)))
        nlinarith
      _=(X.card:ℝ)*(∑s∈U\Low,‖d1d8 ψ E s‖*‖d1d8 ψ W s‖):=by rw [mul_sum]
      _≤(X.card:ℝ)*H:=mul_le_mul_of_nonneg_left h51 (Nat.cast_nonneg _)
  have hrest:(∑s∈U,f s).re≤
      B*(Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ))+(X.card:ℝ)*H:=by
    rw [←sum_sdiff hLow,Complex.add_re]
    have h1:(∑s∈U\Low,f s).re≤(X.card:ℝ)*H:=(Complex.re_le_norm _).trans hhigh
    have h2:(∑s∈Low,f s).re≤ B*(Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ)):=
      (Complex.re_le_norm _).trans hlow
    linarith
  linarith
end Ned

namespace Nee
open Finset Ned Ndf Ne0
  N7c
variable {F A:Type*} [CommRing F] [Fintype F] [DecidableEq F]
theorem d386 (X:Finset A) (v:A→F) (I E W:Finset F)
    (hW:W.Nonempty) (hcover:∀i∈I,∀w∈W,i+w∈E)
    (ψ:AddChar F ℂ) (hψ:ψ.IsPrimitive) (Low:Finset F)
    (hLow:Low⊆(univ:Finset F).erase 0) (B H:ℝ) (hB:0≤ B)
    (hS:∀s∈Low,‖d2e4 X v ψ (-s)‖≤ B)
    (h51:(∑s∈((univ:Finset F).erase 0)\Low,
      ‖d1d8 ψ E s‖*‖d1d8 ψ W s‖)≤ H):
    ((X.filter (fun x=> v x∈I)).card:ℝ)≤
      (X.card:ℝ)*(E.card:ℝ)/(Fintype.card F:ℝ)+
        B*Real.sqrt ((E.card:ℝ)*(W.card:ℝ))/(W.card:ℝ)+
          (X.card:ℝ)*H/((Fintype.card F:ℝ)*(W.card:ℝ)):=by
  have hQ:0<(Fintype.card F:ℝ):=by exact_mod_cast Fintype.card_pos
  have hWR:0<(W.card:ℝ):=by exact_mod_cast card_pos.mpr hW
  have hm:=d267 X v I E W hcover
  have hs:=d387 X v E W ψ hψ Low hLow B H hB hS h51
  apply (mul_le_mul_iff_of_pos_left (mul_pos hQ hWR)).mp
  calc
    ((Fintype.card F:ℝ)*(W.card:ℝ))*((X.filter (fun x=> v x∈I)).card:ℝ)=
        (Fintype.card F:ℝ)*((W.card:ℝ)*((X.filter (fun x=> v x∈I)).card:ℝ)):=by ring
    _≤(Fintype.card F:ℝ)*d33c X v E W:=mul_le_mul_of_nonneg_left hm hQ.le
    _≤(X.card:ℝ)*(E.card:ℝ)*(W.card:ℝ)+
        B*(Fintype.card F:ℝ)*Real.sqrt ((E.card:ℝ)*(W.card:ℝ))+(X.card:ℝ)*H:=hs
    _=((Fintype.card F:ℝ)*(W.card:ℝ))*
        ((X.card:ℝ)*(E.card:ℝ)/(Fintype.card F:ℝ)+
          B*Real.sqrt ((E.card:ℝ)*(W.card:ℝ))/(W.card:ℝ)+
            (X.card:ℝ)*H/((Fintype.card F:ℝ)*(W.card:ℝ))):=by
      field_simp [ne_of_gt hQ,ne_of_gt hWR]
      <;> ring
end Nee

namespace N2e
open Finset Nee N27
  N2c Ndf N7c
def d1d4 (P M:ℕ) [NeZero P]:Finset (ZMod P):=
  (univ.erase 0).filter (fun s=> d8d P s≤ M)
theorem d1d5 (P M:ℕ) [NeZero P]:
    d1d4 P M⊆(univ:Finset (ZMod P)).erase 0:=filter_subset _ _
theorem d19c (P E W M:ℕ) [NeZero P] (hE:E≤ P) (hW:W≤ P) (hM:0< M):
    (∑s∈((univ:Finset (ZMod P)).erase 0)\d1d4 P M,
      ‖d1d8 ZMod.stdAddChar (d8f P E) s‖*
        ‖d1d8 ZMod.stdAddChar (d8f P W) s‖)≤(P:ℝ)^2/(2*(M:ℝ)):=by
  classical
  have hsub:((univ:Finset (ZMod P)).erase 0)\d1d4 P M⊆
      (univ:Finset (ZMod P)).filter (fun s=> M< d8d P s):=by
    intro s hs
    obtain ⟨hsU,hsLow⟩:=mem_sdiff.mp hs
    have hd:¬d8d P s≤ M:=by
      intro h
      exact hsLow (mem_filter.mpr ⟨hsU,h⟩)
    exact mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hd⟩
  exact (sum_le_sum_of_subset_of_nonneg hsub
    (fun s hs hn=> mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans
      (d1b2 P E W M hE hW hM)
variable {A:Type*}
theorem d9e (P:ℕ) [NeZero P] (X:Finset A) (v:A→ZMod P)
    (K W M:ℕ) (hW:0< W) (hKWP:K+W≤ P) (hM:0< M) (B:ℝ) (hB:0≤ B)
    (hS:∀s:ZMod P,s≠0→d8d P s≤ M→
      ‖d2e4 X v ZMod.stdAddChar (-s)‖≤ B):
    ((X.filter (fun x=> v x∈d8f P K)).card:ℝ)≤
      (X.card:ℝ)*((K:ℝ)+(W:ℝ))/(P:ℝ)+
        B*Real.sqrt ((P:ℝ)*(W:ℝ))/(W:ℝ)+
          (X.card:ℝ)*(P:ℝ)/(2*(M:ℝ)*(W:ℝ)):=by
  classical
  have hWP:W≤ P:=by omega
  have hs:=d386 X v (d8f P K) (d8f P (K+W))
    (d8f P W) (d99 P W hW)
    (fun i hi w hw=> d90 P K W i w hi hw)
    ZMod.stdAddChar (ZMod.isPrimitive_stdAddChar P) (d1d4 P M)
    (d1d5 P M) B ((P:ℝ)^2/(2*(M:ℝ))) hB
    (fun s hs=> hS s (mem_erase.mp (mem_filter.mp hs).1).1 (mem_filter.mp hs).2)
    (d19c P (K+W) W M hKWP hWP hM)
  rw [d91 P (K+W) hKWP,d91 P W hWP,ZMod.card] at hs
  simp only [Nat.cast_add] at hs
  have hWR:0<(W:ℝ):=by exact_mod_cast hW
  have hP:0<(P:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  have hMR:0<(M:ℝ):=by exact_mod_cast hM
  have hKW:((K:ℝ)+(W:ℝ))≤(P:ℝ):=by exact_mod_cast hKWP
  have hroot:Real.sqrt (((K:ℝ)+(W:ℝ))*(W:ℝ))≤ Real.sqrt ((P:ℝ)*(W:ℝ)):=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hKW hWR.le)
  have herr:B*Real.sqrt (((K:ℝ)+(W:ℝ))*(W:ℝ))/(W:ℝ)≤
      B*Real.sqrt ((P:ℝ)*(W:ℝ))/(W:ℝ):=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hroot hB) hWR.le
  have htail:(X.card:ℝ)*((P:ℝ)^2/(2*(M:ℝ)))/((P:ℝ)*(W:ℝ))=
      (X.card:ℝ)*(P:ℝ)/(2*(M:ℝ)*(W:ℝ)):=by
    field_simp [ne_of_gt hP,ne_of_gt hWR,ne_of_gt hMR]
    <;> ring
  rw [htail] at hs
  exact hs.trans (add_le_add (add_le_add (le_refl _) herr) (le_refl _))
end N2e

namespace N2d
open Finset N2e N26
  N2c N27 Ndf
theorem d9d {A:Type*} (P:ℕ) [NeZero P]
    (X:Finset A) (v:A→ZMod P) (K W M:ℕ)
    (hW:0< W) (hWK:W≤ K) (hKWP:K+W≤ P) (hM:0< M) (B:ℝ) (hB:0≤ B)
    (hS:∀s:ZMod P,s≠0→d8d P s≤ M→
      ‖d2e4 X v ZMod.stdAddChar (-s)‖≤ B):
    |((X.filter (fun x=> v x∈d8f P K)).card:ℝ)-
      (X.card:ℝ)*(K:ℝ)/(P:ℝ)|≤
        (X.card:ℝ)*(W:ℝ)/(P:ℝ)+B*Real.sqrt ((P:ℝ)*(W:ℝ))/(W:ℝ)+
          (X.card:ℝ)*(P:ℝ)/(2*(M:ℝ)*(W:ℝ)):=by
  have hKP:K≤ P:=by omega
  have hcomp:(P-K)+W≤ P:=by omega
  have ha4:=d9e P X v K W M hW hKWP hM B hB hS
  have h95:∀s:ZMod P,s≠0→d8d P s≤ M→
      ‖d2e4 X (fun x=> v x-(K:ZMod P)) ZMod.stdAddChar (-s)‖≤ B:=by
    intro s hs hd
    rw [d2e6]
    exact hS s hs hd
  have h6c:=d9e P X (fun x=> v x-(K:ZMod P))
    (P-K) W M hW hcomp hM B hB h95
  have h2b:=d62 P K hKP X v
  have hP:(P:ℝ)≠0:=by exact_mod_cast NeZero.ne P
  rw [Nat.cast_sub hKP] at h6c
  have h1:(X.card:ℝ)*((K:ℝ)+(W:ℝ))/(P:ℝ)=
      (X.card:ℝ)*(K:ℝ)/(P:ℝ)+(X.card:ℝ)*(W:ℝ)/(P:ℝ):=by ring
  have h2:(X.card:ℝ)*((P:ℝ)-(K:ℝ)+(W:ℝ))/(P:ℝ)=
      (X.card:ℝ)-(X.card:ℝ)*(K:ℝ)/(P:ℝ)+(X.card:ℝ)*(W:ℝ)/(P:ℝ):=by
    field_simp [hP]
    <;> ring
  rw [h1] at ha4
  rw [h2] at h6c
  apply abs_le.mpr
  constructor <;> linarith
end N2d

namespace N68
theorem d1a6 (P D:ℕ) (hD:2≤ D) (hDP:D≤ P):
    0< P/D ∧ D*(P/D)≤ P ∧ P≤2*D*(P/D) ∧ 2*(P/D)≤ P:=by
  have h35:0< D:=lt_of_lt_of_le (by decide:0<2) hD
  have hq:0< P/D:=Nat.div_pos hDP h35
  have hlo:D*(P/D)≤ P:=by simpa only [Nat.mul_comm] using Nat.div_mul_le_self P D
  have hrem:=Nat.div_add_mod P D
  have hmod:=Nat.mod_lt P h35
  have hDq:D≤ D*(P/D):=by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left D (show 1≤ P/D from hq)
  have hup:P≤2*D*(P/D):=by nlinarith
  have htwo:2*(P/D)≤ D*(P/D):=Nat.mul_le_mul_right (P/D) hD
  exact ⟨hq,hlo,hup,htwo.trans hlo⟩
theorem d341 (P D W N B:ℝ) (hP:0< P) (hD:0< D) (hW:0< W)
    (hN:0≤ N) (hB:0≤ B) (hlower:D*W≤ P) (hupper:P≤2*D*W):
    N*W/P+B*Real.sqrt (P*W)/W+N*P/(2*D^2*W)≤2*N/D+2*B*Real.sqrt D:=by
  have h1:W/P≤1/D:=(div_le_div_iff₀ hP hD).mpr (by nlinarith)
  have h2:P/(2*D^2*W)≤1/D:=by
    apply (div_le_div_iff₀ (by positivity:0<2*D^2*W) hD).mpr
    have h:=mul_le_mul_of_nonneg_right hupper hD.le
    nlinarith
  have hsqrt:Real.sqrt (P*W)≤2*Real.sqrt D*W:=by
    have hs4:Real.sqrt (4:ℝ)=2:=by
      rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq_eq_abs,
        abs_of_pos (by norm_num:(0:ℝ)<2)]
    have hmul:=mul_le_mul_of_nonneg_right hupper hW.le
    have hnonneg:0≤ D*W^2:=mul_nonneg hD.le (sq_nonneg W)
    have hpw:P*W≤(4*D)*W^2:=by nlinarith
    calc
      _≤ Real.sqrt ((4*D)*W^2):=Real.sqrt_le_sqrt hpw
      _=2*Real.sqrt D*W:=by
        rw [Real.sqrt_mul (by positivity:0≤4*D),Real.sqrt_mul (by norm_num:(0:ℝ)≤4),
          Real.sqrt_sq_eq_abs,abs_of_pos hW,hs4]
  have hroot:Real.sqrt (P*W)/W≤2*Real.sqrt D:=(div_le_iff₀ hW).mpr hsqrt
  have hn1:=mul_le_mul_of_nonneg_left h1 hN
  have hn2:=mul_le_mul_of_nonneg_left h2 hN
  have hb:=mul_le_mul_of_nonneg_left hroot hB
  have he1:N*W/P=N*(W/P):=by ring
  have he2:N*P/(2*D^2*W)=N*(P/(2*D^2*W)):=by ring
  have heb:B*Real.sqrt (P*W)/W=B*(Real.sqrt (P*W)/W):=by ring
  rw [he1,he2,heb]
  calc
    _≤ N*(1/D)+B*(2*Real.sqrt D)+N*(1/D):=by linarith
    _=2*N/D+2*B*Real.sqrt D:=by ring
end N68

namespace N29
open Finset N2d N68
  N27 N2c Ndf
theorem d9b {A:Type*} (P D:ℕ) [NeZero P]
    (hD:2≤ D) (hDP:D≤ P) (X:Finset A) (v:A→ZMod P) (B:ℝ) (hB:0≤ B)
    (hS:∀s:ZMod P,s≠0→d8d P s≤ D^2→
      ‖d2e4 X v ZMod.stdAddChar (-s)‖≤ B):
    |((X.filter (fun x=> v x∈d8f P (P/2))).card:ℝ)-
      (X.card:ℝ)*((P/2:ℕ):ℝ)/(P:ℝ)|≤
        2*(X.card:ℝ)/(D:ℝ)+2*B*Real.sqrt (D:ℝ):=by
  obtain ⟨hW,hlo,hup,htwo⟩:=d1a6 P D hD hDP
  have hWK:P/D≤ P/2:=(Nat.le_div_iff_mul_le (by decide:0<2)).mpr (by simpa only [Nat.mul_comm] using htwo)
  have hKW:P/2+P/D≤ P:=by
    have h:=Nat.div_mul_le_self P 2
    omega
  have h35:0< D:=lt_of_lt_of_le (by decide:0<2) hD
  have hdisc:=d9d P X v (P/2) (P/D) (D^2)
    hW hWK hKW (pow_pos h35 2) B hB hS
  apply hdisc.trans
  rw [Nat.cast_pow]
  exact d341 (P:ℝ) (D:ℝ) ((P/D:ℕ):ℝ) (X.card:ℝ) B
    (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)) (by exact_mod_cast h35)
    (by exact_mod_cast hW) (Nat.cast_nonneg _) hB (by exact_mod_cast hlo) (by exact_mod_cast hup)
end N29

namespace N39
open Finset N4c Nf3 N29
open N26 N2c Ndf
open N27
theorem d3b7 (P:ℕ) (hP:0< P) (x:ZMod (2*P))
    (hx0:0< x.val) (hxP:x.val≠P):
    (wave (d1a4 P) x).re=
      2*(if x∈d8f (2*P) P then (1:ℝ) else 0)-1:=by
  letI:NeZero (2*P):=⟨by omega⟩
  have hm:x∈d8f (2*P) P↔x.val< P:=
    d98 (2*P) P (by omega) x
  by_cases h:x.val< P
  · rw [d3b3 P hP x hx0 h,if_pos (hm.mpr h)]
    norm_num
  · have hp:P< x.val:=by omega
    rw [d3b2 P hP x hp,if_neg (fun h'=> h (hm.mp h'))]
    norm_num
theorem d3b9 {A:Type*} (P:ℕ) (hP:0< P)
    (X:Finset A) (v:A→ZMod (2*P))
    (h0:∀x∈X,0<(v x).val) (hMid:∀x∈X,(v x).val≠P):
    (∑x∈X,(wave (d1a4 P) (v x)).re)=
      2*((X.filter (fun x=> v x∈d8f (2*P) P)).card:ℝ)-(X.card:ℝ):=by
  classical
  have hc:((X.filter (fun x=> v x∈d8f (2*P) P)).card:ℝ)=
      ∑x∈X,if v x∈d8f (2*P) P then (1:ℝ) else 0:=by
    simp only [card_eq_sum_ones,sum_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  calc
    _=∑x∈X,(2*(if v x∈d8f (2*P) P then (1:ℝ) else 0)-1):=
      sum_congr rfl (fun x hx=> d3b7 P hP (v x) (h0 x hx) (hMid x hx))
    _=_:=by
      rw [hc]
      simp only [sum_sub_distrib,←mul_sum,sum_const,nsmul_eq_mul,mul_one]
theorem d3b8 {A:Type*} (P D:ℕ) [NeZero (2*P)] (hP:0< P)
    (hD:2≤ D) (hDP:D≤2*P) (X:Finset A) (v:A→ZMod (2*P))
    (h0:∀x∈X,0<(v x).val) (hMid:∀x∈X,(v x).val≠P)
    (B:ℝ) (hB:0≤ B)
    (hS:∀s:ZMod (2*P),s≠0→d8d (2*P) s≤ D^2→
      ‖d2e4 X v ZMod.stdAddChar (-s)‖≤ B):
    |∑x∈X,(wave (d1a4 P) (v x)).re|≤
      4*(X.card:ℝ)/(D:ℝ)+4*B*Real.sqrt (D:ℝ):=by
  letI:NeZero (2*P):=⟨by omega⟩
  have hdisc:=d9b (2*P) D hD hDP X v B hB hS
  have h4e:(2*P)/2=P:=by omega
  have hPR:(P:ℝ)≠0:=by exact_mod_cast (Nat.ne_zero_of_lt hP)
  rw [h4e] at hdisc
  rw [d3b9 P hP X v h0 hMid]
  have he:2*((X.filter (fun x=> v x∈d8f (2*P) P)).card:ℝ)-(X.card:ℝ)=
      2*(((X.filter (fun x=> v x∈d8f (2*P) P)).card:ℝ)-
        (X.card:ℝ)*(P:ℝ)/((2*P:ℕ):ℝ)):=by
    push_cast
    field_simp [hPR] <;> ring
  rw [he,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2)]
  calc
    _≤2*(2*(X.card:ℝ)/(D:ℝ)+2*B*Real.sqrt (D:ℝ)):=
      mul_le_mul_of_nonneg_left hdisc (by norm_num)
    _=_:=by ring
end N39

namespace N61
open N91
theorem d197 (P k n:ℕ) [Fact P.Prime]
    (hk0:0< k) (hkP:k< P) (hkOdd:Odd k) (hn0:0< n) (hnP:n< P):
    0<((n:ZMod (2*P))*(k:ZMod (2*P))⁻¹).val ∧
      ((n:ZMod (2*P))*(k:ZMod (2*P))⁻¹).val≠P:=by
  have hp:P.Prime:=Fact.out
  have hP0:0< P:=hp.pos
  obtain ⟨v,hv0,hvlt,hvOdd,hvP,hv2P⟩:=d100 P k hk0 hkP hkOdd
  have hinv:(k:ZMod (2*P))⁻¹=(v:ZMod (2*P)):=
    ZMod.inv_eq_of_mul_eq_one (2*P) _ _ hv2P
  let x:ZMod (2*P):=(n:ZMod (2*P))*(k:ZMod (2*P))⁻¹
  have hkx:(k:ZMod (2*P))*x=(n:ZMod (2*P)):=by
    dsimp [x]
    rw [hinv]
    calc
      _=(n:ZMod (2*P))*((k:ZMod (2*P))*(v:ZMod (2*P))):=by ring
      _=n:=by rw [hv2P,mul_one]
  have hnCast:(n:ZMod (2*P))≠0:=by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hn0 (show n<2*P by omega))
      ((ZMod.natCast_eq_zero_iff n (2*P)).mp h)
  have hx:x≠0:=by intro h;rw [h,mul_zero] at hkx;exact hnCast hkx.symm
  refine ⟨ZMod.val_pos.mpr hx,?_⟩
  intro hval
  have hxP:x=(P:ZMod (2*P)):=by
    rw [←ZMod.natCast_zmod_val x,hval]
  obtain ⟨r,hr⟩:=hkOdd
  have hNat:k*P=P+r*(2*P):=by rw [hr];ring
  have hkPcast:(k:ZMod (2*P))*(P:ZMod (2*P))=(P:ZMod (2*P)):=by
    rw [←Nat.cast_mul,hNat,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,add_zero]
  rw [hxP,hkPcast] at hkx
  have h:=congrArg ZMod.val hkx
  simp only [ZMod.val_natCast,Nat.mod_eq_of_lt (show P<2*P by omega),
    Nat.mod_eq_of_lt (show n<2*P by omega)] at h
  omega
end N61

namespace Ncc
open Finset
theorem d2d3 (k N t:ℕ) [NeZero k]
    (b u:ZMod k) (hu:b*u=1) (ht:t< k):
    ∀n∈(Ioc N t).filter Odd,u*(n:ZMod k)≠0:=by
  intro n hn hz
  have hnI:n∈Ioc N t:=(mem_filter.mp hn).1
  have hn0:0< n:=lt_of_le_of_lt (Nat.zero_le N) (mem_Ioc.mp hnI).1
  have hnk:n< k:=(mem_Ioc.mp hnI).2.trans_lt ht
  have he:(n:ZMod k)=0:=by
    calc
      _=b*(u*(n:ZMod k)):=by rw [←mul_assoc,hu,one_mul]
      _=0:=by rw [hz,mul_zero]
  exact (Nat.not_dvd_of_pos_of_lt hn0 hnk) ((ZMod.natCast_eq_zero_iff n k).mp he)
theorem d2d2 (k N t:ℕ) [NeZero k]
    (b u:ZMod k) (hu:b*u=1) (ht:t< k):
    Set.InjOn (fun n:ℕ=> u*(n:ZMod k)) ((Ioc N t).filter Odd):=by
  intro m hm n hn he
  have hmK:m< k:=((mem_Ioc.mp (mem_filter.mp hm).1).2).trans_lt ht
  have hnK:n< k:=((mem_Ioc.mp (mem_filter.mp hn).1).2).trans_lt ht
  have hmn:(m:ZMod k)=(n:ZMod k):=by
    have h:=congrArg (fun x:ZMod k=> b*x) he
    simpa only [←mul_assoc,hu,one_mul] using h
  have h:=congrArg ZMod.val hmn
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hmK,Nat.mod_eq_of_lt hnK] using h
theorem d223 (N t:ℕ):
    ((Ioc N t).filter Odd).card≤ t-N:=by
  exact (card_filter_le _ _).trans (by simp only [Nat.card_Ioc];exact le_rfl)
theorem d224 (N t:ℕ):
    ((Ioc N t).filter Odd).card≤ t:=
  (d223 N t).trans (Nat.sub_le t N)
end Ncc

namespace N66
open Finset Filter N64 N39 N61
open Ncc N4c N27
theorem d3a1:
    ∀ᶠP:ℕ in atTop,∀hP:P.Prime,letI:Fact P.Prime:=⟨hP⟩;Odd P→
      ∀K L U n D:ℕ,K≤ L→L≤ U→U≤2*K→U< P→0< n→n< P→2≤ D→D^2< P→
      Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((L/2:ℕ):ℝ)→
      |∑k∈(Ioc L U).filter Odd,
        (wave (d1a4 P) ((n:ZMod (2*P))*(k:ZMod (2*P))⁻¹)).re|≤
        4*(K:ℝ)/(D:ℝ)+24*(K:ℝ)*
          (Real.log (P:ℝ))^(-(1/4096:ℝ))*Real.sqrt (D:ℝ):=by
  filter_upwards [d3a0] with P h
  intro hP
  letI:Fact P.Prime:=⟨hP⟩
  intro hOdd K L U n D hKL hLU hUK hUP hn0 hnP hD hDP hmin
  have hP0:0< P:=hP.pos
  let v:ℕ→ZMod (2*P):=fun k=>(n:ZMod (2*P))*(k:ZMod (2*P))⁻¹
  have h3c:∀k∈(Ioc L U).filter Odd,0<(v k).val ∧ (v k).val≠P:=by
    intro k hk
    obtain ⟨hkI,hkOdd⟩:=mem_filter.mp hk
    exact d197 P k n
      (lt_of_le_of_lt (Nat.zero_le L) (mem_Ioc.mp hkI).1)
      ((mem_Ioc.mp hkI).2.trans_lt hUP) hkOdd hn0 hnP
  have hD2P:D≤2*P:=by nlinarith only [hD,hDP]
  have h19:=d3b8 P D hP0 hD hD2P ((Ioc L U).filter Odd) v
    (fun k hk=>(h3c k hk).1) (fun k hk=>(h3c k hk).2)
    (6*(K:ℝ)*(Real.log (P:ℝ))^(-(1/4096:ℝ)))
    (by positivity) (by
      intro s hs h33
      have hneg:d8d (2*P) (-s)=d8d (2*P) s:=by
        by_cases hz:s=0
        · simp only [hz,neg_zero]
        · letI:NeZero s:=⟨hz⟩
          have hv:=ZMod.val_lt s
          unfold d8d
          rw [ZMod.val_neg_of_ne_zero s,Nat.sub_sub_self hv.le,min_comm]
      exact h hP hOdd K L U n (D^2) hLU hUK hUP hn0 hnP hDP hmin
        (-s) (neg_ne_zero.mpr hs) (by rwa [hneg]))
  have hcard:((Ioc L U).filter Odd).card≤ K:=
    (d223 L U).trans (by omega)
  have hcR:4*(((Ioc L U).filter Odd).card:ℝ)/(D:ℝ)≤4*(K:ℝ)/(D:ℝ):=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)) (Nat.cast_nonneg D)
  dsimp [v] at h19
  linarith only [h19,hcR]
end N66

namespace N63
open Finset N60
theorem d198 (P n R N:ℕ) (hn0:0< n) (hnR:n≤ R)
    (hUP:R+N< P) (f:ℕ→ℝ) (E:ℝ) (hE:0≤ E)
    (h7d:∀m≤ N,|∑k∈(Ioc R (R+m)).filter Odd,f k|≤(R:ℝ)*E):
    |∑k∈(Ioc R (R+N)).filter Odd,d194 P n k*f k|≤
      (6/(Real.pi*(n:ℝ)))*E:=by
  have h:=d196 P n R N hn0 hnR hUP f ((R:ℝ)*E)
    (mul_nonneg (Nat.cast_nonneg R) hE) h7d
  have hn:0<(n:ℝ):=by exact_mod_cast hn0
  have hR1:0<((R+1:ℕ):ℝ):=by positivity
  have h47:(R:ℝ)/((R+1:ℕ):ℝ)≤1:=(div_le_one hR1).mpr (by exact_mod_cast Nat.le_succ R)
  calc
    _≤(6/(Real.pi*(n:ℝ)*((R+1:ℕ):ℝ)))*((R:ℝ)*E):=h
    _=((6/(Real.pi*(n:ℝ)))*E)*((R:ℝ)/((R+1:ℕ):ℝ)):=by
      field_simp [Real.pi_ne_zero,ne_of_gt hn,ne_of_gt hR1] <;> ring
    _≤((6/(Real.pi*(n:ℝ)))*E)*1:=mul_le_mul_of_nonneg_left h47 (by positivity)
    _=_:=mul_one _
end N63

namespace N33
open Finset
theorem d360 {G:Type*} [AddCommMonoid G]
    (q:ℕ→ℕ) (hq:Monotone q) (J:ℕ) (f:ℕ→G):
    (∑i∈range J,∑k∈Ioc (q i) (q (i+1)),f k)=
      ∑k∈Ioc (q 0) (q J),f k:=by
  induction J with
  | zero=> simp only [sum_range_zero,Ioc_self,sum_empty]
  | succ J ih=>
    rw [sum_range_succ,ih]
    exact sum_Ioc_consecutive f (hq (Nat.zero_le J)) (hq (Nat.le_succ J))
theorem d36d {G:Type*} [AddCommMonoid G]
    (b U J:ℕ) (hbU:b≤ U) (hCap:U≤ b*2^J) (f:ℕ→G):
    (∑k∈Ioc b U,f k)=
      ∑i∈range J,∑k∈Ioc (min (b*2^i) U) (min (b*2^(i+1)) U),f k:=by
  have hq:Monotone (fun i:ℕ=> min (b*2^i) U):=by
    intro i j hij
    exact min_le_min (Nat.mul_le_mul_left b (pow_le_pow_right₀ (by decide:1≤(2:ℕ)) hij)) le_rfl
  have h:=d360 (fun i:ℕ=> min (b*2^i) U) hq J f
  simpa only [pow_zero,Nat.mul_one,min_eq_left hbU,min_eq_right hCap] using h.symm
end N33

namespace N74
open Finset Filter N66 N63 N60
open N33 N4c
theorem d3a2:
    ∀ᶠP:ℕ in atTop,∀hp:P.Prime,letI:Fact P.Prime:=⟨hp⟩;Odd P→
      ∀H U J n D:ℕ,H≤ U→U< P→U≤ H*2^J→0< n→n≤ H→2≤ D→D^2< P→
      Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((H/2:ℕ):ℝ)→
      |∑k∈(Ioc H U).filter Odd,d194 P n k*
        (wave (d1a4 P) ((n:ZMod (2*P))*(k:ZMod (2*P))⁻¹)).re|≤
        (J:ℝ)*(6/(Real.pi*(n:ℝ)))*
          (4/(D:ℝ)+24*(Real.log (P:ℝ))^(-(1/4096:ℝ))*Real.sqrt (D:ℝ)):=by
  filter_upwards [d3a1] with P h
  intro hp
  letI:Fact P.Prime:=⟨hp⟩
  intro hOdd H U J n D hHU hUP hCap hn0 hnH hD hDP hmin
  let E:ℝ:=4/(D:ℝ)+24*(Real.log (P:ℝ))^(-(1/4096:ℝ))*Real.sqrt (D:ℝ)
  let f:ℕ→ℝ:=fun k=>(wave (d1a4 P) ((n:ZMod (2*P))*(k:ZMod (2*P))⁻¹)).re
  let g:ℕ→ℝ:=fun k=> if Odd k then d194 P n k*f k else 0
  have hE:0≤ E:=by
    apply add_nonneg (by positivity)
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (Real.log_natCast_nonneg P) _)) (Real.sqrt_nonneg _)
  have h78:=d36d H U J hHU hCap g
  have h3a:∀i∈range J,
      |∑k∈Ioc (min (H*2^i) U) (min (H*2^(i+1)) U),g k|≤(6/(Real.pi*(n:ℝ)))*E:=by
    intro i hi
    let R:ℕ:=H*2^i
    have hRH:H≤ R:=by
      have hPow:1≤(2:ℕ)^i:=one_le_pow₀ (by decide)
      exact (show H=H*1 by omega).trans_le (Nat.mul_le_mul_left H hPow)
    have h34:H*2^(i+1)=2*R:=by dsimp [R];rw [pow_succ];ring
    rw [h34]
    change |∑k∈Ioc (min R U) (min (2*R) U),g k|≤ _
    by_cases hRU:R< U
    · let V:ℕ:=min (2*R) U
      have hRV:R≤ V:=le_min (by omega) hRU.le
      have hVP:V< P:=(min_le_right _ _).trans_lt hUP
      have hLen:R+(V-R)=V:=by omega
      have h50:=d198 P n R (V-R) hn0 (hnH.trans hRH)
        (by rwa [hLen]) f E hE (by
          intro m hm
          have htV:R+m≤ V:=by omega
          have htP:R+m< P:=htV.trans_lt hVP
          have htR:R+m≤2*R:=htV.trans (min_le_left _ _)
          have h4e:H/2≤ R/2:=Nat.div_le_div_right hRH
          have hminR:Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((R/2:ℕ):ℝ):=
            hmin.trans (by exact_mod_cast h4e)
          have ha5:=h hp hOdd R R (R+m) n D le_rfl (by omega) htR htP
            hn0 ((hnH.trans hHU).trans_lt hUP) hD hDP hminR
          change |∑k∈(Ioc R (R+m)).filter Odd,f k|≤(R:ℝ)*E
          dsimp [E,f]
          convert ha5 using 1 <;> ring)
      simpa only [min_eq_left hRU.le,hLen,sum_filter,g,V] using h50
    · have h1:min R U=U:=min_eq_right (le_of_not_gt hRU)
      have h2:min (2*R) U=U:=min_eq_right (by omega)
      rw [h1,h2,Ioc_self,sum_empty,abs_zero]
      positivity
  calc
    _=|∑i∈range J,∑k∈Ioc (min (H*2^i) U) (min (H*2^(i+1)) U),g k|:=by
      rw [←h78]
      simp only [g,f,sum_filter]
    _≤∑i∈range J,|∑k∈Ioc (min (H*2^i) U) (min (H*2^(i+1)) U),g k|:=abs_sum_le_sum_abs _ _
    _≤∑i∈range J,(6/(Real.pi*(n:ℝ)))*E:=sum_le_sum h3a
    _=_:=by simp only [sum_const,card_range,nsmul_eq_mul,E];ring
end N74

namespace N75
open Finset Filter N74 N62 N7e
open N47 N60
theorem d3a3:
    ∀ᶠP:ℕ in atTop,∀hp:P.Prime,letI:Fact P.Prime:=⟨hp⟩;Odd P→
      ∀K U J H D:ℕ,K≤ U→U< P→U≤ K*2^J→H≤ K→2≤ D→D^2< P→
      Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((K/2:ℕ):ℝ)→
      |d3be P H ((Ioc K U).filter Odd)|≤
        ((6/Real.pi)*(J:ℝ)*
          (4/(D:ℝ)+24*(Real.log (P:ℝ))^(-(1/4096:ℝ))*Real.sqrt (D:ℝ)))*
            (1+Real.log (H:ℝ)):=by
  filter_upwards [d3a2] with P h
  intro hp
  letI:Fact P.Prime:=⟨hp⟩
  intro hOdd K U J H D hKU hUP hCap hHK hD hDP hmin
  let E:ℝ:=4/(D:ℝ)+24*(Real.log (P:ℝ))^(-(1/4096:ℝ))*Real.sqrt (D:ℝ)
  have hE:0≤ E:=by
    apply add_nonneg (by positivity)
    exact mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (Real.log_natCast_nonneg P) _)) (Real.sqrt_nonneg _)
  have hC:0≤(6/Real.pi)*(J:ℝ)*E:=by positivity
  rw [d1c9 P K U H hHK]
  calc
    _≤∑n∈(Ioc 0 H).filter Odd,
        |∑k∈(Ioc K U).filter Odd,d194 P n k*d2d8 P k n|:=abs_sum_le_sum_abs _ _
    _≤∑n∈(Ioc 0 H).filter Odd,((6/Real.pi)*(J:ℝ)*E)*(1/(n:ℝ)):=by
      apply sum_le_sum
      intro n hn
      have hnI:=mem_Ioc.mp (mem_filter.mp hn).1
      have h71:=h hp hOdd K U J n D hKU hUP hCap hnI.1 (hnI.2.trans hHK) hD hDP hmin
      change |∑k∈(Ioc K U).filter Odd,d194 P n k*d2d8 P k n|≤ _
      have hnR:0<(n:ℝ):=by exact_mod_cast hnI.1
      dsimp only [d2d8,E]
      convert h71 using 1
      field_simp [Real.pi_ne_zero,ne_of_gt hnR] <;> ring
    _=((6/Real.pi)*(J:ℝ)*E)*(∑n∈(Ioc 0 H).filter Odd,1/(n:ℝ)):=by rw [mul_sum]
    _≤((6/Real.pi)*(J:ℝ)*E)*(1+Real.log (H:ℝ)):=
      mul_le_mul_of_nonneg_left (d122 H _ (by
        intro n hn
        exact mem_Ioc.mp (mem_filter.mp hn).1)) hC
    _=_:=rfl
end N75

namespace Ne9
open Finset N7e N6e Ncd
open N91 N1a N5e
theorem d2d9 (P k n:ℕ) [Fact P.Prime]
    (hk0:0< k) (hkP:k< P) (hkOdd:Odd k) (hn0:0< n) (hnk:n< k):
    d2d8 P k n= -d174 k ((((2*P:ℕ):ZMod k)⁻¹)*(n:ZMod k)):=by
  obtain ⟨K,hK⟩:=hkOdd
  have he:k=2*K+1:=by omega
  clear hK
  subst k
  have hOdd:Odd (2*K+1):=⟨K,by omega⟩
  let u:ZMod (2*K+1):=(((2*P:ℕ):ZMod (2*K+1))⁻¹)
  have hu:(((2*P:ℕ):ZMod (2*K+1)))*u=1:=d37e P (2*K+1) hk0 hkP hOdd
  obtain ⟨v,hv0,hvlt,hvOdd,hvP,hv2P⟩:=d100 P (2*K+1) hk0 hkP hOdd
  have hinv:((2*K+1:ℕ):ZMod (2*P))⁻¹=(v:ZMod (2*P)):=
    ZMod.inv_eq_of_mul_eq_one _ _ _ hv2P
  have ha5:=d1bd P K n v u hn0 hnk hkP hu hv2P
  unfold d2d8
  rw [hinv]
  simpa only [u,Nat.cast_mul] using ha5
theorem d374 (P k H:ℕ) [Fact P.Prime]
    (hk0:0< k) (hkP:k< P) (hkOdd:Odd k):
    d371 P k H= -(∑n∈(Ioc H (k-1)).filter Odd,d73 k n*
      d174 k ((((2*P:ℕ):ZMod k)⁻¹)*(n:ZMod k))):=by
  unfold d371
  calc
    _=∑n∈(Ioc H (k-1)).filter Odd,-(d73 k n*
        d174 k ((((2*P:ℕ):ZMod k)⁻¹)*(n:ZMod k))):=by
      apply sum_congr rfl
      intro n hn
      have hI:=mem_Ioc.mp (mem_filter.mp hn).1
      have hn0:0< n:=lt_of_le_of_lt (Nat.zero_le H) hI.1
      have hnk:n< k:=by omega
      rw [d2d9 P k n hk0 hkP hkOdd hn0 hnk]
      ring
    _=_:=sum_neg_distrib (fun n=> d73 k n*
      d174 k ((((2*P:ℕ):ZMod k)⁻¹)*(n:ZMod k)))
end Ne9

namespace N8d
open Finset N8e Nc
theorem d45 {R:Type*} [CommRing R]
    (ψ:AddChar R ℂ) (a u:R) (r:ℕ):
    ψ (a*(u*((2*r+1:ℕ):R)))=ψ (a*u)*(ψ (2*a*u))^r:=by
  have he:a*(u*((2*r+1:ℕ):R))=a*u+r•(2*a*u):=by
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,nsmul_eq_mul]
    ring
  rw [he,AddChar.map_add_eq_mul,AddChar.map_nsmul_eq_pow]
theorem d16b (z:ℂ) (hz:‖z‖=1) (hne:z≠1) (A B:ℕ):
    ‖∑r∈Ico A B,z^r‖≤2/‖z-1‖:=by
  have he:(∑r∈Ico A B,z^r)=z^A*(∑j∈range (B-A),z^j):=by
    rw [sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [mul_sum]
  rw [he,norm_mul,norm_pow,hz,one_pow,one_mul]
  exact d3a8 z hz hne (B-A)
theorem d22d {R:Type*} [CommRing R] [Fintype R]
    (ψ:AddChar R ℂ) (a u:R) (N t:ℕ) (hne:ψ (2*a*u)≠1):
    ‖∑n∈(Ioc N t).filter Odd,ψ (a*(u*(n:R)))‖≤2/‖ψ (2*a*u)-1‖:=by
  rw [d365]
  simp_rw [d45]
  rw [←mul_sum,norm_mul,AddChar.norm_apply,one_mul]
  exact d16b (ψ (2*a*u)) (AddChar.norm_apply ψ _) hne _ _
end N8d

namespace N18
open Finset N8d Ne4
open Ne2 N27
theorem d8e (k:ℕ) [NeZero k] (s:ZMod k):
    d8d k (-s)=d8d k s:=by
  by_cases hs:s=0
  · simp only [hs,neg_zero]
  · letI:NeZero s:=⟨hs⟩
    have hv:=ZMod.val_lt s
    unfold d8d
    rw [ZMod.val_neg_of_ne_zero s,Nat.sub_sub_self hv.le,min_comm]
theorem d352 (k:ℕ) [NeZero k]
    (s:ZMod k) (hs:s≠0):
    2/‖(ZMod.stdAddChar:AddChar (ZMod k) ℂ) s-1‖≤
      (k:ℝ)/(2*(d8d k s:ℝ)):=by
  have hs0:0< s.val:=ZMod.val_pos.mpr hs
  have hsk:s.val< k:=ZMod.val_lt s
  by_cases hlow:2*s.val≤ k
  · have hmin:d8d k s=s.val:=by dsimp [d8d];omega
    simpa only [ZMod.natCast_zmod_val,hmin] using d358 k s.val hs0 hlow
  · have hsum:s+((k-s.val:ℕ):ZMod k)=0:=by
      calc
        _=(s.val:ZMod k)+((k-s.val:ℕ):ZMod k):=by rw [ZMod.natCast_zmod_val]
        _=((s.val+(k-s.val):ℕ):ZMod k):=(Nat.cast_add _ _).symm
        _=0:=by rw [Nat.add_sub_of_le hsk.le,ZMod.natCast_self]
    have hrel:s= -((k-s.val:ℕ):ZMod k):=eq_neg_of_add_eq_zero_left hsum
    have hmin:d8d k s=k-s.val:=by dsimp [d8d];omega
    calc
      _=2/‖(ZMod.stdAddChar:AddChar (ZMod k) ℂ) (-((k-s.val:ℕ):ZMod k))-1‖:=
        congrArg (fun x:ZMod k=>2/‖(ZMod.stdAddChar:AddChar (ZMod k) ℂ) x-1‖) hrel
      _=2/‖(ZMod.stdAddChar:AddChar (ZMod k) ℂ) ((k-s.val:ℕ):ZMod k)-1‖:=by
        rw [d355]
      _≤(k:ℝ)/(2*((k-s.val:ℕ):ℝ)):=
        d358 k (k-s.val) (by omega) (by omega)
      _=_:=by rw [hmin]
theorem d161 (k:ℕ) [NeZero k]
    (a u:ZMod k) (N t:ℕ) (T:ℝ) (hT:0< T)
    (hgap:(k:ℝ)/T≤(d8d k (2*a*u):ℝ)):
    ‖∑n∈(Ioc N t).filter Odd,
      (ZMod.stdAddChar:AddChar (ZMod k) ℂ) (a*(u*(n:ZMod k)))‖≤ T:=by
  have hk:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have hg:0<(d8d k (2*a*u):ℝ):=(div_pos hk hT).trans_le hgap
  have hphase:2*a*u≠0:=by
    intro h
    simp only [h,d8d,ZMod.val_zero,Nat.sub_zero,min_eq_left (Nat.zero_le k),
      Nat.cast_zero,lt_self_iff_false] at hg
  have hchar:(ZMod.stdAddChar:AddChar (ZMod k) ℂ) (2*a*u)≠1:=by
    intro h
    exact hphase (ZMod.injective_stdAddChar (by simpa using h))
  have h:=d22d (ZMod.stdAddChar:AddChar (ZMod k) ℂ)
    a u N t hchar
  apply h.trans
  apply (d352 k (2*a*u) hphase).trans
  have hprod:(k:ℝ)≤ T*(d8d k (2*a*u):ℝ):=
    by simpa only [mul_comm] using (div_le_iff₀ hT).mp hgap
  apply (div_le_iff₀ (mul_pos (by norm_num:(0:ℝ)<2) hg)).mpr
  nlinarith only [hprod,hk]
end N18

namespace N2a
open Finset N5e N29 Ndf
open N2c N27
theorem d182 {A:Type*} (k:ℕ) [NeZero k]
    (hk:Odd k) (X:Finset A) (v:A→ZMod k) (hnz:∀x∈X,v x≠0)
    (h20:X.card≤ k) (h1a:(X.filter (fun x=>(v x).val=k/2)).card≤1):
    |∑x∈X,d174 k (v x)|≤
      2*|((X.filter (fun x=> v x∈d8f k (k/2))).card:ℝ)-
        (X.card:ℝ)*((k/2:ℕ):ℝ)/(k:ℝ)|+3:=by
  classical
  have hkR:0<(k:ℝ):=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  have h4e:2*(k/2)+1=k:=by
    have h:=Nat.odd_iff.mp hk
    have hdiv:=Nat.mod_add_div k 2
    omega
  have h4f:2*((k/2:ℕ):ℝ)+1=(k:ℝ):=by exact_mod_cast h4e
  let a:ℝ:=((X.filter (fun x=> v x∈d8f k (k/2))).card:ℝ)
  let m:ℝ:=(X.card:ℝ)
  let b:ℝ:=((X.filter (fun x=>(v x).val=k/2)).card:ℝ)
  have hm0:0≤ m:=Nat.cast_nonneg _
  have hb0:0≤ b:=Nat.cast_nonneg _
  have hb1:b≤1:=by
    dsimp [b]
    exact_mod_cast h1a
  have hm1:m/(k:ℝ)≤1:=(div_le_one hkR).mpr (by
    dsimp [m]
    exact_mod_cast h20)
  have hmD0:0≤ m/(k:ℝ):=div_nonneg hm0 hkR.le
  have h91:=congrArg (fun t:ℝ=> m*t) h4f
  have he:2*a-m+2*b=2*(a-m*((k/2:ℕ):ℝ)/(k:ℝ))-m/(k:ℝ)+2*b:=by
    field_simp [ne_of_gt hkR]
    nlinarith only [h91]
  rw [d179 k X v hnz]
  change |2*a-m+2*b|≤2*|a-m*((k/2:ℕ):ℝ)/(k:ℝ)|+3
  rw [he]
  apply abs_le.mpr
  have hl:=neg_abs_le (a-m*((k/2:ℕ):ℝ)/(k:ℝ))
  have hu:=le_abs_self (a-m*((k/2:ℕ):ℝ)/(k:ℝ))
  constructor <;> linarith only [hl,hu,hmD0,hm1,hb0,hb1]
theorem d183 {A:Type*} (k D:ℕ) [NeZero k]
    (hk:Odd k) (hD:2≤ D) (hDk:D≤ k)
    (X:Finset A) (v:A→ZMod k) (hnz:∀x∈X,v x≠0)
    (h20:X.card≤ k) (hi:Set.InjOn v X) (B:ℝ) (hB:0≤ B)
    (hS:∀s:ZMod k,s≠0→d8d k s≤ D^2→
      ‖d2e4 X v ZMod.stdAddChar (-s)‖≤ B):
    |∑x∈X,d174 k (v x)|≤
      4*(X.card:ℝ)/(D:ℝ)+4*B*Real.sqrt (D:ℝ)+3:=by
  have hsign:=d182 k hk X v hnz h20 (d2f k X v hi)
  have hdisc:=d9b k D hD hDk X v B hB hS
  calc
    _≤2*|((X.filter (fun x=> v x∈d8f k (k/2))).card:ℝ)-
        (X.card:ℝ)*((k/2:ℕ):ℝ)/(k:ℝ)|+3:=hsign
    _≤2*(2*(X.card:ℝ)/(D:ℝ)+2*B*Real.sqrt (D:ℝ))+3:=
      add_le_add (mul_le_mul_of_nonneg_left hdisc (by norm_num:(0:ℝ)≤2)) (le_refl 3)
    _=_:=by ring
end N2a

namespace N56
open Finset N18 Ncc
open N2a N5e N27
open Ndf
theorem d162 (k D N t:ℕ) [NeZero k]
    (hk:Odd k) (hD:2≤ D) (hDk:D≤ k) (ht:t< k)
    (b u:ZMod k) (hu:b*u=1) (T:ℝ) (hT:0< T)
    (h48:∀s:ZMod k,s≠0→d8d k s≤ D^2→
      (k:ℝ)/T≤(d8d k (2*s*u):ℝ)):
    |∑n∈(Ioc N t).filter Odd,d174 k (u*(n:ZMod k))|≤
      4*(t:ℝ)/(D:ℝ)+4*T*Real.sqrt (D:ℝ)+3:=by
  have hcard:=d224 N t
  have hcardk:((Ioc N t).filter Odd).card≤ k:=hcard.trans ht.le
  have hS:∀s:ZMod k,s≠0→d8d k s≤ D^2→
      ‖d2e4 ((Ioc N t).filter Odd)
        (fun n:ℕ=> u*(n:ZMod k)) ZMod.stdAddChar (-s)‖≤ T:=by
    intro s hs h33
    have hG:=h48 (-s) (neg_ne_zero.mpr hs) (by rwa [d8e])
    exact d161 k (-s) u N t T hT hG
  have h:=d183 k D hk hD hDk ((Ioc N t).filter Odd)
    (fun n:ℕ=> u*(n:ZMod k)) (d2d3 k N t b u hu ht)
    hcardk (d2d2 k N t b u hu ht) T hT.le hS
  have hcR:4*(((Ioc N t).filter Odd).card:ℝ)/(D:ℝ)≤4*(t:ℝ)/(D:ℝ):=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by norm_num)) (Nat.cast_nonneg D)
  linarith only [h,hcR]
end N56

namespace Ne6
open Finset N69 N95
theorem d7a (k R N:ℕ) (hk:0< k)
    (hRk:R+1< k) (hEnd:R+N≤ k) (z:ℕ→ℂ) (B:ℝ) (hB0:0≤ B)
    (hB:∀m≤ N,‖∑n∈Ioc R (R+m),z n‖≤ B):
    ‖∑n∈Ioc R (R+N),
      ((Real.cot (Real.pi*(n:ℝ)/(2*(k:ℝ)))/(k:ℝ):ℝ):ℂ)*z n‖≤
        (2/(Real.pi*((R+1:ℕ):ℝ)))*B:=by
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hR:0<((R+1:ℕ):ℝ):=by positivity
  let w:ℕ→ℝ:=fun n=>(2/Real.pi)*d234 (k:ℝ) (min (n:ℝ) (k:ℝ))
  have hw:Antitone (fun j:ℕ=> w (R+1+j)):=by
    intro i j hij
    apply mul_le_mul_of_nonneg_left _ (by positivity:(0:ℝ)≤2/Real.pi)
    simpa only [Nat.cast_add] using
      d235 (k:ℝ) ((R+1:ℕ):ℝ) hkR hR hij
  have hN:0≤ w (R+1+N):=by
    apply mul_nonneg (by positivity)
    have h:=d236 (k:ℝ) ((R+1:ℕ):ℝ) hkR hR N
    simpa only [Nat.cast_add] using h
  have h:=d1ae R N w z B hw hN hB
  have ha8:∀n∈Ioc R (R+N),w n=Real.cot (Real.pi*(n:ℝ)/(2*(k:ℝ)))/(k:ℝ):=by
    intro n hn
    have hnle:(n:ℝ)≤(k:ℝ):=by exact_mod_cast ((mem_Ioc.mp hn).2.trans hEnd)
    dsimp [w,d234]
    rw [min_eq_left hnle]
    field_simp [Real.pi_ne_zero,ne_of_gt hkR] <;> ring
  have hSum:(∑n∈Ioc R (R+N),(w n:ℂ)*z n)=
      ∑n∈Ioc R (R+N),
        ((Real.cot (Real.pi*(n:ℝ)/(2*(k:ℝ)))/(k:ℝ):ℝ):ℂ)*z n:=by
    apply sum_congr rfl
    intro n hn
    rw [ha8 n hn]
  rw [hSum] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ hB0
  have hRkR:((R+1:ℕ):ℝ)<(k:ℝ):=by exact_mod_cast hRk
  have hD:=d238 (k:ℝ) ((R+1:ℕ):ℝ) hkR hR hRkR
  calc
    w (R+1)=(2/Real.pi)*d234 (k:ℝ) ((R+1:ℕ):ℝ):=by
      dsimp [w]
      rw [min_eq_left hRkR.le]
    _≤(2/Real.pi)*(1/((R+1:ℕ):ℝ)):=
      mul_le_mul_of_nonneg_left hD (by positivity)
    _=2/(Real.pi*((R+1:ℕ):ℝ)):=by ring
end Ne6

namespace Ne8
theorem d377 (D T R t:ℝ) (hD:2≤ D) (hT:0≤ T)
    (hRD:D≤ R) (h63:T*D^2≤ R) (ht:t≤2*R):
    4*t/D+4*T*Real.sqrt D+3≤16*R/D:=by
  have hD0:0< D:=by linarith
  have hR0:0< R:=hD0.trans_le hRD
  have hS:Real.sqrt D≤ D:=Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  have hSD:T*Real.sqrt D≤ R/D:=by
    apply (le_div_iff₀ hD0).mpr
    have h1:=mul_le_mul_of_nonneg_left hS hT
    have h2:=mul_le_mul_of_nonneg_right h1 hD0.le
    nlinarith only [h2,h63]
  have ha3:1≤ R/D:=(le_div_iff₀ hD0).mpr (by simpa only [one_mul] using hRD)
  have htB:4*t/D≤8*R/D:=by
    apply div_le_div_of_nonneg_right _ hD0.le
    linarith only [ht]
  have h0:0≤ R/D:=div_nonneg hR0.le hD0.le
  ring_nf at hSD ha3 htB h0 ⊢
  linarith only [hSD,ha3,htB,h0]
end Ne8

namespace N57
open Finset N56 Ne6 N94
open Ne8 N1a N5e
open N27
theorem d163 (k D R N:ℕ) [NeZero k]
    (hk:Odd k) (hD:2≤ D) (hDk:D≤ k) (hEnd:R+N< k) (hNR:N≤ R)
    (b u:ZMod k) (hu:b*u=1) (T:ℝ) (hT:0< T)
    (hRD:(D:ℝ)≤(R:ℝ)) (h63:T*(D:ℝ)^2≤(R:ℝ))
    (h48:∀s:ZMod k,s≠0→d8d k s≤ D^2→
      (k:ℝ)/T≤(d8d k (2*s*u):ℝ)):
    |∑n∈(Ioc R (R+N)).filter Odd,
      d73 k n*d174 k (u*(n:ZMod k))|≤32/(Real.pi*(D:ℝ)):=by
  by_cases hN:N=0
  · subst N
    simp only [Nat.add_zero,Ioc_self,filter_empty,sum_empty,abs_zero]
    positivity
  have hk0:0< k:=Nat.pos_of_ne_zero (NeZero.ne k)
  have hRk:R+1< k:=by omega
  have hDR:(2:ℝ)≤(D:ℝ):=by exact_mod_cast hD
  have hR0:0<(R:ℝ):=by linarith only [hDR,hRD]
  let f:ℕ→ℝ:=fun n=> d174 k (u*(n:ZMod k))
  have h7d:∀m≤ N,‖∑n∈Ioc R (R+m),d21c f n‖≤16*(R:ℝ)/(D:ℝ):=by
    intro m hm
    have ht:R+m< k:=Nat.lt_of_le_of_lt (by omega) hEnd
    have h97:=d162 k D R (R+m) hk hD hDk ht b u hu T hT h48
    have h8d:=d377 (D:ℝ) T (R:ℝ) ((R+m:ℕ):ℝ)
      hDR hT.le hRD h63 (by exact_mod_cast (show R+m≤2*R by omega))
    rw [d22f,Complex.norm_real,Real.norm_eq_abs]
    exact h97.trans h8d
  have h:=d7a k R N hk0 hRk hEnd.le
    (d21c f) (16*(R:ℝ)/(D:ℝ)) (by positivity) h7d
  have hSum:(∑n∈Ioc R (R+N),
      ((Real.cot (Real.pi*(n:ℝ)/(2*(k:ℝ)))/(k:ℝ):ℝ):ℂ)*d21c f n)=
      ((∑n∈(Ioc R (R+N)).filter Odd,d73 k n*f n:ℝ):ℂ):=by
    exact d230 (Ioc R (R+N)) (d73 k) f
  rw [hSum,Complex.norm_real,Real.norm_eq_abs] at h
  apply h.trans
  have hD0:0<(D:ℝ):=by exact_mod_cast (show 0< D by omega)
  have hR1:0<((R+1:ℕ):ℝ):=by positivity
  apply (le_div_iff₀ (mul_pos Real.pi_pos hD0)).mpr
  have hRle:(R:ℝ)≤((R+1:ℕ):ℝ):=by exact_mod_cast Nat.le_succ R
  have he:(2/(Real.pi*((R+1:ℕ):ℝ))*(16*(R:ℝ)/(D:ℝ)))*
      (Real.pi*(D:ℝ))=32*(R:ℝ)/((R+1:ℕ):ℝ):=by
    field_simp [Real.pi_ne_zero,ne_of_gt hD0,ne_of_gt hR1] <;> ring
  rw [he]
  exact (div_le_iff₀ hR1).mpr (by linarith only [hRle])
end N57

namespace N58
open Finset N57 N33
open N1a N5e N27
theorem d165 (k D H J:ℕ) [NeZero k]
    (hk:Odd k) (hD:2≤ D) (hDk:D≤ k) (hCap:k-1≤ H*2^J)
    (b u:ZMod k) (hu:b*u=1) (T:ℝ) (hT:0< T)
    (hHD:(D:ℝ)≤(H:ℝ)) (h63:T*(D:ℝ)^2≤(H:ℝ))
    (h48:∀s:ZMod k,s≠0→d8d k s≤ D^2→
      (k:ℝ)/T≤(d8d k (2*s*u):ℝ)):
    |∑n∈(Ioc H (k-1)).filter Odd,
      d73 k n*d174 k (u*(n:ZMod k))|≤
        (J:ℝ)*(32/(Real.pi*(D:ℝ))):=by
  classical
  by_cases hHU:H≤ k-1
  · let f:ℕ→ℝ:=fun n=> if Odd n then d73 k n*d174 k (u*(n:ZMod k)) else 0
    have h78:=d36d H (k-1) J hHU hCap f
    have h3a:∀i∈range J,
        |∑n∈Ioc (min (H*2^i) (k-1)) (min (H*2^(i+1)) (k-1)),f n|≤
          32/(Real.pi*(D:ℝ)):=by
      intro i hi
      let R:ℕ:=H*2^i
      have h34:H*2^(i+1)=2*R:=by dsimp [R];rw [pow_succ];ring
      rw [h34]
      change |∑n∈Ioc (min R (k-1)) (min (2*R) (k-1)),f n|≤ _
      by_cases hR:R< k-1
      · have hRU:R≤ min (2*R) (k-1):=le_min (by omega) hR.le
        have hEnd:R+(min (2*R) (k-1)-R)< k:=by
          have hkk:k-1< k:=Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne k)) (by decide)
          omega
        have hNR:min (2*R) (k-1)-R≤ R:=by have h:=min_le_left (2*R) (k-1);omega
        have hRH:H≤ R:=by
          have hp:1≤(2:ℕ)^i:=one_le_pow₀ (by decide)
          exact (show H=H*1 by omega).trans_le (Nat.mul_le_mul_left H hp)
        have hRHR:(H:ℝ)≤(R:ℝ):=by exact_mod_cast hRH
        have h18:=d163 k D R (min (2*R) (k-1)-R)
          hk hD hDk hEnd hNR b u hu T hT (hHD.trans hRHR) (h63.trans hRHR) h48
        have hLen:R+(min (2*R) (k-1)-R)=min (2*R) (k-1):=by omega
        simpa only [min_eq_left hR.le,hLen,sum_filter,f] using h18
      · have h1:min R (k-1)=k-1:=min_eq_right (le_of_not_gt hR)
        have h2:min (2*R) (k-1)=k-1:=min_eq_right (by omega)
        rw [h1,h2,Ioc_self,sum_empty,abs_zero]
        positivity
    calc
      _=|∑i∈range J,∑n∈Ioc (min (H*2^i) (k-1)) (min (H*2^(i+1)) (k-1)),f n|:=by
        rw [←h78]
        simp only [f,sum_filter]
      _≤∑i∈range J,|∑n∈Ioc (min (H*2^i) (k-1)) (min (H*2^(i+1)) (k-1)),f n|:=
        abs_sum_le_sum_abs _ _
      _≤∑i∈range J,32/(Real.pi*(D:ℝ)):=sum_le_sum h3a
      _=_:=by simp only [sum_const,card_range,nsmul_eq_mul]
  · have h3b:Ioc H (k-1)=∅:=Ioc_eq_empty_of_le (le_of_not_ge hHU)
    rw [h3b,filter_empty,sum_empty,abs_zero]
    positivity
end N58

namespace Ne7
open Finset Ne9 N62 N58
open N7e N49 N1a
open N95 N47 Ncd
open N27
theorem d372 (P k H:ℕ) (hk:0< k):
    |d371 P k H|≤(2/Real.pi)*(1+Real.log ((k-1:ℕ):ℝ)):=by
  unfold d371
  apply d31 k (k-1) _ (d2d8 P k)
  · intro n hn
    have h:=mem_Ioc.mp (mem_filter.mp hn).1
    exact ⟨lt_of_le_of_lt (Nat.zero_le H) h.1,h.2,by omega⟩
  · intro n hn;exact d3b6 _ _
theorem d373 (P k H:ℕ) (hk:0< k) (hkP:k< P):
    |d371 P k H|≤(2/Real.pi)*(1+Real.log (P:ℝ)):=by
  apply (d372 P k H hk).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add le_rfl
  by_cases h:k-1=0
  · simp only [h,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg P
  · have hN:0<((k-1:ℕ):ℝ):=by exact_mod_cast Nat.pos_of_ne_zero h
    apply Real.log_le_log hN
    exact_mod_cast (show k-1≤ P by omega)
theorem d3c5 (P H:ℕ) (B:Finset ℕ) (C:ℝ) (hC:0≤ C)
    (hB:∀k∈B,0< k ∧ k< P) (h3a:∀k∈B,|d371 P k H|≤ C):
    |d3c3 P H B|≤ C*(∑k∈B,1/(k:ℝ)):=by
  unfold d3c3
  calc
    _≤∑k∈B,|d234 (P:ℝ) (k:ℝ)*d371 P k H|:=abs_sum_le_sum_abs _ _
    _≤∑k∈B,C*(1/(k:ℝ)):=by
      apply sum_le_sum
      intro k hk
      have hkR:0<(k:ℝ):=by exact_mod_cast (hB k hk).1
      have hP:0<(P:ℝ):=by exact_mod_cast ((hB k hk).1.trans (hB k hk).2)
      have hkP:(k:ℝ)<(P:ℝ):=by exact_mod_cast (hB k hk).2
      have hd:=d239 (P:ℝ) (k:ℝ) hP hkR hkP.le
      have hu:=d238 (P:ℝ) (k:ℝ) hP hkR hkP
      rw [abs_mul,abs_of_nonneg hd]
      calc
        _≤ d234 (P:ℝ) (k:ℝ)*C:=mul_le_mul_of_nonneg_left (h3a k hk) hd
        _≤(1/(k:ℝ))*C:=mul_le_mul_of_nonneg_right hu hC
        _=_:=mul_comm _ _
    _=_:=by rw [mul_sum]
theorem d164 (P D H J:ℕ) [Fact P.Prime]
    (hD:2≤ D) (T:ℝ) (hT:0< T) (hHD:(D:ℝ)≤(H:ℝ))
    (h63:T*(D:ℝ)^2≤(H:ℝ)) (B:Finset ℕ)
    (hB:∀k∈B,0< k ∧ k< P ∧ Odd k ∧ D≤ k ∧ k-1≤ H*2^J)
    (h48:∀k∈B,∀s:ZMod k,s≠0→d8d k s≤ D^2→
      (k:ℝ)/T≤(d8d k (2*s*((((2*P:ℕ):ZMod k)⁻¹))):ℝ)):
    |d3c3 P H B|≤(J:ℝ)*(32/(Real.pi*(D:ℝ)))*(1+Real.log (P:ℝ)):=by
  have hC:0≤(J:ℝ)*(32/(Real.pi*(D:ℝ))):=by positivity
  have h3a:∀k∈B,|d371 P k H|≤(J:ℝ)*(32/(Real.pi*(D:ℝ))):=by
    intro k hk
    obtain ⟨hk0,hkP,hkOdd,hDk,hCap⟩:=hB k hk
    letI:NeZero k:=⟨ne_of_gt hk0⟩
    rw [d374 P k H hk0 hkP hkOdd,abs_neg]
    exact d165 k D H J hkOdd hD hDk hCap
      (((2*P:ℕ):ZMod k)) (((2*P:ℕ):ZMod k)⁻¹)
      (d37e P k hk0 hkP hkOdd) T hT hHD h63 (h48 k hk)
  exact (d3c5 P H B _ hC
    (fun k hk=>⟨(hB k hk).1,(hB k hk).2.1⟩) h3a).trans
      (mul_le_mul_of_nonneg_left (d122 P B (fun k hk=>
        ⟨(hB k hk).1,(hB k hk).2.1.le⟩)) hC)
theorem df6 (P H:ℕ) (B:Finset ℕ) (E:ℝ)
    (hB:∀k∈B,0< k ∧ k< P) (h6e:(∑k∈B,1/(k:ℝ))≤ E):
    |d3c3 P H B|≤(2/Real.pi)*(1+Real.log (P:ℝ))*E:=by
  have hC:0≤(2/Real.pi)*(1+Real.log (P:ℝ)):=by
    apply mul_nonneg (by positivity)
    linarith only [Real.log_natCast_nonneg P]
  exact (d3c5 P H B _ hC hB
    (fun k hk=> d373 P k H (hB k hk).1 (hB k hk).2)).trans
      (mul_le_mul_of_nonneg_left h6e hC)
end Ne7

namespace N8a
theorem d1ba (P k m:ℕ) [NeZero k]
    (t:ZMod k) (ht:(P:ZMod k)*t=1) (hm0:0< m) (hmk:m< k) (hmP:m< P)
    (T:ℝ)
    (hgap:((min ((m:ZMod k)*t).val (k-((m:ZMod k)*t).val):ℕ):ℝ)<(k:ℝ)/T):
    ∃r:ℕ,0< r ∧ r< k ∧ (r:ℝ)<(k:ℝ)/T ∧
      (k∣P*r-m ∨ k∣P*r+m):=by
  let v:ZMod k:=(m:ZMod k)*t
  have hvlt:v.val< k:=ZMod.val_lt v
  have he:(P:ZMod k)*(v.val:ZMod k)=(m:ZMod k):=by
    rw [ZMod.natCast_zmod_val]
    dsimp [v]
    calc
      _=(m:ZMod k)*((P:ZMod k)*t):=by ring
      _=m:=by rw [ht,mul_one]
  have hmcast:(m:ZMod k)≠0:=by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hm0 hmk) ((ZMod.natCast_eq_zero_iff m k).mp h)
  have hv0:0< v.val:=by
    by_contra h
    have hz:v.val=0:=by omega
    apply hmcast
    rw [hz,Nat.cast_zero,mul_zero] at he
    exact he.symm
  change ((min v.val (k-v.val):ℕ):ℝ)<(k:ℝ)/T at hgap
  by_cases hside:v.val≤ k-v.val
  · refine ⟨v.val,hv0,hvlt,?_,Or.inl ?_⟩
    · simpa only [min_eq_left hside] using hgap
    · have hmr:m≤ P*v.val:=by
        have hpr:P≤ P*v.val:=by nlinarith
        omega
      apply (ZMod.natCast_eq_zero_iff (P*v.val-m) k).mp
      rw [Nat.cast_sub hmr,Nat.cast_mul,he,sub_self]
  · have hr0:0< k-v.val:=by omega
    have hrk:k-v.val< k:=by omega
    refine ⟨k-v.val,hr0,hrk,?_,Or.inr ?_⟩
    · simpa only [min_eq_right (le_of_not_ge hside)] using hgap
    · apply (ZMod.natCast_eq_zero_iff (P*(k-v.val)+m) k).mp
      rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub hvlt.le,ZMod.natCast_self,zero_sub,mul_neg,he]
      ring
end N8a

namespace Nda
open N18 N27
open N8a
theorem d1d6 (P k M:ℕ) [NeZero k]
    (hkP:k< P) (u:ZMod k) (hu:(((2*P:ℕ):ZMod k))*u=1)
    (s:ZMod k) (hs:s≠0) (hM:d8d k s≤ M)
    (T:ℝ) (hT:0< T)
    (hBad:(d8d k (2*s*u):ℝ)<(k:ℝ)/T):
    ∃m:ℕ,0< m ∧ m≤ M ∧ ∃r:ℕ,0< r ∧ r< k ∧ T*(r:ℝ)<(k:ℝ) ∧
      (k∣P*r-m ∨ k∣P*r+m):=by
  let m:ℕ:=d8d k s
  have hs0:0< s.val:=ZMod.val_pos.mpr hs
  have hsk:s.val< k:=ZMod.val_lt s
  have hm0:0< m:=by dsimp [m,d8d];omega
  have hmk:m< k:=(min_le_left s.val (k-s.val)).trans_lt hsk
  have hmP:m< P:=hmk.trans hkP
  have hInv:(P:ZMod k)*(2*u)=1:=by
    calc
      _=(((2*P:ℕ):ZMod k))*u:=by push_cast;ring
      _=1:=hu
  have hGap:((min (((m:ZMod k)*(2*u)).val)
      (k-((m:ZMod k)*(2*u)).val):ℕ):ℝ)<(k:ℝ)/T:=by
    change (d8d k ((m:ZMod k)*(2*u)):ℝ)<(k:ℝ)/T
    by_cases hl:s.val≤ k-s.val
    · have hm:m=s.val:=by dsimp [m,d8d];exact min_eq_left hl
      have hc:(m:ZMod k)=s:=by rw [hm,ZMod.natCast_zmod_val]
      have he:2*s*u=(m:ZMod k)*(2*u):=by rw [hc];ring
      simpa only [he] using hBad
    · have hm:m=k-s.val:=by dsimp [m,d8d];exact min_eq_right (le_of_not_ge hl)
      have hc:(m:ZMod k)= -s:=by
        rw [hm,Nat.cast_sub hsk.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]
      have he:2*s*u= -((m:ZMod k)*(2*u)):=by rw [hc];ring
      rw [he,d8e] at hBad
      exact hBad
  obtain ⟨r,hr0,hrk,hR,hDiv⟩:=
    d1ba P k m (2*u) hInv hm0 hmk hmP T hGap
  have hTr:T*(r:ℝ)<(k:ℝ):=by
    have h:(r:ℝ)*T<(k:ℝ):=(lt_div_iff₀ hT).mp hR
    simpa only [mul_comm] using h
  exact ⟨m,hm0,hM,r,hr0,hrk,hTr,hDiv⟩
end Nda

namespace N8
open scoped Nat
theorem dbf (J r:ℕ) (hr:1≤ r) (hR:r<2^J):
    ∃i:ℕ,i< J ∧ 2^i≤ r ∧ r<2^(i+1):=by
  induction J generalizing r with
  | zero=> simp only [pow_zero] at hR;omega
  | succ J ih=>
    by_cases h:r<2^J
    · obtain ⟨i,hi,hlo,hhi⟩:=ih r hr h
      exact ⟨i,Nat.lt_succ_of_lt hi,hlo,hhi⟩
    · exact ⟨J,Nat.lt_succ_self J,le_of_not_gt h,hR⟩
theorem d2e (P:ℕ) (hP:0< P):
    P≤2^(⌈4*Real.log (P:ℝ)⌉₊):=by
  let J:ℕ:=⌈4*Real.log (P:ℝ)⌉₊
  have hL:0≤ Real.log (P:ℝ):=Real.log_natCast_nonneg P
  have h2:(1/2:ℝ)≤ Real.log 2:=by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hJ:4*Real.log (P:ℝ)≤(J:ℝ):=Nat.le_ceil _
  have hlog:Real.log (P:ℝ)≤ Real.log ((2^J:ℕ):ℝ):=by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [hL,h2,hJ,(show (0:ℝ)≤(J:ℝ) from Nat.cast_nonneg J)]
  have hPR:0<(P:ℝ):=by exact_mod_cast hP
  have hPow:0<((2^J:ℕ):ℝ):=by positivity
  exact_mod_cast (Real.log_le_log_iff hPR hPow).mp hlog
end N8

namespace N4f
open Finset
theorem d12a {A I:Type*} (B:Finset A) (J:Finset I)
    (w:A→ℝ) (C:I→A→Prop) [∀i,DecidablePred (C i)] (hw:∀x∈B,0≤ w x)
    (h2c:∀x∈B,∃i∈J,C i x):
    (∑x∈B,w x)≤∑i∈J,∑x∈B.filter (C i),w x:=by
  classical
  calc
    _≤∑x∈B,∑i∈J,if C i x then w x else 0:=by
      apply sum_le_sum
      intro x hx
      obtain ⟨i,hi,hC⟩:=h2c x hx
      have h:=single_le_sum (s:=J) (f:=fun j=> if C j x then w x else 0)
        (fun j hj=> by split_ifs;exact hw x hx;exact le_refl 0) hi
      simpa only [if_pos hC] using h
    _=∑i∈J,∑x∈B,if C i x then w x else 0:=sum_comm
    _=_:=by simp only [sum_filter]
theorem d129 {A I:Type*} (B:Finset A) (J:Finset I)
    (w:A→ℝ) (C:I→A→Prop) [∀i,DecidablePred (C i)] (hw:∀x∈B,0≤ w x)
    (h2c:∀x∈B,∃i∈J,C i x) (E:ℝ)
    (h3a:∀i∈J,(∑x∈B.filter (C i),w x)≤ E):
    (∑x∈B,w x)≤(J.card:ℝ)*E:=by
  exact (d12a B J w C hw h2c).trans (by
    calc
      _≤∑i∈J,E:=sum_le_sum h3a
      _=_:=by simp only [sum_const,nsmul_eq_mul])
end N4f

namespace N97
open Finset Nd1
theorem d71 (q e x y:ℕ) (hc:q.Coprime e)
    (hmod:x≡y [MOD q]) (hx:e∣x) (hy:e∣y) (hxy:x< y):
    q*e≤ y-x:=by
  have hq:q∣y-x:=(Nat.modEq_iff_dvd' hxy.le).mp hmod
  have he:e∣y-x:=Nat.dvd_sub hy hx
  exact Nat.le_of_dvd (Nat.sub_pos_of_lt hxy) (hc.mul_dvd_of_dvd_of_dvd hq he)
theorem d70 (q e x y:ℕ) (hc:q.Coprime e)
    (hmod:x≡y [MOD q]) (hx:e∣x) (hy:e∣y) (hne:x≠y):
    q*e≤((x:ℤ)-(y:ℤ)).natAbs:=by
  rcases lt_or_gt_of_ne hne with hxy|hyx
  · have h:=d71 q e x y hc hmod hx hy hxy
    have he:(x:ℤ)-(y:ℤ)=-((y-x:ℕ):ℤ):=by omega
    simpa only [he,Int.natAbs_neg,Int.natAbs_natCast] using h
  · have h:=d71 q e y x hc hmod.symm hy hx hyx
    have he:(x:ℤ)-(y:ℤ)=((x-y:ℕ):ℤ):=by omega
    simpa only [he,Int.natAbs_natCast] using h
end N97

namespace N9e
open Finset
def db7 (A:Finset ℕ) (s:ℕ):Finset ℕ:=
  (A.filter (fun n=> s∣n)).image (fun n=> n/s)
theorem d294 (A:Finset ℕ) (s m:ℕ) (hm:m∈db7 A s):
    ∃n∈A,s∣n ∧ s*m=n:=by
  obtain ⟨n,hn,he⟩:=mem_image.mp hm
  obtain ⟨hnA,hsn⟩:=mem_filter.mp hn
  refine ⟨n,hnA,hsn,?_⟩
  rw [←he,Nat.mul_comm,Nat.div_mul_cancel hsn]
theorem d297 (A:Finset ℕ) (s:ℕ) (hpos:∀n∈A,0< n):
    ∀m∈db7 A s,0< m:=by
  intro m hm
  obtain ⟨n,hn,hsn,he⟩:=d294 A s m hm
  have hm0:m≠0:=by
    intro h0
    apply (Nat.ne_of_gt (hpos n hn))
    rw [←he,h0,Nat.mul_zero]
  exact Nat.pos_of_ne_zero hm0
theorem d299 (A:Finset ℕ) (s X:ℕ) (hup:∀n∈A,n≤ X):
    ∀m∈db7 A s,m≤ X:=by
  intro m hm
  obtain ⟨n,hn,he⟩:=mem_image.mp hm
  rw [←he]
  exact (Nat.div_le_self n s).trans (hup n (mem_filter.mp hn).1)
theorem d295 (A:Finset ℕ) (s q:ℕ) (hcop:∀n∈A,n.Coprime q):
    ∀m∈db7 A s,m.Coprime q:=by
  intro m hm
  obtain ⟨n,hn,hsn,he⟩:=d294 A s m hm
  have hmn:m∣n:=by
    refine ⟨s,?_⟩
    simpa only [Nat.mul_comm] using he.symm
  exact (hcop n hn).coprime_dvd_left hmn
theorem d28d (A:Finset ℕ) (s q:ℕ)
    (hcop:∀n∈A,n.Coprime q) (hne:(db7 A s).Nonempty):
    q.Coprime s:=by
  obtain ⟨m,hm⟩:=hne
  obtain ⟨n,hn,hsn,he⟩:=d294 A s m hm
  exact ((hcop n hn).coprime_dvd_left hsn).symm
theorem d296 (A:Finset ℕ) (s q:ℕ) (hc:q.Coprime s)
    (hmod:∀x∈A,∀y∈A,x≡y [MOD q]):
    ∀m∈db7 A s,∀r∈db7 A s,m≡r [MOD q]:=by
  intro m hm r hr
  obtain ⟨x,hx,hsx,heX⟩:=d294 A s m hm
  obtain ⟨y,hy,hsy,heY⟩:=d294 A s r hr
  have he:s*m≡s*r [MOD q]:=by
    rw [heX,heY]
    exact hmod x hx y hy
  exact Nat.ModEq.cancel_left_of_coprime hc he
theorem d28b (s m r x y:ℕ) (hx:s*m=x) (hy:s*r=y):
    s*((m:ℤ)-(r:ℤ)).natAbs=((x:ℤ)-(y:ℤ)).natAbs:=by
  have hi:(x:ℤ)-(y:ℤ)=(s:ℤ)*((m:ℤ)-(r:ℤ)):=by
    rw [←hx,←hy,Nat.cast_mul,Nat.cast_mul]
    ring
  rw [hi,Int.natAbs_mul,Int.natAbs_natCast]
theorem d298 (A:Finset ℕ) (s q R:ℕ) (hs:0< s) (hq:0< q)
    (hspan:∀x∈A,∀y∈A,((x:ℤ)-(y:ℤ)).natAbs≤ q*R):
    ∀m∈db7 A s,∀r∈db7 A s,
      ((m:ℤ)-(r:ℤ)).natAbs≤ q*(R/s+1):=by
  intro m hm r hr
  obtain ⟨x,hx,hsx,heX⟩:=d294 A s m hm
  obtain ⟨y,hy,hsy,heY⟩:=d294 A s r hr
  have hscale:s*((m:ℤ)-(r:ℤ)).natAbs≤ q*R:=by
    rw [d28b s m r x y heX heY]
    exact hspan x hx y hy
  have hrem:=Nat.div_add_mod R s
  have hmod:=Nat.mod_lt R hs
  have hR:R< s*(R/s+1):=by nlinarith
  have hQ:=Nat.mul_lt_mul_of_pos_left hR hq
  have hm:s*((m:ℤ)-(r:ℤ)).natAbs< s*(q*(R/s+1)):=by
    nlinarith
  exact (Nat.lt_of_mul_lt_mul_left hm).le
end N9e

namespace Na1
open Finset N9e
noncomputable def d2da (n:ℕ) (X:ℝ):ℝ:=by
  classical
  exact ∑d∈n.divisors.filter (fun d:ℕ=> X<(d:ℝ)),1/(d:ℝ)
noncomputable def d23e (A:Finset ℕ) (X:ℝ):ℝ:=∑n∈A,d2da n X
theorem d2dc (n:ℕ) (X:ℝ):0≤ d2da n X:=by
  classical
  exact sum_nonneg (fun d hd=> one_div_nonneg.mpr (Nat.cast_nonneg _))
theorem d2db (n:ℕ) (X Y:ℝ) (hXY:X≤ Y):d2da n Y≤ d2da n X:=by
  classical
  exact sum_le_sum_of_subset_of_nonneg
    (fun d hd=> mem_filter.mpr ⟨(mem_filter.mp hd).1,hXY.trans_lt (mem_filter.mp hd).2⟩)
    (fun d hd hnot=> one_div_nonneg.mpr (Nat.cast_nonneg _))
theorem d23f (A:Finset ℕ) (X Y:ℝ) (hXY:X≤ Y):
    d23e A Y≤ d23e A X:=sum_le_sum (fun n hn=> d2db n X Y hXY)
theorem d291 (A:Finset ℕ) (s:ℕ) (F:ℕ→ℝ):
    (∑n∈A.filter (fun n=> s∣n),F (n/s))=∑m∈db7 A s,F m:=by
  classical
  symm
  rw [db7,sum_image]
  intro n hn m hm he
  have hnD:s∣n:=(mem_filter.mp hn).2
  have hmD:s∣m:=(mem_filter.mp hm).2
  have h:=congrArg (fun r=> r*s) he
  rwa [Nat.div_mul_cancel hnD,Nat.div_mul_cancel hmD] at h
theorem d292 (A:Finset ℕ) (s:ℕ) (X:ℝ):
    (∑n∈A.filter (fun n=> s∣n),d2da (n/s) X)=d23e (db7 A s) X:=
  d291 A s (fun n=> d2da n X)
theorem d28f (R s y:ℕ) (hs:0< s) (hcross:R< y*s):
    R/s+1≤ y:=by
  have h:R/s< y:=(Nat.div_lt_iff_lt_mul hs).mpr hcross
  exact h
end Na1

namespace N19
open Finset N9e Na1
structure CongruencePacket (q X R:ℕ) where
  values:Finset ℕ
  positive:∀n∈values,0< n
  upper:∀n∈values,n≤ X
  coprime:∀n∈values,n.Coprime q
  residue:∀x∈values,∀y∈values,x≡y [MOD q]
  diameter:∀x∈values,∀y∈values,((x:ℤ)-(y:ℤ)).natAbs≤ q*R
def CongruencePacket.quotient {q X R:ℕ} (A:CongruencePacket q X R)
    (s:ℕ) (hs:0< s) (hq:0< q):CongruencePacket q X (R/s+1) where
  values:=db7 A.values s
  positive:=d297 A.values s A.positive
  upper:=d299 A.values s X A.upper
  coprime:=d295 A.values s q A.coprime
  residue:=by
    intro m hm r hr
    have hc:q.Coprime s:=d28d A.values s q A.coprime ⟨m,hm⟩
    exact d296 A.values s q hc A.residue m hm r hr
  diameter:=d298 A.values s q R hs hq A.diameter
end N19

namespace Nc0
open Finset N19
def d265 (p m R:ℕ):Finset ℕ:=(Ico R (2*R)).image (fun r=> p*r+m)
def d1e9 (p m R:ℕ):Finset ℕ:=(Ico R (2*R)).image (fun r=> p*r-m)
theorem d1b0 (R r s:ℕ) (hr:r∈Ico R (2*R))
    (hs:s∈Ico R (2*R)):((r:ℤ)-(s:ℤ)).natAbs≤ R:=by
  have h:|(r:ℤ)-(s:ℤ)|≤(R:ℤ):=abs_le.mpr ⟨by simp only [mem_Ico] at hr hs;omega,
    by simp only [mem_Ico] at hr hs;omega⟩
  have h':(((r:ℤ)-(s:ℤ)).natAbs:ℤ)≤(R:ℤ):=by
    simpa only [Int.natCast_natAbs] using h
  exact_mod_cast h'
theorem d1ea (p m R r:ℕ) (hR:1≤ R) (hm:m< p)
    (hr:r∈Ico R (2*R)):m≤ p*r:=by
  have hr1:1≤ r:=hR.trans (mem_Ico.mp hr).1
  have hp:p≤ p*r:=by nlinarith
  omega
def d264 (p m R:ℕ) (hp:p.Prime) (hm0:0< m) (hm:m< p)
    (hR:1≤ R) (hRp:2*R≤ p):CongruencePacket p (p^2) R where
  values:=d265 p m R
  positive:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    omega
  upper:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    have hrp:r+1≤ p:=by have h:r<2*R:=(mem_Ico.mp hr).2;omega
    have hmul:=Nat.mul_le_mul_left p hrp
    nlinarith
  coprime:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hdm:p∣m:=(Nat.dvd_add_iff_right (dvd_mul_right p r)).mpr hd
    exact (not_le_of_gt hm) (Nat.le_of_dvd hm0 hdm)
  residue:=by
    intro n hn t ht
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    obtain ⟨s,hs,rfl⟩:=mem_image.mp ht
    change (p*r+m)%p=(p*s+m)%p
    simp only [Nat.mul_add_mod_self_left]
  diameter:=by
    intro n hn t ht
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    obtain ⟨s,hs,rfl⟩:=mem_image.mp ht
    have he:((p*r+m:ℕ):ℤ)-((p*s+m:ℕ):ℤ)=
        (p:ℤ)*((r:ℤ)-(s:ℤ)):=by push_cast;ring
    rw [he,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left p (d1b0 R r s hr hs)
def d1e8 (p m R:ℕ) (hp:p.Prime) (hm0:0< m) (hm:m< p)
    (hR:1≤ R) (hRp:2*R≤ p):CongruencePacket p (p^2) R where
  values:=d1e9 p m R
  positive:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    have hpr:p≤ p*r:=by have hr1:=hR.trans (mem_Ico.mp hr).1;nlinarith
    omega
  upper:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    have hrp:r≤ p:=by have h:r<2*R:=(mem_Ico.mp hr).2;omega
    have hmul:=Nat.mul_le_mul_left p hrp
    nlinarith [Nat.sub_le (p*r) m]
  coprime:=by
    intro n hn
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hmr:=d1ea p m R r hR hm hr
    have hadd:p∣(p*r-m)+m:=by
      rw [Nat.sub_add_cancel hmr]
      exact dvd_mul_right p r
    have hdm:p∣m:=(Nat.dvd_add_iff_right hd).mpr hadd
    exact (not_le_of_gt hm) (Nat.le_of_dvd hm0 hdm)
  residue:=by
    intro n hn t ht
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    obtain ⟨s,hs,rfl⟩:=mem_image.mp ht
    apply Nat.ModEq.add_right_cancel' m
    rw [Nat.sub_add_cancel (d1ea p m R r hR hm hr),
      Nat.sub_add_cancel (d1ea p m R s hR hm hs)]
    change (p*r)%p=(p*s)%p
    simp only [Nat.mul_mod,Nat.mod_self,zero_mul]
  diameter:=by
    intro n hn t ht
    obtain ⟨r,hr,rfl⟩:=mem_image.mp hn
    obtain ⟨s,hs,rfl⟩:=mem_image.mp ht
    have hmr:=d1ea p m R r hR hm hr
    have hms:=d1ea p m R s hR hm hs
    have he:((p*r-m:ℕ):ℤ)-((p*s-m:ℕ):ℤ)=
        (p:ℤ)*((r:ℤ)-(s:ℤ)):=by
      simp only [Nat.cast_sub hmr,Nat.cast_sub hms,Nat.cast_mul]
      ring
    rw [he,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul_left p (d1b0 R r s hr hs)
end Nc0

namespace Nae
open Finset
noncomputable def d321 (n:ℕ) (Z:ℝ):Finset ℕ:=
  n.primeFactors.filter (fun p:ℕ=>(p:ℝ)< Z)
noncomputable def d1c4 (n:ℕ) (Z:ℝ):Finset ℕ:=
  n.primeFactors.filter (fun p:ℕ=> Z≤(p:ℝ))
theorem d27c (n:ℕ) (hn:n≠0):
    (∑p∈n.primeFactors,Real.log (p:ℝ))≤ Real.log (n:ℝ):=by
  have hp:∀p∈n.primeFactors,0<(p:ℝ):=by
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hprod:0<∏p∈n.primeFactors,(p:ℝ):=prod_pos hp
  have hle:(∏p∈n.primeFactors,(p:ℝ))≤(n:ℝ):=by
    have hNat:(∏p∈n.primeFactors,p)≤ n:=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)
    have h88:((∏p∈n.primeFactors,p:ℕ):ℝ)≤(n:ℝ):=Nat.cast_le.mpr hNat
    simpa only [Nat.cast_prod] using h88
  have h:=Real.log_le_log hprod hle
  rwa [Real.log_prod (fun p hp'=> ne_of_gt (hp p hp'))] at h
theorem d1c6 (n:ℕ) (hn:n≠0) (Z:ℝ) (hZ:1< Z):
    ((d1c4 n Z).card:ℝ)≤ Real.log (n:ℝ)/Real.log Z:=by
  have hZ0:0< Z:=lt_trans zero_lt_one hZ
  have hlo:((d1c4 n Z).card:ℝ)*Real.log Z≤
      ∑p∈d1c4 n Z,Real.log (p:ℝ):=by
    calc
      _=∑p∈d1c4 n Z,Real.log Z:=by simp
      _≤∑p∈d1c4 n Z,Real.log (p:ℝ):=by
        apply sum_le_sum
        intro p hp
        exact Real.log_le_log hZ0 (mem_filter.mp hp).2
  have hup:(∑p∈d1c4 n Z,Real.log (p:ℝ))≤
      ∑p∈n.primeFactors,Real.log (p:ℝ):=by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun p hp hnot=> Real.log_natCast_nonneg p)
  exact (le_div_iff₀ (Real.log_pos hZ)).mpr ((hlo.trans hup).trans (d27c n hn))
theorem d32c (n:ℕ) (Z alpha:ℝ) (ha:0≤ alpha):
    (∑p∈d321 n Z,(p:ℝ)^(alpha-1))≤
      Z^alpha*(∑p∈d321 n Z,1/(p:ℝ)):=by
  calc
    _≤∑p∈d321 n Z,Z^alpha/(p:ℝ):=by
      apply sum_le_sum
      intro p hp
      have hpF:p∈n.primeFactors:=(mem_filter.mp hp).1
      have hp0:0<(p:ℝ):=by exact_mod_cast (Nat.prime_of_mem_primeFactors hpF).pos
      have hpZ:(p:ℝ)≤ Z:=(mem_filter.mp hp).2.le
      rw [Real.rpow_sub_one (ne_of_gt hp0)]
      exact div_le_div_of_nonneg_right (Real.rpow_le_rpow hp0.le hpZ ha) hp0.le
    _=Z^alpha*(∑p∈d321 n Z,1/(p:ℝ)):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro p hp
      ring
theorem d1c7 (n:ℕ) (hn:n≠0) (Z c:ℝ)
    (hZ:1< Z) (hc:c≤0):
    (∑p∈d1c4 n Z,(p:ℝ)^c)≤(Real.log (n:ℝ)/Real.log Z)*Z^c:=by
  have hZ0:0< Z:=lt_trans zero_lt_one hZ
  calc
    _≤∑p∈d1c4 n Z,Z^c:=by
      apply sum_le_sum
      intro p hp
      exact Real.rpow_le_rpow_of_nonpos hZ0 (mem_filter.mp hp).2 hc
    _=((d1c4 n Z).card:ℝ)*Z^c:=by simp
    _≤(Real.log (n:ℝ)/Real.log Z)*Z^c:=
      mul_le_mul_of_nonneg_right (d1c6 n hn Z hZ) (Real.rpow_nonneg hZ0.le _)
theorem d27d (n:ℕ) (hn:n≠0) (Z alpha:ℝ)
    (hZ:1< Z) (ha:0≤ alpha) (ha1:alpha≤1):
    (∑p∈n.primeFactors,(p:ℝ)^(alpha-1))≤
      Z^alpha*(∑p∈d321 n Z,1/(p:ℝ))+
        (Real.log (n:ℝ)/Real.log Z)*Z^(alpha-1):=by
  have he:(∑p∈n.primeFactors,(p:ℝ)^(alpha-1))=
      (∑p∈d321 n Z,(p:ℝ)^(alpha-1))+
        (∑p∈d1c4 n Z,(p:ℝ)^(alpha-1)):=by
    simp only [d321,d1c4,sum_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro p hp
    by_cases h:(p:ℝ)< Z
    · simp [h,not_le.mpr h]
    · simp [h,le_of_not_gt h]
  rw [he]
  exact add_le_add (d32c n Z alpha ha)
    (d1c7 n hn Z (alpha-1) hZ (by linarith))
end Nae

namespace N43
open Finset Nat
theorem d11b (Q S:Finset ℕ) (f:ℕ→*ℝ)
    (hf:∀n,0≤ f n) (hprime:∀p:ℕ,p.Prime→‖f p‖<1)
    (hS:∀n∈S,n∈Nat.factoredNumbers Q):
    (∑n∈S,f n)≤∏p∈Q.filter Nat.Prime,(1-f p)⁻¹:=by
  classical
  have hs:HasSum (fun n:Nat.factoredNumbers Q=> f n)
      (∏p∈Q.filter Nat.Prime,(1-f p)⁻¹):=
    (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
      (f:=f) (fun {p} hp=> hprime p hp) Q).2
  rw [←Finset.sum_subtype_of_mem (fun n:ℕ=> f n) hS]
  exact (hs.summable.sum_le_tsum (S.subtype (fun n=> n∈Nat.factoredNumbers Q))
    (fun n hn=> hf n)).trans_eq hs.tsum_eq
noncomputable def d203 (c:ℝ):ℕ→*ℝ where
  toFun n:=(n:ℝ)^c
  map_one':=by simp
  map_mul' m n:=by
    rw [Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
theorem d11a (Q S:Finset ℕ) (c:ℝ) (hc:c<0)
    (hS:∀n∈S,n∈Nat.factoredNumbers Q):
    (∑n∈S,(n:ℝ)^c)≤∏p∈Q.filter Nat.Prime,(1-(p:ℝ)^c)⁻¹:=by
  apply d11b Q S (d203 c)
  · intro n
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  · intro p hp
    have hp1:(1:ℝ)< p:=by exact_mod_cast hp.one_lt
    have hp0:0≤(p:ℝ):=Nat.cast_nonneg _
    change ‖(p:ℝ)^c‖<1
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hp0 _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 hc
  · exact hS
theorem db9 (n:ℕ) (hn:n≠0) (c:ℝ) (hc:c<0):
    (∑d∈n.divisors,(d:ℝ)^c)≤∏p∈n.primeFactors,(1-(p:ℝ)^c)⁻¹:=by
  have hS:∀d∈n.divisors,d∈Nat.factoredNumbers n.primeFactors:=by
    intro d hd
    have hdn:d∣n:=(Nat.mem_divisors.mp hd).1
    have hd0:d≠0:=ne_zero_of_dvd_ne_zero hn hdn
    apply Nat.mem_factoredNumbers_of_primeFactors_subset hd0
    exact Nat.primeFactors_mono hdn hn
  have he:n.primeFactors.filter Nat.Prime=n.primeFactors:=by
    apply filter_eq_self.mpr
    intro p hp
    exact Nat.prime_of_mem_primeFactors hp
  have h:=d11a n.primeFactors n.divisors c hc hS
  rwa [he] at h
end N43

namespace N38
open Finset
theorem d1d3 (x r:ℝ) (hx:0≤ x) (hxr:x≤ r) (hr:r<1):
    Real.log ((1-x)⁻¹)≤(1-r)⁻¹*x:=by
  have hx1:x<1:=hxr.trans_lt hr
  have hden:0<1-x:=sub_pos.mpr hx1
  have hrden:0<1-r:=sub_pos.mpr hr
  calc
    Real.log ((1-x)⁻¹)≤(1-x)⁻¹-1:=Real.log_le_sub_one_of_pos (inv_pos.mpr hden)
    _=x/(1-x):=by
      field_simp [ne_of_gt hden]
      <;> ring
    _≤ x/(1-r):=div_le_div_of_nonneg_left hx hrden (sub_le_sub_left hxr 1)
    _=(1-r)⁻¹*x:=by ring
theorem d27f (p:ℕ) (hp:p.Prime) (c:ℝ) (hc:c<0):
    Real.log ((1-(p:ℝ)^c)⁻¹)≤(1-(2:ℝ)^c)⁻¹*(p:ℝ)^c:=by
  have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
  have hr:(2:ℝ)^c<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hc
  apply d1d3 _ _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 hc.le) hr
theorem d279 (Q:Finset ℕ) (hQ:∀p∈Q,p.Prime)
    (c:ℝ) (hc:c<0):
    (∏p∈Q,(1-(p:ℝ)^c)⁻¹)≤ Real.exp ((1-(2:ℝ)^c)⁻¹*(∑p∈Q,(p:ℝ)^c)):=by
  have hfac:∀p∈Q,0<(1-(p:ℝ)^c)⁻¹:=by
    intro p hp
    have hp1:(1:ℝ)< p:=by exact_mod_cast (hQ p hp).one_lt
    exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hp1 hc))
  have hprod:0<∏p∈Q,(1-(p:ℝ)^c)⁻¹:=prod_pos hfac
  apply (Real.log_le_iff_le_exp hprod).mp
  rw [Real.log_prod (fun p hp=> ne_of_gt (hfac p hp)),mul_sum]
  exact sum_le_sum (fun p hp=> d27f p (hQ p hp) c hc)
end N38

namespace N2
open Finset N43 N38
theorem d32e (Q:Finset ℕ) (c:ℝ)
    (hmass:(∑p∈Q,(p:ℝ)^c)≤1/2):
    (∏p∈Q,(1-(p:ℝ)^c)⁻¹)≤ Real.exp 1:=by
  have hx:∀p∈Q,0≤(p:ℝ)^c:=fun p hp=> Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hhalf:∀p∈Q,(p:ℝ)^c≤1/2:=by
    intro p hp
    exact (single_le_sum hx hp).trans hmass
  have hfac:∀p∈Q,0<(1-(p:ℝ)^c)⁻¹:=by
    intro p hp
    apply inv_pos.mpr
    linarith [hhalf p hp]
  have hlog:∀p∈Q,Real.log ((1-(p:ℝ)^c)⁻¹)≤2*(p:ℝ)^c:=by
    intro p hp
    have h:=d1d3 ((p:ℝ)^c) (1/2) (hx p hp) (hhalf p hp) (by norm_num)
    have hc:(1-(1/2:ℝ))⁻¹=2:=by norm_num
    simpa only [hc] using h
  apply (Real.log_le_iff_le_exp (prod_pos hfac)).mp
  rw [Real.log_prod (fun p hp=> ne_of_gt (hfac p hp))]
  calc
    _≤∑p∈Q,2*(p:ℝ)^c:=sum_le_sum hlog
    _=2*(∑p∈Q,(p:ℝ)^c):=by rw [mul_sum]
    _≤1:=by linarith
theorem d2d7 (Q S:Finset ℕ) (hQ:∀p∈Q,p.Prime)
    (hS:∀n∈S,n∈Nat.factoredNumbers Q) (N:ℕ) (hcard:Q.card≤ N)
    (Y epsilon:ℝ) (hY:0< Y) (heps:0< epsilon)
    (hlower:∀p∈Q,Y≤(p:ℝ)) (hbudget:(N:ℝ)*Y^(-epsilon)≤1/2):
    (∑n∈S,(n:ℝ)^(-epsilon))≤ Real.exp 1:=by
  have hmass:(∑p∈Q,(p:ℝ)^(-epsilon))≤1/2:=by
    calc
      _≤∑p∈Q,Y^(-epsilon):=sum_le_sum (fun p hp=>
        Real.rpow_le_rpow_of_nonpos hY (hlower p hp) (neg_nonpos.mpr heps.le))
      _=(Q.card:ℝ)*Y^(-epsilon):=by simp
      _≤(N:ℝ)*Y^(-epsilon):=mul_le_mul_of_nonneg_right
        (by exact_mod_cast hcard) (Real.rpow_nonneg hY.le _)
      _≤1/2:=hbudget
  have h:=d11a Q S (-epsilon) (neg_lt_zero.mpr heps) hS
  rw [filter_eq_self.mpr hQ] at h
  exact h.trans (d32e Q (-epsilon) hmass)
noncomputable def df (Y:ℝ) (N:ℕ):ℝ:=
  Real.log (2*(N:ℝ))/Real.log Y
theorem d13 (Y:ℝ) (N:ℕ) (hY:1< Y) (hN:0< N):
    0< df Y N:=by
  have hN1:(1:ℝ)≤ N:=by exact_mod_cast hN
  exact div_pos (Real.log_pos (by linarith)) (Real.log_pos hY)
theorem d11 (Y:ℝ) (N:ℕ) (hY:1< Y) (hN:0< N):
    Y^(-df Y N)=1/(2*(N:ℝ)):=by
  have hY0:0< Y:=lt_trans zero_lt_one hY
  have hLog:Real.log Y≠0:=ne_of_gt (Real.log_pos hY)
  have hC:0<2*(N:ℝ):=by exact_mod_cast (Nat.mul_pos (by decide:0<2) hN)
  have hid:Real.log Y*(-df Y N)=-Real.log (2*(N:ℝ)):=by
    unfold df
    field_simp [hLog]
  rw [Real.rpow_def_of_pos hY0,hid]
  simp only [Real.exp_neg,Real.exp_log hC,one_div]
theorem d10 (Y:ℝ) (N:ℕ) (hY:1< Y) (hN:0< N):
    (N:ℝ)*Y^(-df Y N)=1/2:=by
  rw [d11 Y N hY hN]
  have hNR:(N:ℝ)≠0:=by exact_mod_cast ne_of_gt hN
  field_simp [hNR]
end N2

namespace N1
open N2
theorem d16 (W u:ℝ) (hW:1< W) (hu:0< u):
    1< W^(1/u):=Real.one_lt_rpow hW (div_pos zero_lt_one hu)
theorem d17 (W u:ℝ) (hW:0< W):
    Real.log (W^(1/u))=Real.log W/u:=by
  rw [Real.log_rpow hW]
  ring
theorem d15 (W u:ℝ) (N:ℕ)
    (hW:1< W) (hu:0< u):
    W^(df (W^(1/u)) N)=Real.exp (u*Real.log (2*(N:ℝ))):=by
  have hW0:0< W:=lt_trans zero_lt_one hW
  have hlog:Real.log W≠0:=ne_of_gt (Real.log_pos hW)
  have hu0:u≠0:=ne_of_gt hu
  rw [Real.rpow_def_of_pos hW0]
  unfold df
  rw [d17 W u hW0]
  congr 1
  field_simp
  <;> ring
theorem d29e (T R epsilon:ℝ) (hT:0< T) (hR:0< R):
    R*(T*R)^(-(1-epsilon))=(1/T)*(T*R)^epsilon:=by
  have hTR:0< T*R:=mul_pos hT hR
  rw [show -(1-epsilon)=epsilon-1 by ring,
    Real.rpow_sub_one (ne_of_gt hTR)]
  field_simp
theorem d18 (T R u:ℝ) (N:ℕ)
    (hT:0< T) (hR:0< R) (hTR:1< T*R) (hu:0< u):
    R*(T*R)^(-(1-df ((T*R)^(1/u)) N))=
      (1/T)*Real.exp (u*Real.log (2*(N:ℝ))):=by
  rw [d29e T R _ hT hR,d15 (T*R) u N hTR hu]
end N1

namespace N9c
open Finset Nae N1 N2
def d26e (y:ℕ):Finset ℕ:=(range (y+1)).filter Nat.Prime
theorem d26f (y p:ℕ) (hp:p∈d26e y):p.Prime ∧ p≤ y:=by
  exact ⟨(mem_filter.mp hp).2,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
theorem d23d (n y p:ℕ) (hp:p∈n.primeFactors\d26e y):y< p:=by
  have hprime:p.Prime:=Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  by_contra h
  have hpY:p≤ y:=Nat.le_of_not_gt h
  exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpY),hprime⟩)
theorem d27b (n:ℕ) (hn:n≠0) (L:ℝ)
    (hlogn:Real.log (n:ℝ)≤2*L):(n.primeFactors.card:ℝ)≤4*L:=by
  have hhalf:(1/2:ℝ)≤ Real.log 2:=by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
    norm_num at h ⊢
    exact h
  have hsum:(n.primeFactors.card:ℝ)*Real.log 2≤∑p∈n.primeFactors,Real.log (p:ℝ):=by
    calc
      _=∑p∈n.primeFactors,Real.log 2:=by simp
      _≤∑p∈n.primeFactors,Real.log (p:ℝ):=by
        apply sum_le_sum
        intro p hp
        exact Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
  have hcard:0≤(n.primeFactors.card:ℝ):=Nat.cast_nonneg _
  have hlo:=mul_le_mul_of_nonneg_left hhalf hcard
  have hup:(∑p∈n.primeFactors,Real.log (p:ℝ))≤2*L:=
    (d27c n hn).trans hlogn
  nlinarith
theorem d2d6 (n:ℕ) (Q:Finset ℕ) (hn:n≠0) (L:ℝ)
    (hlogn:Real.log (n:ℝ)≤2*L):(n.primeFactors\Q).card≤⌈4*L⌉₊:=by
  have hsmall:(n.primeFactors\Q).card≤ n.primeFactors.card:=card_le_card (sdiff_subset)
  have hreal:((n.primeFactors\Q).card:ℝ)≤(⌈4*L⌉₊:ℝ):=by
    calc
      _≤(n.primeFactors.card:ℝ):=by exact_mod_cast hsmall
      _≤4*L:=d27b n hn L hlogn
      _≤(⌈4*L⌉₊:ℝ):=Nat.le_ceil _
  exact_mod_cast hreal
theorem d14 (W u:ℝ) (N:ℕ)
    (hW:1< W) (hu:0< u) (hbudget:u*Real.log (2*(N:ℝ))< Real.log W):
    df (W^(1/u)) N<1:=by
  unfold df
  apply (div_lt_one (Real.log_pos (d16 W u hW hu))).mpr
  rw [d17 W u (lt_trans zero_lt_one hW)]
  exact (lt_div_iff₀ hu).mpr (by simpa only [mul_comm] using hbudget)
theorem d3e (W u:ℝ) (hW:1< W) (hu:0< u):
    Real.log (⌈W^(1/u)⌉₊:ℝ)≤ Real.log 2+Real.log W/u:=by
  have hY:1< W^(1/u):=d16 W u hW hu
  have hY0:0≤ W^(1/u):=le_trans zero_le_one hY.le
  have hlow:W^(1/u)≤(⌈W^(1/u)⌉₊:ℝ):=Nat.le_ceil _
  have hpos:0<(⌈W^(1/u)⌉₊:ℝ):=(lt_trans zero_lt_one hY).trans_le hlow
  have hhi:(⌈W^(1/u)⌉₊:ℝ)≤2*W^(1/u):=by
    have h:=Nat.ceil_lt_add_one hY0
    linarith
  have h:=Real.log_le_log hpos hhi
  rwa [Real.log_mul (by norm_num:(2:ℝ)≠0)
    (ne_of_gt (lt_trans zero_lt_one hY)),d17 W u (lt_trans zero_lt_one hW)] at h
theorem d1b (K x u beta:ℝ) (hb:0< beta) (hx:0≤ x) (hu:0< u)
    (hK:beta*K≤ x) (hU:1+1/beta≤ u):(K+x)/u≤ x:=by
  have hBU:beta+1≤ u*beta:=by
    have h:=mul_le_mul_of_nonneg_right hU hb.le
    have hid:(1+1/beta)*beta=beta+1:=by field_simp [ne_of_gt hb]
    rwa [hid] at h
  apply (div_le_iff₀ hu).mpr
  apply (mul_le_mul_iff_of_pos_right hb).mp
  have hmul:=mul_le_mul_of_nonneg_right hBU hx
  nlinarith
theorem d3d (W u K beta:ℝ) (R:ℕ) (hW:1< W) (hu:0< u)
    (hR:0< R) (hb:0< beta) (hK:beta*K≤ Real.log (R:ℝ))
    (hU:1+1/beta≤ u) (hlogW:Real.log W≤ K+Real.log (R:ℝ)):
    ⌈W^(1/u)⌉₊≤ R:=by
  apply Nat.ceil_le.mpr
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (lt_trans zero_lt_one hW) _)
    (by exact_mod_cast hR)).mp
  rw [d17 W u (lt_trans zero_lt_one hW)]
  exact (div_le_div_of_nonneg_right hlogW hu.le).trans
    (d1b K (Real.log (R:ℝ)) u beta hb (Real.log_natCast_nonneg R) hu hK hU)
end N9c

namespace Nde
open Finset
def d2f9 (Q:Finset ℕ) (n:ℕ):ℕ:=
  (n.primeFactorsList.filter (fun p=> p∈Q)).prod
def d2bd (Q:Finset ℕ) (n:ℕ):ℕ:=
  (n.primeFactorsList.filter (fun p=> p∉Q)).prod
theorem d259 (Q:Finset ℕ) (n:ℕ) (hn:n≠0):
    d2f9 Q n*d2bd Q n=n:=by
  have h:=List.prod_map_filter_mul_prod_map_filter_not
    (fun p:ℕ=> p∈Q) (fun p:ℕ=> p) n.primeFactorsList
  simpa only [List.map_id_fun',id_eq,d2f9,d2bd,Nat.prod_primeFactorsList hn] using h
theorem d2fb (Q:Finset ℕ) (n:ℕ):
    d2f9 Q n∈Nat.factoredNumbers Q:=Nat.prod_mem_factoredNumbers Q n
theorem d2bf (Q:Finset ℕ) (n:ℕ):
    d2bd Q n∈Nat.factoredNumbers (n.primeFactors\Q):=by
  have he:n.primeFactorsList.filter (fun p=> p∈n.primeFactors\Q)=
      n.primeFactorsList.filter (fun p=> p∉Q):=by
    apply List.filter_congr
    intro p hp
    have hpF:p∈n.primeFactors:=Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hp
    simp only [mem_sdiff,hpF,true_and]
  simpa only [he,d2bd] using Nat.prod_mem_factoredNumbers (n.primeFactors\Q) n
theorem d2fc (Q:Finset ℕ) (n:ℕ):0< d2f9 Q n:=
  Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers (d2fb Q n))
theorem d2fa (Q:Finset ℕ) (n:ℕ) (hn:n≠0):d2f9 Q n∣n:=
  ⟨d2bd Q n,(d259 Q n hn).symm⟩
theorem d2be (Q:Finset ℕ) (n:ℕ) (hn:n≠0):d2bd Q n∣n:=by
  refine ⟨d2f9 Q n,?_⟩
  simpa only [Nat.mul_comm] using (d259 Q n hn).symm
theorem d2c0 (Q:Finset ℕ) (d n:ℕ) (hdn:d∣n) (hn:n≠0):
    d2bd Q d∈Nat.factoredNumbers (n.primeFactors\Q):=by
  apply Nat.factoredNumbers_mono ?_ (d2bf Q d)
  intro p hp
  exact mem_sdiff.mpr ⟨Nat.primeFactors_mono hdn hn (mem_sdiff.mp hp).1,
    (mem_sdiff.mp hp).2⟩
theorem d2b3 (Q D A B:Finset ℕ) (W:ℝ)
    (hD:∀d∈D,d≠0) (hW:∀d∈D,W<(d:ℝ))
    (hA:∀d∈D,d2f9 Q d∈A) (hB:∀d∈D,d2bd Q d∈B):
    (∑d∈D,1/(d:ℝ))≤∑a∈A,(1/(a:ℝ))*
      (∑b∈B.filter (fun b:ℕ=> W/(a:ℝ)<(b:ℝ)),1/(b:ℝ)):=by
  classical
  let f:ℕ→(Σ_:ℕ,ℕ):=fun d=>⟨d2f9 Q d,d2bd Q d⟩
  let E:Finset (Σ_:ℕ,ℕ):=A.sigma
    (fun a=> B.filter (fun b:ℕ=> W/(a:ℝ)<(b:ℝ)))
  let d3ba:(Σ_:ℕ,ℕ)→ℝ:=fun x=>1/((x.1:ℝ)*(x.2:ℝ))
  have hinj:Set.InjOn f (↑D):=by
    intro d hd e he hde
    have h:=congrArg (fun z:(Σ_:ℕ,ℕ)=> z.1*z.2) hde
    change d2f9 Q d*d2bd Q d=d2f9 Q e*d2bd Q e at h
    rwa [d259 Q d (hD d hd),d259 Q e (hD e he)] at h
  have hsub:D.image f⊆E:=by
    intro x hx
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hx
    apply mem_sigma.mpr
    refine ⟨hA d hd,mem_filter.mpr ⟨hB d hd,?_⟩⟩
    have ha:0<(d2f9 Q d:ℝ):=by exact_mod_cast d2fc Q d
    apply (div_lt_iff₀ ha).mpr
    have he:(d:ℝ)=(d2bd Q d:ℝ)*(d2f9 Q d:ℝ):=by
      exact_mod_cast (by simpa only [Nat.mul_comm] using (d259 Q d (hD d hd)).symm)
    rw [←he]
    exact hW d hd
  calc
    _=∑x∈D.image f,d3ba x:=by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro d hd
      change 1/(d:ℝ)=1/((d2f9 Q d:ℝ)*(d2bd Q d:ℝ))
      rw [←Nat.cast_mul,d259 Q d (hD d hd)]
    _≤∑x∈E,d3ba x:=sum_le_sum_of_subset_of_nonneg hsub
      (fun x hx hnot=> one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    _=∑a∈A,(1/(a:ℝ))*
        (∑b∈B.filter (fun b:ℕ=> W/(a:ℝ)<(b:ℝ)),1/(b:ℝ)):=by
      change (∑x∈A.sigma (fun a=> B.filter (fun b:ℕ=> W/(a:ℝ)<(b:ℝ))),d3ba x)=_
      rw [sum_sigma]
      apply sum_congr rfl
      intro a ha
      rw [mul_sum]
      apply sum_congr rfl
      intro b hb
      dsimp [d3ba]
      rw [one_div_mul_one_div]
end Nde

namespace Ndd
open Finset
theorem d89:
    ∀l:List ℕ,∀R y:ℕ,(∀p∈l,0< p ∧ p≤ y)→0< y→y≤ R→R< l.prod→
      ∃pre suf:List ℕ,l=pre++suf ∧ R< y*pre.prod ∧ pre.prod≤ R:=by
  intro l
  induction l with
  | nil=>
    intro R y hall hy hyR hp
    simp only [List.prod_nil] at hp
    omega
  | cons p l ih=>
    intro R y hall hy hyR hp
    have hpL:0< p ∧ p≤ y:=hall p (by simp)
    by_cases hcut:R< y*p
    · refine ⟨[p],l,by simp,?_,?_⟩
      · simpa using hcut
      · simpa using hpL.2.trans hyR
    · have hpy:y*p≤ R:=le_of_not_gt hcut
      have hyDiv:y≤ R/p:=(Nat.le_div_iff_mul_le hpL.1).mpr hpy
      have hrest:R/p< l.prod:=(Nat.div_lt_iff_lt_mul hpL.1).mpr (by
        simpa only [List.prod_cons,Nat.mul_comm] using hp)
      obtain ⟨pre,suf,he,hcross,hsize⟩:=ih (R/p) y
        (fun q hq=> hall q (List.mem_cons_of_mem p hq)) hy hyDiv hrest
      refine ⟨p::pre,suf,by simp [he],?_,?_⟩
      · have h:R<(y*pre.prod)*p:=(Nat.div_lt_iff_lt_mul hpL.1).mp hcross
        simpa only [List.prod_cons,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using h
      · calc
          (p::pre).prod=p*pre.prod:=by simp
          _≤ p*(R/p):=Nat.mul_le_mul_left p hsize
          _≤ R:=by simpa only [Nat.mul_comm] using Nat.div_mul_le_self R p
theorem d338 (Q:Finset ℕ) (d R y:ℕ)
    (hy:0< y) (hyR:y≤ R) (hd:d∈Nat.factoredNumbers Q)
    (hQ:∀p∈Q,p≤ y) (hRd:R< d):
    ∃s:ℕ,s∣d ∧ s∈Nat.factoredNumbers Q ∧ R< y*s ∧ s≤ R:=by
  have hd0:d≠0:=(Nat.mem_factoredNumbers.mp hd).1
  have hfac:∀p∈d.primeFactorsList,0< p ∧ p≤ y:=by
    intro p hp
    exact ⟨(Nat.prime_of_mem_primeFactorsList hp).pos,
      hQ p ((Nat.mem_factoredNumbers.mp hd).2 p hp)⟩
  have hprod:d.primeFactorsList.prod=d:=Nat.prod_primeFactorsList hd0
  obtain ⟨pre,suf,he,hcut,hsize⟩:=d89 d.primeFactorsList R y hfac hy hyR (by rwa [hprod])
  have hdiv:pre.prod∣d:=by
    refine ⟨suf.prod,?_⟩
    rw [←hprod,he,List.prod_append]
  exact ⟨pre.prod,hdiv,Nat.mem_factoredNumbers_of_dvd hd hdiv,hcut,hsize⟩
end Ndd

namespace N2f
open Finset
theorem d46 (D S:Finset ℕ) (n:ℕ) (hn:n≠0) (W:ℝ)
    (hD:∀d∈D,d∣n) (hW:∀d∈D,W<(d:ℝ))
    (hstop:∀d∈D,∃s∈S,0< s ∧ s∣d):
    (∑d∈D,1/(d:ℝ))≤∑s∈S.filter (fun s=> s∣n),(1/(s:ℝ))*
      (∑e∈(n/s).divisors.filter (fun e:ℕ=> W/(s:ℝ)<(e:ℝ)),1/(e:ℝ)):=by
  classical
  let selected:ℕ→ℕ:=fun d=> if hd:d∈D then Classical.choose (hstop d hd) else 1
  have hsel:∀d∈D,selected d∈S ∧ 0< selected d ∧ selected d∣d:=by
    intro d hd
    simpa only [selected,dif_pos hd] using Classical.choose_spec (hstop d hd)
  have hprod:∀d∈D,selected d*(d/selected d)=d:=by
    intro d hd
    simpa only [Nat.mul_comm] using Nat.div_mul_cancel (hsel d hd).2.2
  let f:ℕ→(Σ_:ℕ,ℕ):=fun d=>⟨selected d,d/selected d⟩
  let E:Finset (Σ_:ℕ,ℕ):=(S.filter (fun s=> s∣n)).sigma
    (fun s=>(n/s).divisors.filter (fun e:ℕ=> W/(s:ℝ)<(e:ℝ)))
  let d3ba:(Σ_:ℕ,ℕ)→ℝ:=fun z=>1/((z.1:ℝ)*(z.2:ℝ))
  have hinj:Set.InjOn f (↑D):=by
    intro d hd e he hde
    have h:=congrArg (fun z:(Σ_:ℕ,ℕ)=> z.1*z.2) hde
    change selected d*(d/selected d)=selected e*(e/selected e) at h
    rwa [hprod d hd,hprod e he] at h
  have hsub:D.image f⊆E:=by
    intro z hz
    obtain ⟨d,hd,rfl⟩:=mem_image.mp hz
    have hsN:selected d∣n:=dvd_trans (hsel d hd).2.2 (hD d hd)
    have hnq:n/selected d≠0:=by
      apply Nat.ne_of_gt
      exact Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hsN) (hsel d hd).2.1
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨(hsel d hd).1,hsN⟩,mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_div (hsel d hd).2.2 (hD d hd),hnq⟩
    · have hsR:0<(selected d:ℝ):=by exact_mod_cast (hsel d hd).2.1
      apply (div_lt_iff₀ hsR).mpr
      have he:((d/selected d:ℕ):ℝ)*(selected d:ℝ)=(d:ℝ):=by
        exact_mod_cast Nat.div_mul_cancel (hsel d hd).2.2
      change W<((d/selected d:ℕ):ℝ)*(selected d:ℝ)
      rw [he]
      exact hW d hd
  calc
    _=∑z∈D.image f,d3ba z:=by
      rw [sum_image hinj]
      apply sum_congr rfl
      intro d hd
      change 1/(d:ℝ)=1/((selected d:ℝ)*((d/selected d:ℕ):ℝ))
      rw [←Nat.cast_mul,hprod d hd]
    _≤∑z∈E,d3ba z:=sum_le_sum_of_subset_of_nonneg hsub
      (fun z hz hnot=> one_div_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    _=∑s∈S.filter (fun s=> s∣n),(1/(s:ℝ))*
        (∑e∈(n/s).divisors.filter (fun e:ℕ=> W/(s:ℝ)<(e:ℝ)),1/(e:ℝ)):=by
      rw [show E=(S.filter (fun s=> s∣n)).sigma
        (fun s=>(n/s).divisors.filter (fun e:ℕ=> W/(s:ℝ)<(e:ℝ))) from rfl,sum_sigma]
      apply sum_congr rfl
      intro s hs
      rw [mul_sum]
      apply sum_congr rfl
      intro e he
      dsimp [d3ba]
      rw [one_div_mul_one_div]
end N2f

namespace N76
open Finset Nde Ndd
  N2f Na1
noncomputable def d335 (Q:Finset ℕ) (R y:ℕ):Finset ℕ:=by
  classical
  exact (range (R+1)).filter (fun s=> s∈Nat.factoredNumbers Q ∧ R< y*s)
theorem d337 (Q:Finset ℕ) (R y s:ℕ) (hs:s∈d335 Q R y):0< s:=by
  exact Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers (mem_filter.mp hs).2.1)
theorem d1cc (Q:Finset ℕ) (n R y:ℕ) (W:ℝ)
    (hn:n≠0) (hy:0< y) (hyR:y≤ R) (hQ:∀p∈Q,p≤ y):
    (∑d∈n.divisors.filter (fun d:ℕ=> W<(d:ℝ) ∧ R< d2f9 Q d),1/(d:ℝ))≤
      ∑s∈(d335 Q R y).filter (fun s=> s∣n),(1/(s:ℝ))*d2da (n/s) (W/(s:ℝ)):=by
  classical
  apply d46 _ (d335 Q R y) n hn W
    (fun d hd=>(Nat.mem_divisors.mp (mem_filter.mp hd).1).1)
    (fun d hd=>(mem_filter.mp hd).2.1)
  intro d hd
  have hdD:d∈n.divisors:=(mem_filter.mp hd).1
  have hd0:d≠0:=ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp hdD).1
  obtain ⟨s,hsd,hsQ,hcross,hsR⟩:=d338 Q (d2f9 Q d) R y
    hy hyR (d2fb Q d) hQ (mem_filter.mp hd).2.2
  have hsS:s∈d335 Q R y:=mem_filter.mpr ⟨mem_range.mpr (by omega),hsQ,hcross⟩
  exact ⟨s,hsS,d337 Q R y s hsS,dvd_trans hsd (d2fa Q d hd0)⟩
end N76

namespace N9b
open Finset N97 Nd1
theorem d244 (A:Finset ℕ) (q e R:ℕ)
    (hq:0< q) (he:0< e) (hcop:∀n∈A,n.Coprime q)
    (hmod:∀x∈A,∀y∈A,x≡y [MOD q])
    (hspan:∀x∈A,∀y∈A,((x:ℤ)-(y:ℤ)).natAbs≤ q*R):
    ((A.filter (fun n=> e∣n)).card:ℝ)≤2*(R:ℝ)/(e:ℝ)+1:=by
  classical
  let S:=A.filter (fun n=> e∣n)
  by_cases hS:S.Nonempty
  · obtain ⟨z,hz⟩:=hS
    obtain ⟨hzA,hez⟩:=mem_filter.mp hz
    have hc:q.Coprime e:=((hcop z hzA).coprime_dvd_left hez).symm
    let f:ℕ→ℤ:=fun n=>(n:ℤ)-(z:ℤ)
    have hb:∀n∈S,(f n).natAbs≤ q*R:=by
      intro n hn
      exact hspan n (mem_filter.mp hn).1 z hzA
    have hs:∀x∈S,∀y∈S,x≠y→q*e≤(f x-f y).natAbs:=by
      intro x hx y hy hne
      obtain ⟨hxA,hxe⟩:=mem_filter.mp hx
      obtain ⟨hyA,hye⟩:=mem_filter.mp hy
      have hid:f x-f y=(x:ℤ)-(y:ℤ):=by dsimp [f];ring
      rw [hid]
      exact d70 q e x y hc (hmod x hxA y hyA) hxe hye hne
    have h:=d2ff S f (q*R) (q*e) (Nat.mul_pos hq he) hb hs
    have hqR:(q:ℝ)≠0:=by exact_mod_cast ne_of_gt hq
    have heR:(e:ℝ)≠0:=by exact_mod_cast ne_of_gt he
    have hid:2*((q:ℝ)*(R:ℝ))/((q:ℝ)*(e:ℝ))+1=2*(R:ℝ)/(e:ℝ)+1:=by
      field_simp [hqR,heR]
      <;> ring
    simpa only [Nat.cast_mul,hid] using h
  · have hem:S=∅:=not_nonempty_iff_eq_empty.mp hS
    change (S.card:ℝ)≤ _
    rw [hem]
    simp only [card_empty,Nat.cast_zero]
    positivity
theorem d247 (A:Finset ℕ) (q e R:ℕ)
    (hq:0< q) (he:0< e) (heR:e≤ R) (hcop:∀n∈A,n.Coprime q)
    (hmod:∀x∈A,∀y∈A,x≡y [MOD q])
    (hspan:∀x∈A,∀y∈A,((x:ℤ)-(y:ℤ)).natAbs≤ q*R):
    ((A.filter (fun n=> e∣n)).card:ℝ)≤3*(R:ℝ)/(e:ℝ):=by
  have hePos:0<(e:ℝ):=by exact_mod_cast he
  have hR:1≤(R:ℝ)/(e:ℝ):=(one_le_div hePos).mpr (by exact_mod_cast heR)
  have h:=d244 A q e R hq he hcop hmod hspan
  have htwo:2*(R:ℝ)/(e:ℝ)=2*((R:ℝ)/(e:ℝ)):=by ring
  have hthree:3*(R:ℝ)/(e:ℝ)=3*((R:ℝ)/(e:ℝ)):=by ring
  rw [htwo] at h
  rw [hthree]
  linarith
end N9b

namespace N30
open Finset N43
theorem d2b0 (d Y alpha:ℝ) (hd:0< d) (hY:0< Y)
    (hYd:Y≤ d) (ha:0≤ alpha):
    1/d≤ Y^(-alpha)*d^(alpha-1):=by
  have hp:Y^alpha≤ d^alpha:=Real.rpow_le_rpow hY.le hYd ha
  have hm:=mul_le_mul_of_nonneg_left hp (one_div_nonneg.mpr hd.le)
  calc
    1/d≤(d^alpha/d)/(Y^alpha):=by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hY alpha)).mpr
      calc
        (1/d)*Y^alpha≤(1/d)*d^alpha:=hm
        _=d^alpha/d:=by ring
    _=Y^(-alpha)*d^(alpha-1):=by
      rw [Real.rpow_neg hY.le,Real.rpow_sub_one (ne_of_gt hd)]
      ring
theorem db8 (n:ℕ) (Y alpha:ℝ) (hY:0< Y) (ha:0≤ alpha):
    (∑d∈n.divisors.filter (fun d:ℕ=> Y<(d:ℝ)),1/(d:ℝ))≤
      Y^(-alpha)*(∑d∈n.divisors,(d:ℝ)^(alpha-1)):=by
  calc
    _≤∑d∈n.divisors.filter (fun d:ℕ=> Y<(d:ℝ)),Y^(-alpha)*(d:ℝ)^(alpha-1):=by
      apply sum_le_sum
      intro d hd
      have hYd:Y<(d:ℝ):=(mem_filter.mp hd).2
      exact d2b0 (d:ℝ) Y alpha (hY.trans hYd) hY hYd.le ha
    _=Y^(-alpha)*(∑d∈n.divisors.filter (fun d:ℕ=> Y<(d:ℝ)),(d:ℝ)^(alpha-1)):=by
      rw [mul_sum]
    _≤ Y^(-alpha)*(∑d∈n.divisors,(d:ℝ)^(alpha-1)):=by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hY.le _)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun d hd hnot=> Real.rpow_nonneg (Nat.cast_nonneg _) _)
theorem dba (n:ℕ) (hn:n≠0) (Y alpha:ℝ)
    (hY:0< Y) (ha:0≤ alpha) (ha1:alpha<1):
    (∑d∈n.divisors.filter (fun d:ℕ=> Y<(d:ℝ)),1/(d:ℝ))≤
      Y^(-alpha)*(∏p∈n.primeFactors,(1-(p:ℝ)^(alpha-1))⁻¹):=by
  exact (db8 n Y alpha hY ha).trans
    (mul_le_mul_of_nonneg_left (db9 n hn (alpha-1) (by linarith))
      (Real.rpow_nonneg hY.le _))
end N30

namespace Ndb
open Finset N2 N9b N30
noncomputable def d2d4 (Q:Finset ℕ) (n:ℕ):Finset ℕ:=by
  classical
  exact n.divisors.filter (fun d=> d∈Nat.factoredNumbers (n.primeFactors\Q))
theorem d2d5 (Q:Finset ℕ) (n N:ℕ) (Y epsilon:ℝ)
    (hcard:(n.primeFactors\Q).card≤ N) (hY:0< Y) (heps:0< epsilon)
    (hlower:∀p∈n.primeFactors\Q,Y≤(p:ℝ))
    (hbudget:(N:ℝ)*Y^(-epsilon)≤1/2):
    (∑d∈d2d4 Q n,(d:ℝ)^(-epsilon))≤ Real.exp 1:=by
  apply d2d7 (n.primeFactors\Q) (d2d4 Q n)
    (fun p hp=> Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1)
    (fun d hd=>(mem_filter.mp hd).2) N hcard Y epsilon hY heps hlower hbudget
theorem d11c (D:Finset ℕ) (X alpha E:ℝ)
    (hX:0< X) (ha:0≤ alpha) (hD:∀d∈D,0< d)
    (hE:(∑d∈D,(d:ℝ)^(alpha-1))≤ E):
    (∑d∈D.filter (fun d:ℕ=> X<(d:ℝ)),1/(d:ℝ))≤ X^(-alpha)*E:=by
  calc
    _≤∑d∈D.filter (fun d:ℕ=> X<(d:ℝ)),X^(-alpha)*(d:ℝ)^(alpha-1):=by
      apply sum_le_sum
      intro d hd
      exact d2b0 (d:ℝ) X alpha (by exact_mod_cast hD d (mem_filter.mp hd).1)
        hX (mem_filter.mp hd).2.le ha
    _=X^(-alpha)*(∑d∈D.filter (fun d:ℕ=> X<(d:ℝ)),(d:ℝ)^(alpha-1)):=by rw [mul_sum]
    _≤ X^(-alpha)*(∑d∈D,(d:ℝ)^(alpha-1)):=by
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d hd hn=> Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (Real.rpow_nonneg hX.le _)
    _≤ X^(-alpha)*E:=mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg hX.le _)
theorem d329 (s R:ℕ) (W alpha E:ℝ)
    (hs:0< s) (hW:0< W) (ha:alpha≤1) (hE:0≤ E):
    (3*(R:ℝ)/(s:ℝ))*((1/(s:ℝ))*((W/(s:ℝ))^(-alpha)*E))≤
      (3*E*(R:ℝ)*W^(-alpha))*(1/(s:ℝ)):=by
  have hs0:0<(s:ℝ):=by exact_mod_cast hs
  have hs1:(1:ℝ)≤ s:=by exact_mod_cast hs
  have hpow:(s:ℝ)^(alpha-2)≤1/(s:ℝ):=by
    calc
      _≤(s:ℝ)^(-1:ℝ):=Real.rpow_le_rpow_of_exponent_le hs1 (by linarith)
      _=1/(s:ℝ):=by rw [Real.rpow_neg_one,one_div]
  have hid:(3*(R:ℝ)/(s:ℝ))*((1/(s:ℝ))*((W/(s:ℝ))^(-alpha)*E))=
      (3*E*(R:ℝ)*W^(-alpha))*(s:ℝ)^(alpha-2):=by
    rw [Real.div_rpow hW.le hs0.le,Real.rpow_neg hs0.le,
      Real.rpow_sub hs0 alpha 2,Real.rpow_two]
    field_simp
    <;> ring
  rw [hid]
  apply mul_le_mul_of_nonneg_left hpow
  positivity
theorem d331 (A S:Finset ℕ) (D:ℕ→Finset ℕ)
    (q R:ℕ) (W alpha E:ℝ) (hq:0< q) (hW:0< W)
    (ha0:0≤ alpha) (ha1:alpha≤1) (hE0:0≤ E)
    (hS:∀s∈S,0< s ∧ s≤ R) (hcop:∀n∈A,n.Coprime q)
    (hmod:∀x∈A,∀y∈A,x≡y [MOD q])
    (hspan:∀x∈A,∀y∈A,((x:ℤ)-(y:ℤ)).natAbs≤ q*R)
    (hD:∀n∈A,∀d∈D n,0< d)
    (hE:∀n∈A,(∑d∈D n,(d:ℝ)^(alpha-1))≤ E):
    (∑s∈S,∑n∈A.filter (fun n=> s∣n),(1/(s:ℝ))*
      (∑d∈(D n).filter (fun d:ℕ=> W/(s:ℝ)<(d:ℝ)),1/(d:ℝ)))≤
      (3*E*(R:ℝ)*W^(-alpha))*(∑s∈S,1/(s:ℝ)):=by
  classical
  calc
    _≤∑s∈S,(3*(R:ℝ)/(s:ℝ))*((1/(s:ℝ))*((W/(s:ℝ))^(-alpha)*E)):=by
      apply sum_le_sum
      intro s hs
      have hs0:0<(s:ℝ):=by exact_mod_cast (hS s hs).1
      have hc:=d247 A q s R hq (hS s hs).1 (hS s hs).2 hcop hmod hspan
      calc
        _≤∑n∈A.filter (fun n=> s∣n),(1/(s:ℝ))*((W/(s:ℝ))^(-alpha)*E):=by
          apply sum_le_sum
          intro n hn
          exact mul_le_mul_of_nonneg_left
            (d11c (D n) (W/(s:ℝ)) alpha E (div_pos hW hs0) ha0
              (hD n (mem_filter.mp hn).1) (hE n (mem_filter.mp hn).1))
            (one_div_nonneg.mpr hs0.le)
        _=((A.filter (fun n=> s∣n)).card:ℝ)*
            ((1/(s:ℝ))*((W/(s:ℝ))^(-alpha)*E)):=by simp
        _≤(3*(R:ℝ)/(s:ℝ))*((1/(s:ℝ))*((W/(s:ℝ))^(-alpha)*E)):=by
          apply mul_le_mul_of_nonneg_right hc
          positivity
    _≤∑s∈S,(3*E*(R:ℝ)*W^(-alpha))*(1/(s:ℝ)):=by
      exact sum_le_sum (fun s hs=> d329 s R W alpha E (hS s hs).1 hW ha1 hE0)
    _=(3*E*(R:ℝ)*W^(-alpha))*(∑s∈S,1/(s:ℝ)):=by rw [mul_sum]
end Ndb

namespace N9a
open Finset Nde Ndb N76
  Na1 N9e
noncomputable def d323 (Q:Finset ℕ) (R:ℕ):Finset ℕ:=by
  classical
  exact (range (R+1)).filter (fun s=> s∈Nat.factoredNumbers Q)
noncomputable def d322 (Q:Finset ℕ) (n R:ℕ) (W:ℝ):ℝ:=by
  classical
  exact ∑d∈n.divisors.filter (fun d:ℕ=> W<(d:ℝ) ∧ d2f9 Q d≤ R),1/(d:ℝ)
noncomputable def d1c5 (Q:Finset ℕ) (n R:ℕ) (W:ℝ):ℝ:=by
  classical
  exact ∑d∈n.divisors.filter (fun d:ℕ=> W<(d:ℝ) ∧ R< d2f9 Q d),1/(d:ℝ)
theorem d325 (Q:Finset ℕ) (R s:ℕ) (hs:s∈d323 Q R):
    0< s ∧ s≤ R:=by
  obtain ⟨hsRange,hsQ⟩:=mem_filter.mp hs
  exact ⟨Nat.pos_of_ne_zero (Nat.ne_zero_of_mem_factoredNumbers hsQ),
    Nat.le_of_lt_succ (mem_range.mp hsRange)⟩
theorem d2e0 (Q:Finset ℕ) (n R:ℕ) (W:ℝ):
    d2da n W=d322 Q n R W+d1c5 Q n R W:=by
  classical
  simp only [d2da,d322,d1c5,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  by_cases hw:W<(d:ℝ)
  · by_cases hs:d2f9 Q d≤ R
    · simp [hw,hs,not_lt.mpr hs]
    · simp [hw,hs,lt_of_not_ge hs]
  · simp [hw]
theorem d330 (Q:Finset ℕ) (n R:ℕ) (W:ℝ) (hn:n≠0):
    d322 Q n R W≤∑s∈(d323 Q R).filter (fun s=> s∣n),(1/(s:ℝ))*
      (∑d∈(d2d4 Q n).filter (fun d:ℕ=> W/(s:ℝ)<(d:ℝ)),1/(d:ℝ)):=by
  classical
  apply d2b3 Q _ _ _ W
  · intro d hd
    exact ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  · intro d hd
    exact (mem_filter.mp hd).2.1
  · intro d hd
    have hdD:d∈n.divisors:=(mem_filter.mp hd).1
    have hd0:d≠0:=ne_zero_of_dvd_ne_zero hn (Nat.mem_divisors.mp hdD).1
    apply mem_filter.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hd).2.2),
      d2fb Q d⟩,?_⟩
    exact dvd_trans (d2fa Q d hd0) (Nat.mem_divisors.mp hdD).1
  · intro d hd
    have hdD:d∈n.divisors:=(mem_filter.mp hd).1
    have hdn:d∣n:=(Nat.mem_divisors.mp hdD).1
    have hd0:d≠0:=ne_zero_of_dvd_ne_zero hn hdn
    apply mem_filter.mpr
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_trans (d2be Q d hd0) hdn,hn⟩,
      d2c0 Q d n hdn hn⟩
theorem d115 {A S:Finset ℕ} (F:ℕ→ℕ→ℝ):
    (∑n∈A,∑s∈S.filter (fun s=> s∣n),F s n)=
      ∑s∈S,∑n∈A.filter (fun n=> s∣n),F s n:=by
  simp only [sum_filter]
  exact sum_comm
theorem d246 (Q A:Finset ℕ) (R:ℕ) (W:ℝ) (hpos:∀n∈A,0< n):
    (∑n∈A,d322 Q n R W)≤∑s∈d323 Q R,
      ∑n∈A.filter (fun n=> s∣n),(1/(s:ℝ))*
        (∑d∈(d2d4 Q n).filter (fun d:ℕ=> W/(s:ℝ)<(d:ℝ)),1/(d:ℝ)):=by
  calc
    _≤∑n∈A,∑s∈(d323 Q R).filter (fun s=> s∣n),(1/(s:ℝ))*
        (∑d∈(d2d4 Q n).filter (fun d:ℕ=> W/(s:ℝ)<(d:ℝ)),1/(d:ℝ)):=
      sum_le_sum (fun n hn=> d330 Q n R W (ne_of_gt (hpos n hn)))
    _=_:=d115 _
theorem d245 (Q A:Finset ℕ) (R y:ℕ) (W:ℝ)
    (hpos:∀n∈A,0< n) (hy:0< y) (hyR:y≤ R) (hQ:∀p∈Q,p≤ y):
    (∑n∈A,d1c5 Q n R W)≤∑s∈d335 Q R y,
      (1/(s:ℝ))*d23e (db7 A s) (W/(s:ℝ)):=by
  classical
  calc
    _≤∑n∈A,∑s∈(d335 Q R y).filter (fun s=> s∣n),(1/(s:ℝ))*d2da (n/s) (W/(s:ℝ)):=
      sum_le_sum (fun n hn=> d1cc Q n R y W
        (ne_of_gt (hpos n hn)) hy hyR hQ)
    _=∑s∈d335 Q R y,∑n∈A.filter (fun n=> s∣n),(1/(s:ℝ))*d2da (n/s) (W/(s:ℝ)):=
      d115 _
    _=∑s∈d335 Q R y,(1/(s:ℝ))*d23e (db7 A s) (W/(s:ℝ)):=by
      apply sum_congr rfl
      intro s hs
      rw [←mul_sum,d292]
theorem d184 (R s:ℕ) (T:ℝ) (hs:0< s) (hsR:s≤ R) (hT:0≤ T):
    (T/2)*(R/s+1:ℕ)≤ T*(R:ℝ)/(s:ℝ):=by
  have hs0:0<(s:ℝ):=by exact_mod_cast hs
  have hdiv:((R/s:ℕ):ℝ)≤(R:ℝ)/(s:ℝ):=by
    apply (le_div_iff₀ hs0).mpr
    exact_mod_cast Nat.div_mul_le_self R s
  have hR:1≤(R:ℝ)/(s:ℝ):=(one_le_div hs0).mpr (by exact_mod_cast hsR)
  have hscale:(R/s+1:ℕ)≤2*((R:ℝ)/(s:ℝ)):=by push_cast;linarith
  have h:=mul_le_mul_of_nonneg_left hscale (by linarith:0≤ T/2)
  have hid:(T/2)*(2*((R:ℝ)/(s:ℝ)))=T*(R:ℝ)/(s:ℝ):=by ring
  exact h.trans_eq hid
theorem d11e (Q A:Finset ℕ) (q R y N:ℕ) (T Y epsilon:ℝ)
    (hq:0< q) (hy:0< y) (hyR:y≤ R) (hT:0< T) (hY:0< Y)
    (heps0:0< epsilon) (heps1:epsilon≤1) (hQ:∀p∈Q,p≤ y)
    (hpos:∀n∈A,0< n) (hcop:∀n∈A,n.Coprime q)
    (hmod:∀x∈A,∀z∈A,x≡z [MOD q])
    (hspan:∀x∈A,∀z∈A,((x:ℤ)-(z:ℤ)).natAbs≤ q*R)
    (hcard:∀n∈A,(n.primeFactors\Q).card≤ N)
    (hlower:∀n∈A,∀p∈n.primeFactors\Q,Y≤(p:ℝ))
    (hbudget:(N:ℝ)*Y^(-epsilon)≤1/2):
    d23e A (T*(R:ℝ))≤
      (3*Real.exp 1*(R:ℝ)*(T*(R:ℝ))^(-(1-epsilon)))*
        (∑s∈d323 Q R,1/(s:ℝ))+
      ∑s∈d335 Q R y,(1/(s:ℝ))*
        d23e (db7 A s) ((T/2)*(R/s+1:ℕ)):=by
  classical
  have hR:0< R:=lt_of_lt_of_le hy hyR
  have hW:0< T*(R:ℝ):=mul_pos hT (by exact_mod_cast hR)
  have hm:∀n∈A,(∑d∈d2d4 Q n,(d:ℝ)^((1-epsilon)-1))≤ Real.exp 1:=by
    intro n hn
    rw [show (1-epsilon)-1=-epsilon by ring]
    exact d2d5 Q n N Y epsilon (hcard n hn) hY heps0 (hlower n hn) hbudget
  have hsmall:(∑n∈A,d322 Q n R (T*(R:ℝ)))≤
      (3*Real.exp 1*(R:ℝ)*(T*(R:ℝ))^(-(1-epsilon)))*
        (∑s∈d323 Q R,1/(s:ℝ)):=by
    apply (d246 Q A R (T*(R:ℝ)) hpos).trans
    apply d331 A (d323 Q R) (d2d4 Q) q R
      (T*(R:ℝ)) (1-epsilon) (Real.exp 1) hq hW (by linarith) (by linarith)
      (Real.exp_nonneg _) (fun s hs=> d325 Q R s hs) hcop hmod hspan
    · intro n hn d hd
      exact Nat.pos_of_mem_divisors (mem_filter.mp hd).1
    · exact hm
  have hlarge:(∑n∈A,d1c5 Q n R (T*(R:ℝ)))≤
      ∑s∈d335 Q R y,(1/(s:ℝ))*
        d23e (db7 A s) ((T/2)*(R/s+1:ℕ)):=by
    apply (d245 Q A R y (T*(R:ℝ)) hpos hy hyR hQ).trans
    apply sum_le_sum
    intro s hs
    have hs0:0< s:=d337 Q R y s hs
    have hsR:s≤ R:=Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hs).1)
    apply mul_le_mul_of_nonneg_left _ (one_div_nonneg.mpr (Nat.cast_nonneg _))
    exact d23f _ _ _ (d184 R s T hs0 hsR hT.le)
  have he:d23e A (T*(R:ℝ))=
      (∑n∈A,d322 Q n R (T*(R:ℝ)))+(∑n∈A,d1c5 Q n R (T*(R:ℝ))):=by
    simp only [d23e,d2e0 Q _ R, sum_add_distrib]
  rw [he]
  exact add_le_add hsmall hlarge
end N9a

namespace N4b
open Finset N43 N38 N35
theorem d125 (Q S:Finset ℕ) (hQ:∀p∈Q,p.Prime)
    (hS:∀n∈S,n∈Nat.factoredNumbers Q):
    (∑n∈S,1/(n:ℝ))≤ Real.exp (2*(∑p∈Q,1/(p:ℝ))):=by
  have hfilter:Q.filter Nat.Prime=Q:=filter_eq_self.mpr hQ
  have h1:=d11a Q S (-1) (by norm_num) hS
  have h2:=d279 Q hQ (-1) (by norm_num)
  have hc:(1-(2:ℝ)⁻¹)⁻¹=2:=by norm_num
  simp only [Real.rpow_neg_one,hfilter,one_div] at h1
  simp only [Real.rpow_neg_one,hc,one_div] at h2
  simpa only [one_div] using h1.trans h2
theorem d126 (Q S:Finset ℕ) (b:ℕ) (hb:0< b)
    (hQ:∀p∈Q,p.Prime ∧ p≤2^b) (hS:∀n∈S,n∈Nat.factoredNumbers Q):
    (∑n∈S,1/(n:ℝ))≤ Real.exp 8*(b:ℝ)^8:=by
  have hp:∀p∈Q,p.Prime ∧ 2^1≤ p ∧ p≤2^b:=by
    intro p hp
    exact ⟨(hQ p hp).1,by simpa using (hQ p hp).1.two_le,(hQ p hp).2⟩
  have hH:=d272 1 b (by decide) Q hp
  have hE:Real.exp (2*(∑p∈Q,1/(p:ℝ)))≤ Real.exp (8*(1+Real.log (b:ℝ))):=by
    apply Real.exp_le_exp.mpr
    linarith
  have hbR:0<(b:ℝ):=by exact_mod_cast hb
  have hExp:Real.exp (8*Real.log (b:ℝ))=(Real.exp (Real.log (b:ℝ)))^8:=by
    simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log (b:ℝ)) 8
  have hid:Real.exp (8*(1+Real.log (b:ℝ)))=Real.exp 8*(b:ℝ)^8:=by
    rw [show 8*(1+Real.log (b:ℝ))=8+8*Real.log (b:ℝ) by ring,
      Real.exp_add,hExp,Real.exp_log hbR]
  exact (d125 Q S (fun p hp=>(hQ p hp).1) hS).trans
    (hE.trans_eq hid)
end N4b

namespace Na0
open Finset N9a N76 N4b
theorem d204 (R N:ℕ) (L:ℝ) (hR:0< R) (hL:0≤ L)
    (hlogR:Real.log (R:ℝ)≤2*L) (hN:4*L≤(N:ℝ)):R≤2^N:=by
  have hhalf:(1/2:ℝ)≤ Real.log 2:=by
    have h:=Real.one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)<2)
    norm_num at h
    exact h
  have hN0:0≤(N:ℝ):=Nat.cast_nonneg _
  have hlogcap:2*L≤(N:ℝ)*Real.log 2:=by
    have h:=mul_le_mul_of_nonneg_left hhalf hN0
    linarith
  have hreal:(R:ℝ)≤(2:ℝ)^N:=by
    apply (Real.log_le_log_iff (by exact_mod_cast hR) (pow_pos (by norm_num) N)).mp
    rw [Real.log_pow]
    exact hlogR.trans hlogcap
  exact_mod_cast hreal
theorem d339 (Q S:Finset ℕ) (R:ℕ) (L:ℝ)
    (hR:0< R) (hL:1≤ L) (hlogR:Real.log (R:ℝ)≤2*L)
    (hQ:∀p∈Q,p.Prime ∧ p≤ R) (hS:∀s∈S,s∈Nat.factoredNumbers Q):
    (∑s∈S,1/(s:ℝ))≤ Real.exp 8*(5*L)^8:=by
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hcap:R≤2^⌈4*L⌉₊:=d204 R ⌈4*L⌉₊ L hR hL0.le hlogR (Nat.le_ceil _)
  have h76:0<⌈4*L⌉₊:=Nat.ceil_pos.mpr (by positivity)
  have hmass:(∑s∈S,1/(s:ℝ))≤ Real.exp 8*(⌈4*L⌉₊:ℝ)^8:=
    d126 Q S ⌈4*L⌉₊ h76
      (fun p hp=>⟨(hQ p hp).1,(hQ p hp).2.trans hcap⟩) hS
  have hceil:(⌈4*L⌉₊:ℝ)≤5*L:=by
    have h:=Nat.ceil_lt_add_one (by positivity:0≤4*L)
    linarith
  exact hmass.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hceil 8) (Real.exp_nonneg _))
theorem d324 (Q:Finset ℕ) (R:ℕ) (L:ℝ)
    (hR:0< R) (hL:1≤ L) (hlogR:Real.log (R:ℝ)≤2*L)
    (hQ:∀p∈Q,p.Prime ∧ p≤ R):
    (∑s∈d323 Q R,1/(s:ℝ))≤ Real.exp 8*(5*L)^8:=by
  exact d339 Q _ R L hR hL hlogR hQ
    (fun s hs=>(mem_filter.mp hs).2)
theorem d336 (Q:Finset ℕ) (R y:ℕ) (L:ℝ)
    (hR:0< R) (hL:1≤ L) (hlogR:Real.log (R:ℝ)≤2*L)
    (hQ:∀p∈Q,p.Prime ∧ p≤ R):
    (∑s∈d335 Q R y,1/(s:ℝ))≤ Real.exp 8*(5*L)^8:=by
  exact d339 Q _ R L hR hL hlogR hQ
    (fun s hs=>(mem_filter.mp hs).2.1)
end Na0

namespace Na5
open Finset N19 N9a N9c
  Na0 N1 N2
  N76 Na1 N9e
theorem d258 (q X R:ℕ) (A:CongruencePacket q X R)
    (L T u:ℝ) (hq:0< q) (hL:1≤ L) (hT:0< T) (hu:0< u)
    (hTR:1< T*(R:ℝ)) (hlogR:Real.log (R:ℝ)≤2*L)
    (hlogn:∀n∈A.values,Real.log (n:ℝ)≤2*L)
    (hcut:⌈(T*(R:ℝ))^(1/u)⌉₊≤ R)
    (hbudget:u*Real.log (2*(⌈4*L⌉₊:ℝ))< Real.log (T*(R:ℝ))):
    let N:=⌈4*L⌉₊
    let y:=⌈(T*(R:ℝ))^(1/u)⌉₊
    let Q:=d26e y
    d23e A.values (T*(R:ℝ))≤
      (3*Real.exp 1*(Real.exp 8*(5*L)^8)/T)*Real.exp (u*Real.log (2*(N:ℝ)))+
      ∑s∈d335 Q R y,(1/(s:ℝ))*
        d23e (db7 A.values s) ((T/2)*(R/s+1:ℕ)):=by
  let N:ℕ:=⌈4*L⌉₊
  let W:ℝ:=T*(R:ℝ)
  let Y:ℝ:=W^(1/u)
  let y:ℕ:=⌈Y⌉₊
  let Q:Finset ℕ:=d26e y
  let epsilon:ℝ:=df Y N
  let M:ℝ:=Real.exp 8*(5*L)^8
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have h76:0< N:=Nat.ceil_pos.mpr (by positivity)
  have hY1:1< Y:=d16 W u hTR hu
  have hY0:0< Y:=lt_trans zero_lt_one hY1
  have hy:0< y:=Nat.ceil_pos.mpr hY0
  have hR:0< R:=hy.trans_le hcut
  have hR0:0<(R:ℝ):=by exact_mod_cast hR
  have he0:0< epsilon:=d13 Y N hY1 h76
  have he1:epsilon<1:=d14 W u N hTR hu hbudget
  have hB:(N:ℝ)*Y^(-epsilon)≤1/2:=(d10 Y N hY1 h76).le
  have hQy:∀p∈Q,p≤ y:=fun p hp=>(d26f y p hp).2
  have h84:∀p∈Q,p.Prime ∧ p≤ R:=by
    intro p hp
    exact ⟨(d26f y p hp).1,(hQy p hp).trans hcut⟩
  have hcard:∀n∈A.values,(n.primeFactors\Q).card≤ N:=by
    intro n hn
    exact d2d6 n Q (ne_of_gt (A.positive n hn)) L (hlogn n hn)
  have hlower:∀n∈A.values,∀p∈n.primeFactors\Q,Y≤(p:ℝ):=by
    intro n hn p hp
    have hpy:y< p:=d23d n y p hp
    exact (Nat.le_ceil Y).trans (by exact_mod_cast hpy.le)
  have hstep:=d11e Q A.values q R y N T Y epsilon hq hy hcut hT hY0
    he0 he1.le hQy A.positive A.coprime A.residue A.diameter hcard hlower hB
  have hmass:(∑s∈d323 Q R,1/(s:ℝ))≤ M:=
    d324 Q R L hR hL hlogR h84
  have hcoef:0≤3*Real.exp 1*(R:ℝ)*W^(-(1-epsilon)):=by positivity
  have hsmall:(3*Real.exp 1*(R:ℝ)*W^(-(1-epsilon)))*
      (∑s∈d323 Q R,1/(s:ℝ))≤
      (3*Real.exp 1*M/T)*Real.exp (u*Real.log (2*(N:ℝ))):=by
    calc
      _≤(3*Real.exp 1*(R:ℝ)*W^(-(1-epsilon)))*M:=mul_le_mul_of_nonneg_left hmass hcoef
      _=(3*Real.exp 1*M)*((R:ℝ)*W^(-(1-epsilon))):=by ring
      _=(3*Real.exp 1*M)*((1/T)*Real.exp (u*Real.log (2*(N:ℝ)))):=by
        rw [d18 T (R:ℝ) u N hT hR0 hTR hu]
      _=(3*Real.exp 1*M/T)*Real.exp (u*Real.log (2*(N:ℝ))):=by ring
  exact hstep.trans (add_le_add hsmall (le_refl _))
end Na5

namespace N3
open Filter
open scoped Topology
noncomputable def d2e7 (x K u c:ℝ):ℕ→ℝ
  | 0=> x
  | j+1=> c+(K+d2e7 x K u c j)/u
theorem d2e8 (x K u c:ℝ) (hK:0≤ K) (hc:0≤ c) (hu:2≤ u):
    ∀j:ℕ,d2e7 x K u c j≤ x/u^j+2*c+2*K/u:=by
  have hu0:0< u:=by linarith
  let A:ℝ:=2*c+2*K/u
  have hA:0≤ A:=by dsimp [A];positivity
  have hfixed:c+K/u+A/u≤ A:=by
    have hhalf:A/u≤ A/2:=div_le_div_of_nonneg_left hA (by norm_num) hu
    have hid:A/2=c+K/u:=by dsimp [A];ring
    rw [hid] at hhalf
    calc
      _≤(c+K/u)+(c+K/u):=add_le_add (le_refl _) hhalf
      _=A:=by dsimp [A];ring
  intro j
  induction j with
  | zero=> simpa only [d2e7,pow_zero,div_one] using
      (show x≤ x+2*c+2*K/u by linarith)
  | succ j ih=>
    have hne:u≠0:=ne_of_gt hu0
    have hpow:u^j≠0:=pow_ne_zero j hne
    calc
      d2e7 x K u c (j+1)=c+(K+d2e7 x K u c j)/u:=rfl
      _≤ c+(K+(x/u^j+A))/u:=by
        apply add_le_add (le_refl c)
        apply div_le_div_of_nonneg_right _ hu0.le
        dsimp [A]
        linarith
      _=x/u^(j+1)+(c+K/u+A/u):=by
        rw [pow_succ]
        field_simp [hne,hpow]
        <;> ring
      _≤ x/u^(j+1)+A:=add_le_add (le_refl _) hfixed
      _=x/u^(j+1)+2*c+2*K/u:=by dsimp [A];ring
theorem ded (gamma beta:ℝ) (J:ℕ)
    (hg:0< gamma) (hb:0< beta) (hJ:1≤(gamma/2)*(J:ℝ)):
    ∀ᶠL:ℝ in atTop,
      d2e7 (2*L) (L^gamma) (L^(gamma/2)) (Real.log 2) J≤ beta*L^gamma:=by
  have ha:0< gamma/2:=by linarith
  have hu:(∀ᶠL:ℝ in atTop,max 2 (4/beta)≤ L^(gamma/2)):=
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop _)
  have hk:(∀ᶠL:ℝ in atTop,(4+4*Real.log 2)/beta≤ L^gamma):=
    (tendsto_rpow_atTop hg).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (1:ℝ),hu,hk] with L hL hU hK
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hu2:2≤ L^(gamma/2):=(le_max_left _ _).trans hU
  have hu4:4/beta≤ L^(gamma/2):=(le_max_right _ _).trans hU
  have hu0:0< L^(gamma/2):=Real.rpow_pos_of_pos hL0 _
  have hk0:0≤ L^gamma:=Real.rpow_nonneg hL0.le _
  have hp:(L^(gamma/2))^J=L^((gamma/2)*(J:ℝ)):=by
    rw [Real.rpow_mul hL0.le,Real.rpow_natCast]
  have hpower:L≤(L^(gamma/2))^J:=by
    rw [hp]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hL hJ
  have hfirst:(2*L)/(L^(gamma/2))^J≤2:=by
    apply (div_le_iff₀ (pow_pos hu0 J)).mpr
    linarith
  have hforce:2*L^gamma/L^(gamma/2)≤(beta/2)*L^gamma:=by
    have hbu:4≤ beta*L^(gamma/2):=by
      have h:4≤ L^(gamma/2)*beta:=(div_le_iff₀ hb).mp hu4
      linarith
    apply (div_le_iff₀ hu0).mpr
    nlinarith
  have hconstant:2*Real.log 2+2≤(beta/2)*L^gamma:=by
    have h:4+4*Real.log 2≤ L^gamma*beta:=(div_le_iff₀ hb).mp hK
    linarith
  have henv:=d2e8 (2*L) (L^gamma) (L^(gamma/2)) (Real.log 2)
    hk0 (Real.log_nonneg (by norm_num)) hu2 J
  linarith
end N3

namespace N4e
open Finset
def da4 (E M B:ℝ):ℕ→ℝ
  | 0=> B
  | j+1=> E+M*da4 E M B j
theorem da7 (E M B:ℝ) (hE:0≤ E) (hM:0≤ M) (hB:0≤ B):
    ∀j:ℕ,0≤ da4 E M B j:=by
  intro j
  induction j with
  | zero=> exact hB
  | succ j ih=> exact add_nonneg hE (mul_nonneg hM ih)
theorem da6 (E M B:ℝ) (hE:0≤ E) (hM:1≤ M) (hB:0≤ B):
    ∀j:ℕ,da4 E M B j≤((j:ℝ)+1)*M^j*(B+E):=by
  intro j
  induction j with
  | zero=> simpa [da4] using (le_add_of_nonneg_right hE:B≤ B+E)
  | succ j ih=>
    have hBE:0≤ B+E:=add_nonneg hB hE
    have hpower:1≤ M^(j+1):=one_le_pow₀ hM
    have h3d:E≤ M^(j+1)*(B+E):=by
      calc
        E≤ B+E:=le_add_of_nonneg_left hB
        _=1*(B+E):=by ring
        _≤ M^(j+1)*(B+E):=mul_le_mul_of_nonneg_right hpower hBE
    calc
      da4 E M B (j+1)=E+M*da4 E M B j:=rfl
      _≤ E+M*(((j:ℝ)+1)*M^j*(B+E)):=
        add_le_add (le_refl E) (mul_le_mul_of_nonneg_left ih (le_trans zero_le_one hM))
      _≤ M^(j+1)*(B+E)+M*(((j:ℝ)+1)*M^j*(B+E)):=add_le_add h3d (le_refl _)
      _=(((j+1:ℕ):ℝ)+1)*M^(j+1)*(B+E):=by push_cast;rw [pow_succ];ring
end N4e

namespace N9d
open N4e
noncomputable def d25c (K:ℝ) (j:ℕ):ℝ:=Real.exp K/(2:ℝ)^j
theorem d260 (K:ℝ) (j:ℕ):0< d25c K j:=by
  exact div_pos (Real.exp_pos K) (pow_pos (by norm_num) j)
theorem d25e (K:ℝ) (j:ℕ):
    Real.log (d25c K j)=K-(j:ℝ)*Real.log 2:=by
  unfold d25c
  rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt (pow_pos (by norm_num) j)),
    Real.log_exp,Real.log_pow]
theorem d25d (K:ℝ) (j:ℕ):
    d25c K j/2=d25c K (j+1):=by
  unfold d25c
  rw [pow_succ]
  ring
theorem d25f (K:ℝ) (j J:ℕ) (hj:j≤ J)
    (hK:2*(J:ℝ)*Real.log 2≤ K):
    K/2≤ Real.log (d25c K j) ∧ Real.log (d25c K j)≤ K:=by
  have hl:0≤ Real.log 2:=Real.log_nonneg (by norm_num)
  have hjR:(j:ℝ)≤ J:=by exact_mod_cast hj
  have h:=mul_le_mul_of_nonneg_right hjR hl
  have hj0:0≤(j:ℝ)*Real.log 2:=mul_nonneg (Nat.cast_nonneg _) hl
  rw [d25e]
  constructor <;> linarith
theorem da5 (E M B:ℝ) (hE:0≤ E) (hM:1≤ M) (hB:0≤ B):
    ∀j:ℕ,B≤ da4 E M B j:=by
  intro j
  induction j with
  | zero=> exact le_refl _
  | succ j ih=>
    have hd:0≤ da4 E M B j:=da7 E M B hE (le_trans zero_le_one hM) hB j
    have hm:=mul_le_mul_of_nonneg_right hM hd
    simp only [one_mul] at hm
    change B≤ E+M*da4 E M B j
    exact ih.trans (hm.trans (le_add_of_nonneg_left hE))
end N9d

namespace N99
open Filter N9f N0 N3
open scoped Topology
structure dd (gamma:ℝ) (J:ℕ) (L:ℝ):Prop where
  one_lt:1< L
  log_lower:1≤ Real.log L
  cutoff_order:1+1/(gamma/8)≤ L^(gamma/2)
  rough_budget:L^(gamma/2)*Real.log (2*(⌈4*L⌉₊:ℝ))≤ L^gamma/8
  depth_budget:2*(J:ℝ)*Real.log 2≤ L^gamma
  euler_cost:(1-(2:ℝ)^(gamma/2-1))⁻¹*L^(gamma/2)*(3+Real.log L)≤(gamma/32)*L^gamma
  three_cost:Real.log 3≤(gamma/32)*L^gamma
  small_cost:Real.log 3+1+Real.log (d332 L)≤ L^gamma/8
  descent_cost:Real.log (2*((J:ℝ)+1))+(J:ℝ)*Real.log (d332 L)≤(gamma/32)*L^gamma
  terminal:d2e7 (2*L) (L^gamma) (L^(gamma/2)) (Real.log 2) J≤(gamma/8)*L^gamma
theorem df3 (gamma:ℝ) (J:ℕ)
    (hg:0< gamma) (hg1:gamma<1) (hJ:1≤(gamma/2)*(J:ℝ)):
    ∀ᶠL:ℝ in atTop,dd gamma J L:=by
  have ha:0< gamma/2:=by linarith
  have he:0< gamma/32:=by linarith
  have hlog:(∀ᶠL:ℝ in atTop,1≤ Real.log L):=
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)
  have hcut:(∀ᶠL:ℝ in atTop,1+1/(gamma/8)≤ L^(gamma/2)):=
    (tendsto_rpow_atTop ha).eventually (eventually_ge_atTop _)
  have hdepth:(∀ᶠL:ℝ in atTop,2*(J:ℝ)*Real.log 2≤ L^gamma):=
    (tendsto_rpow_atTop hg).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1:ℝ),hlog,hcut,
    dd3 gamma (1/8) hg (by norm_num),hdepth,
    ddc gamma (gamma/32) hg hg1 he,
    dd4 (Real.log 3) 0 gamma (gamma/32) hg he (by norm_num),
    df1 gamma (1/8) hg (by norm_num),
    dd8 gamma (gamma/32) J hg he,
    ded gamma (gamma/8) J hg (by linarith) hJ]
    with L hL hlogL hU hrough hD hE hthree hsmall hdescent hterminal
  have hrough':L^(gamma/2)*Real.log (2*(⌈4*L⌉₊:ℝ))≤ L^gamma/8:=by linarith
  have hsmall':Real.log 3+1+Real.log (d332 L)≤ L^gamma/8:=by linarith
  simp only [zero_mul,add_zero] at hthree
  exact ⟨hL,hlogL,hU,hrough',hD,hE,hthree,hsmall',hdescent,hterminal⟩
end N99

namespace N96
open Finset Nae N30 N38
  N9b Na1
theorem d32f (n:ℕ) (L:ℝ) (hL:1< L):
    (∑p∈d321 n L,1/(p:ℝ))≤1+Real.log L:=by
  classical
  have hfloor:0<⌊L⌋₊:=Nat.floor_pos.mpr hL.le
  have hsub:d321 n L⊆Icc 1 ⌊L⌋₊:=by
    intro p hp
    have hpF:p∈n.primeFactors:=(mem_filter.mp hp).1
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hpF).pos,
      Nat.le_floor (mem_filter.mp hp).2.le⟩
  have hrepr:(harmonic ⌊L⌋₊:ℝ)=∑p∈Icc 1 ⌊L⌋₊,1/(p:ℝ):=by
    simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
  have hs:(∑p∈d321 n L,1/(p:ℝ))≤(harmonic ⌊L⌋₊:ℝ):=by
    rw [hrepr]
    exact sum_le_sum_of_subset_of_nonneg hsub
      (fun p hp hn=> one_div_nonneg.mpr (Nat.cast_nonneg _))
  have hl:Real.log (⌊L⌋₊:ℝ)≤ Real.log L:=
    Real.log_le_log (by exact_mod_cast hfloor) (Nat.floor_le (le_trans zero_le_one hL.le))
  exact hs.trans ((harmonic_le_one_add_log ⌊L⌋₊).trans (by linarith))
theorem d27a (n:ℕ) (hn:n≠0) (L alpha:ℝ)
    (hL:1< L) (hlogL:1≤ Real.log L) (hlogn:Real.log (n:ℝ)≤2*L)
    (ha0:0≤ alpha) (ha1:alpha≤1):
    (∑p∈n.primeFactors,(p:ℝ)^(alpha-1))≤ L^alpha*(3+Real.log L):=by
  have hL0:0< L:=lt_trans zero_lt_one hL
  have hlog0:0< Real.log L:=lt_of_lt_of_le zero_lt_one hlogL
  have hcount:Real.log (n:ℝ)/Real.log L≤2*L:=by
    apply (div_le_iff₀ hlog0).mpr
    have h:=mul_le_mul_of_nonneg_left hlogL (by positivity:0≤2*L)
    linarith
  have hlarge:(Real.log (n:ℝ)/Real.log L)*L^(alpha-1)≤2*L^alpha:=by
    calc
      _≤(2*L)*L^(alpha-1):=mul_le_mul_of_nonneg_right hcount (Real.rpow_nonneg hL0.le _)
      _=2*L^alpha:=by
        rw [Real.rpow_sub_one (ne_of_gt hL0)]
        field_simp
  have hsmall:L^alpha*(∑p∈d321 n L,1/(p:ℝ))≤ L^alpha*(1+Real.log L):=
    mul_le_mul_of_nonneg_left (d32f n L hL) (Real.rpow_nonneg hL0.le _)
  have h:=d27d n hn L alpha hL ha0 ha1
  nlinarith
theorem d2df (n:ℕ) (hn:n≠0) (W L alpha:ℝ)
    (hW:0< W) (hL:1< L) (hlogL:1≤ Real.log L)
    (hlogn:Real.log (n:ℝ)≤2*L) (ha0:0≤ alpha) (ha1:alpha<1):
    d2da n W≤ W^(-alpha)*
      Real.exp ((1-(2:ℝ)^(alpha-1))⁻¹*L^alpha*(3+Real.log L)):=by
  have hc:alpha-1<0:=by linarith
  have htwo:(2:ℝ)^(alpha-1)<1:=Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hc
  have hC:0≤(1-(2:ℝ)^(alpha-1))⁻¹:=inv_nonneg.mpr (by linarith)
  have hmass:=d27a n hn L alpha hL hlogL hlogn ha0 ha1.le
  have h40:=d279 n.primeFactors
    (fun p hp=> Nat.prime_of_mem_primeFactors hp) (alpha-1) hc
  have hExp:Real.exp ((1-(2:ℝ)^(alpha-1))⁻¹*
      (∑p∈n.primeFactors,(p:ℝ)^(alpha-1)))≤
      Real.exp ((1-(2:ℝ)^(alpha-1))⁻¹*L^alpha*(3+Real.log L)):=by
    apply Real.exp_le_exp.mpr
    calc
      _≤(1-(2:ℝ)^(alpha-1))⁻¹*(L^alpha*(3+Real.log L)):=
        mul_le_mul_of_nonneg_left hmass hC
      _=(1-(2:ℝ)^(alpha-1))⁻¹*L^alpha*(3+Real.log L):=by ring
  exact (dba n hn W alpha hW ha0 ha1).trans
    (mul_le_mul_of_nonneg_left (h40.trans hExp) (Real.rpow_nonneg hW.le _))
theorem d248 (A:Finset ℕ) (q R:ℕ) (W L alpha:ℝ)
    (hq:0< q) (hR:1≤ R) (hW:0< W) (hL:1< L) (hlogL:1≤ Real.log L)
    (ha0:0≤ alpha) (ha1:alpha<1) (hpos:∀n∈A,0< n)
    (hlogn:∀n∈A,Real.log (n:ℝ)≤2*L) (hcop:∀n∈A,n.Coprime q)
    (hmod:∀x∈A,∀y∈A,x≡y [MOD q])
    (hspan:∀x∈A,∀y∈A,((x:ℤ)-(y:ℤ)).natAbs≤ q*R):
    d23e A W≤3*(R:ℝ)*(W^(-alpha)*
      Real.exp ((1-(2:ℝ)^(alpha-1))⁻¹*L^alpha*(3+Real.log L))):=by
  have hcard:(A.card:ℝ)≤3*(R:ℝ):=by
    simpa using d247 A q 1 R hq (by decide) hR hcop hmod hspan
  calc
    _≤∑n∈A,W^(-alpha)*Real.exp ((1-(2:ℝ)^(alpha-1))⁻¹*L^alpha*(3+Real.log L)):=by
      apply sum_le_sum
      intro n hn
      exact d2df n (ne_of_gt (hpos n hn)) W L alpha hW hL hlogL (hlogn n hn) ha0 ha1
    _=(A.card:ℝ)*(W^(-alpha)*Real.exp ((1-(2:ℝ)^(alpha-1))⁻¹*L^alpha*(3+Real.log L))):=by simp
    _≤3*(R:ℝ)*(W^(-alpha)*Real.exp ((1-(2:ℝ)^(alpha-1))⁻¹*L^alpha*(3+Real.log L))):=by
      apply mul_le_mul_of_nonneg_right hcard
      positivity
end N96

namespace N98
open N96 N9f N19
  Na1 N4e
theorem d29c (T R alpha C:ℝ) (hT:0< T) (hR:0< R):
    Real.log (3*R*((T*R)^(-alpha)*Real.exp C))=
      Real.log 3+Real.log R-alpha*Real.log R-alpha*Real.log T+C:=by
  have hW:0< T*R:=mul_pos hT hR
  have hp:0<(T*R)^(-alpha):=Real.rpow_pos_of_pos hW _
  rw [Real.log_mul (by positivity:3*R≠0) (ne_of_gt (mul_pos hp (Real.exp_pos C))),
    Real.log_mul (by norm_num:(3:ℝ)≠0) (ne_of_gt hR),
    Real.log_mul (ne_of_gt hp) (Real.exp_ne_zero C),Real.log_rpow hW,Real.log_exp,
    Real.log_mul (ne_of_gt hT) (ne_of_gt hR)]
  ring
theorem d29d (T R gamma K C:ℝ) (hT:0< T) (hR:1≤ R)
    (hg:0< gamma) (hlogR:Real.log R≤(gamma/8)*K)
    (hlogT:K/2≤ Real.log T) (hC:C≤(gamma/32)*K)
    (hthree:Real.log 3≤(gamma/32)*K):
    3*R*((T*R)^(-(gamma/2))*Real.exp C)≤ Real.exp (-(gamma/16)*K):=by
  have hR0:0< R:=lt_of_lt_of_le zero_lt_one hR
  have hpos:0<3*R*((T*R)^(-(gamma/2))*Real.exp C):=by positivity
  apply (Real.log_le_iff_le_exp hpos).mp
  rw [d29c T R (gamma/2) C hT hR0]
  have hneg:0≤(gamma/2)*Real.log R:=mul_nonneg (by linarith) (Real.log_nonneg hR)
  have ht:=mul_le_mul_of_nonneg_left hlogT (by linarith:0≤ gamma/2)
  nlinarith
theorem d242 (q X R:ℕ) (A:CongruencePacket q X R)
    (L T gamma:ℝ) (hq:0< q) (hR:1≤ R) (hT:0< T)
    (hL:1< L) (hlogL:1≤ Real.log L) (hg:0< gamma) (hg1:gamma<1)
    (hlogn:∀n∈A.values,Real.log (n:ℝ)≤2*L)
    (hlogR:Real.log (R:ℝ)≤(gamma/8)*L^gamma)
    (hlogT:L^gamma/2≤ Real.log T)
    (hC:(1-(2:ℝ)^(gamma/2-1))⁻¹*L^(gamma/2)*(3+Real.log L)≤(gamma/32)*L^gamma)
    (hthree:Real.log 3≤(gamma/32)*L^gamma):
    d23e A.values (T*(R:ℝ))≤ Real.exp (-(gamma/16)*L^gamma):=by
  have hW:0< T*(R:ℝ):=mul_pos hT (by exact_mod_cast (lt_of_lt_of_le (by decide:0<1) hR))
  have hb:=d248 A.values q R (T*(R:ℝ)) L (gamma/2) hq hR hW hL hlogL
    (by linarith) (by linarith) A.positive hlogn A.coprime A.residue A.diameter
  exact hb.trans (d29d T (R:ℝ) gamma (L^gamma) _ hT
    (by exact_mod_cast hR) hg hlogR hlogT hC hthree)
theorem d32b (T M U:ℝ) (hT:0< T) (hM:0< M):
    Real.log ((3*Real.exp 1*M/T)*Real.exp U)=
      Real.log 3+1+Real.log M-Real.log T+U:=by
  have hnum:0<3*Real.exp 1*M:=by positivity
  rw [Real.log_mul (ne_of_gt (div_pos hnum hT)) (Real.exp_ne_zero U),
    Real.log_div (ne_of_gt hnum) (ne_of_gt hT),
    Real.log_mul (by positivity:3*Real.exp 1≠0) (ne_of_gt hM),
    Real.log_mul (by norm_num:(3:ℝ)≠0) (Real.exp_ne_zero 1),Real.log_exp,Real.log_exp]
theorem d32a (T M U K:ℝ) (hT:0< T) (hM:0< M)
    (hlogT:K/2≤ Real.log T) (hU:U≤ K/8)
    (hover:Real.log 3+1+Real.log M≤ K/8):
    (3*Real.exp 1*M/T)*Real.exp U≤ Real.exp (-K/4):=by
  have hpos:0<(3*Real.exp 1*M/T)*Real.exp U:=by positivity
  apply (Real.log_le_iff_le_exp hpos).mp
  rw [d32b T M U hT hM]
  linarith
theorem d28a (gamma K:ℝ) (hg:gamma≤1) (hK:0≤ K):
    Real.exp (-K/4)≤ Real.exp (-(gamma/16)*K):=by
  apply Real.exp_le_exp.mpr
  nlinarith
theorem da8 (gamma K M:ℝ) (J:ℕ) (hM:1≤ M)
    (hover:Real.log (2*((J:ℝ)+1))+(J:ℝ)*Real.log M≤(gamma/32)*K):
    da4 (Real.exp (-(gamma/16)*K)) M (Real.exp (-(gamma/16)*K)) J≤
      Real.exp (-(gamma/32)*K):=by
  have hM0:0< M:=lt_of_lt_of_le zero_lt_one hM
  have hfac:0<((J:ℝ)+1)*M^J*(Real.exp (-(gamma/16)*K)+Real.exp (-(gamma/16)*K)):=by positivity
  apply (da6 _ M _ (Real.exp_nonneg _) hM (Real.exp_nonneg _) J).trans
  apply (Real.log_le_iff_le_exp hfac).mp
  have hid:((J:ℝ)+1)*M^J*(Real.exp (-(gamma/16)*K)+Real.exp (-(gamma/16)*K))=
      (2*((J:ℝ)+1))*M^J*Real.exp (-(gamma/16)*K):=by ring
  rw [hid,Real.log_mul (by positivity:(2*((J:ℝ)+1))*M^J≠0) (Real.exp_ne_zero _),
    Real.log_mul (by positivity:2*((J:ℝ)+1)≠0) (ne_of_gt (pow_pos hM0 J)),
    Real.log_pow,Real.log_exp]
  linarith
end N98

namespace N4d
open Finset Na5 N99 N98
  N9d N19 N9f N3
  N9c N76 N9e Na1
  N4e
theorem d127 (gamma L:ℝ) (J q X R:ℕ)
    (hg:0< gamma) (hg1:gamma<1) (data:dd gamma J L)
    (hq:0< q) (hR:1≤ R) (hRX:R≤ X) (hX:Real.log (X:ℝ)≤2*L)
    (A:CongruencePacket q X R):
    d23e A.values (Real.exp (L^gamma)*(R:ℝ))≤ Real.exp (-(gamma/32)*L^gamma):=by
  let K:ℝ:=L^gamma
  let u:ℝ:=L^(gamma/2)
  let M:ℝ:=d332 L
  let B:ℝ:=Real.exp (-(gamma/16)*K)
  let env:ℕ→ℝ:=d2e7 (2*L) K u (Real.log 2)
  have hL0:0< L:=lt_trans zero_lt_one data.one_lt
  have hK:0< K:=Real.rpow_pos_of_pos hL0 gamma
  have hu:0< u:=Real.rpow_pos_of_pos hL0 (gamma/2)
  have hM:1≤ M:=d334 L data.one_lt.le
  have hM0:0< M:=lt_of_lt_of_le zero_lt_one hM
  have hB:0≤ B:=Real.exp_nonneg _
  have hlogvalues:∀r:ℕ,∀C:CongruencePacket q X r,∀n∈C.values,Real.log (n:ℝ)≤2*L:=by
    intro r C n hn
    exact (Real.log_le_log (by exact_mod_cast C.positive n hn)
      (by exact_mod_cast C.upper n hn)).trans hX
  have hlogscale:∀ r:ℕ, 1 ≤ r → r ≤ X → Real.log (r:ℝ)≤2*L:=by
    intro r hr hrX
    exact (Real.log_le_log (by exact_mod_cast (lt_of_lt_of_le (by decide:0<1) hr))
      (by exact_mod_cast hrX)).trans hX
  have hbase:∀ j:ℕ, j≤ J → ∀ r:ℕ, 1 ≤ r → ∀ C:CongruencePacket q X r,
      Real.log (r:ℝ)≤(gamma/8)*K→d23e C.values (d25c K j*(r:ℝ))≤ B:=by
    intro j hj r hr C hsmall
    have ht:K/2≤ Real.log (d25c K j):=(d25f K j J hj data.depth_budget).1
    exact d242 q X r C L (d25c K j) gamma hq hr
      (d260 K j) data.one_lt data.log_lower hg hg1
      (hlogvalues r C) hsmall ht data.euler_cost data.three_cost
  have H:∀ k j:ℕ, k+j=J → ∀ r:ℕ, 1 ≤ r → r ≤ X → ∀ C:CongruencePacket q X r,
      Real.log (r:ℝ)≤ env j→
        d23e C.values (d25c K j*(r:ℝ))≤ da4 B M B k:=by
    intro k
    induction k with
    | zero=>
      intro j hj r hr hrX C henv
      have hjJ:j=J:=by omega
      subst j
      exact hbase J le_rfl r hr C (henv.trans data.terminal)
    | succ k ih=>
      intro j hj r hr hrX C henv
      have hjJ:j≤ J:=by omega
      by_cases hsmall:Real.log (r:ℝ)≤(gamma/8)*K
      · exact (hbase j hjJ r hr C hsmall).trans (da5 B M B hB hM hB (k+1))
      have hr0:0< r:=lt_of_lt_of_le (by decide:0<1) hr
      have hrR:0<(r:ℝ):=by exact_mod_cast hr0
      have hr1:(1:ℝ)≤ r:=by exact_mod_cast hr
      let T:ℝ:=d25c K j
      let W:ℝ:=T*(r:ℝ)
      let y:ℕ:=⌈W^(1/u)⌉₊
      let Q:Finset ℕ:=d26e y
      have hT:0< T:=d260 K j
      have hTb:K/2≤ Real.log T ∧ Real.log T≤ K:=d25f K j J hjJ data.depth_budget
      have hTgt:1< T:=by
        have he:Real.exp (K/2)≤ T:=(Real.le_log_iff_exp_le hT).mp hTb.1
        exact (Real.one_lt_exp_iff.mpr (by linarith:0< K/2)).trans_le he
      have hW:1< W:=hTgt.trans_le (by dsimp [W];nlinarith)
      have hlogW:Real.log W≤ K+Real.log (r:ℝ):=by
        dsimp [W]
        rw [Real.log_mul (ne_of_gt hT) (ne_of_gt hrR)]
        exact add_le_add hTb.2 (le_refl _)
      have hlogWlo:K/2≤ Real.log W:=by
        dsimp [W]
        rw [Real.log_mul (ne_of_gt hT) (ne_of_gt hrR)]
        have hlogr:0≤ Real.log (r:ℝ):=Real.log_nonneg hr1
        linarith [hTb.1]
      have hcut:y≤ r:=d3d W u K (gamma/8) r hW hu hr0 (by linarith)
        (le_of_lt (lt_of_not_ge hsmall)) data.cutoff_order hlogW
      have hrough:u*Real.log (2*(⌈4*L⌉₊:ℝ))< Real.log W:=by
        have hb:=data.rough_budget
        change u*Real.log (2*(⌈4*L⌉₊:ℝ))≤ K/8 at hb
        linarith
      have hstep:=d258 q X r C L T u hq data.one_lt.le hT hu hW
        (hlogscale r hr hrX) (hlogvalues r C) hcut hrough
      change d23e C.values W≤
        (3*Real.exp 1*M/T)*Real.exp (u*Real.log (2*(⌈4*L⌉₊:ℝ)))+
          ∑s∈d335 Q r y,(1/(s:ℝ))*
            d23e (db7 C.values s) ((T/2)*(r/s+1:ℕ)) at hstep
      have herror:(3*Real.exp 1*M/T)*Real.exp (u*Real.log (2*(⌈4*L⌉₊:ℝ)))≤ B:=by
        exact (d32a T M _ K hT hM0 hTb.1 data.rough_budget data.small_cost).trans
          (d28a gamma K hg1.le hK.le)
      have hchild:∀s∈d335 Q r y,
          d23e (db7 C.values s) ((T/2)*(r/s+1:ℕ))≤ da4 B M B k:=by
        intro s hs
        have hs0:0< s:=d337 Q r y s hs
        have hcross:r< y*s:=(mem_filter.mp hs).2.2
        have hrs:r/s+1≤ y:=d28f r s y hs0 hcross
        have hrs1:Nat.le 1 ((r/s)+1):=Nat.le_add_left 1 (r/s)
        have hrsX:r/s+1≤ X:=(hrs.trans hcut).trans hrX
        have hlogrs:Real.log ((r/s+1:ℕ):ℝ)≤ Real.log (y:ℝ):=
          Real.log_le_log (by exact_mod_cast (Nat.lt_of_lt_of_le (by decide:0<1) hrs1))
            (by exact_mod_cast hrs)
        have hlogy:Real.log (y:ℝ)≤ Real.log 2+Real.log W/u:=d3e W u hW hu
        have hnext:Real.log ((r/s+1:ℕ):ℝ)≤ env (j+1):=by
          have hup:Real.log W≤ K+env j:=hlogW.trans (add_le_add (le_refl K) henv)
          have hd:=div_le_div_of_nonneg_right hup hu.le
          change Real.log ((r/s+1:ℕ):ℝ)≤ Real.log 2+(K+env j)/u
          exact (hlogrs.trans hlogy).trans (add_le_add (le_refl _) hd)
        have hc:=ih (j+1) (by omega) (r/s+1) hrs1 hrsX (C.quotient s hs0 hq) hnext
        change d23e (db7 C.values s) (d25c K (j+1)*(r/s+1:ℕ))≤ _ at hc
        rw [←d25d K j] at hc
        exact hc
      have h84:∀p∈Q,p.Prime ∧ p≤ r:=by
        intro p hp
        exact ⟨(d26f y p hp).1,(d26f y p hp).2.trans hcut⟩
      have hmass:(∑s∈d335 Q r y,1/(s:ℝ))≤ M:=
        Na0.d336 Q r y L hr0 data.one_lt.le (hlogscale r hr hrX) h84
      have hdk:0≤ da4 B M B k:=da7 B M B hB (le_trans zero_le_one hM) hB k
      calc
        d23e C.values (d25c K j*(r:ℝ))≤
            (3*Real.exp 1*M/T)*Real.exp (u*Real.log (2*(⌈4*L⌉₊:ℝ)))+
              ∑s∈d335 Q r y,(1/(s:ℝ))*d23e (db7 C.values s) ((T/2)*(r/s+1:ℕ)):=hstep
        _≤ B+∑s∈d335 Q r y,(1/(s:ℝ))*da4 B M B k:=by
          apply add_le_add herror
          exact sum_le_sum (fun s hs=> mul_le_mul_of_nonneg_left (hchild s hs)
            (one_div_nonneg.mpr (Nat.cast_nonneg _)))
        _=B+(∑s∈d335 Q r y,1/(s:ℝ))*da4 B M B k:=by rw [sum_mul]
        _≤ B+M*da4 B M B k:=add_le_add (le_refl B) (mul_le_mul_of_nonneg_right hmass hdk)
        _=da4 B M B (k+1):=rfl
  have hfinal:=H J 0 (by omega) R hR hRX A (by simpa only [env,d2e7] using hlogscale R hR hRX)
  have hstart:d23e A.values (Real.exp K*(R:ℝ))≤ da4 B M B J:=by
    simpa only [d25c,pow_zero,div_one] using hfinal
  exact hstart.trans (da8 gamma K M J hM data.descent_cost)
end N4d

namespace Nef
open Filter N4d N99 N19
  Na1
open scoped Topology
theorem d3a5 (gamma:ℝ) (hg:0< gamma) (hg1:gamma<1):
    ∀ᶠ q:ℕ in atTop, ∀ R:ℕ, 1 ≤ R → R ≤ q^2 → ∀ A:CongruencePacket q (q^2) R,
      d23e A.values (Real.exp ((Real.log (q:ℝ))^gamma)*(R:ℝ))≤
        Real.exp (-(gamma/64)*(Real.log (q:ℝ))^gamma):=by
  obtain ⟨J,hJ⟩:=exists_nat_gt (2/gamma)
  have h5a:1≤(gamma/2)*(J:ℝ):=by
    have h:2<(J:ℝ)*gamma:=(div_lt_iff₀ hg).mp hJ
    nlinarith
  have hlog:Tendsto (fun q:ℕ=> Real.log (q:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlog.eventually (df3 gamma J hg hg1 h5a),
    eventually_ge_atTop (2:ℕ)] with q hdata hq
  intro R hR hRq A
  have hX:Real.log ((q^2:ℕ):ℝ)≤2*Real.log (q:ℝ):=by
    rw [Nat.cast_pow,Real.log_pow]
    norm_num
  have h:=d127 gamma (Real.log (q:ℝ)) J q (q^2) R hg hg1 hdata
    (by omega) hR hRq hX A
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hp:0≤ gamma*(Real.log (q:ℝ))^gamma:=
    mul_nonneg hg.le (Real.rpow_nonneg (Real.log_natCast_nonneg q) _)
  nlinarith
end Nef

namespace Nc1
open Filter Nc0 Nef Na1
open scoped Topology
theorem d3a7 (gamma:ℝ) (hg:0< gamma) (hg1:gamma<1):
    ∀ᶠp:ℕ in atTop,∀hp:p.Prime,∀m R:ℕ,0< m→m< p→1≤ R→2*R≤ p→
      d23e (d265 p m R) (Real.exp ((Real.log (p:ℝ))^gamma)*(R:ℝ))+
        d23e (d1e9 p m R) (Real.exp ((Real.log (p:ℝ))^gamma)*(R:ℝ))≤
          2*Real.exp (-(gamma/64)*(Real.log (p:ℝ))^gamma):=by
  filter_upwards [d3a5 gamma hg hg1] with p h
  intro hp m R hm0 hm hR hRp
  have hRq:R≤ p^2:=by have hp1:=hp.two_le;nlinarith
  have hplus:=h R hR hRq (d264 p m R hp hm0 hm hR hRp)
  have hminus:=h R hR hRq (d1e8 p m R hp hm0 hm hR hRp)
  change d23e (d265 p m R) _≤ _ at hplus
  change d23e (d1e9 p m R) _≤ _ at hminus
  linarith only [hplus,hminus]
end Nc1

namespace N31
open Finset Na1
theorem d3c8 (A B:Finset ℕ) (X:ℝ)
    (hA:∀n∈A,0< n) (hw:∀k∈B,∃n∈A,k∣n ∧ X<(k:ℝ)):
    (∑k∈B,1/(k:ℝ))≤ d23e A X:=by
  classical
  calc
    _≤∑k∈B,∑n∈A,if k∣n ∧ X<(k:ℝ) then 1/(k:ℝ) else 0:=by
      apply sum_le_sum
      intro k hk
      obtain ⟨n,hn,hkn,hX⟩:=hw k hk
      have h:=single_le_sum (s:=A)
        (f:=fun n=> if k∣n ∧ X<(k:ℝ) then 1/(k:ℝ) else 0)
        (fun n hn=> by split_ifs <;> positivity) hn
      rw [if_pos (And.intro hkn hX)] at h
      exact h
    _=∑n∈A,∑k∈B,if k∣n ∧ X<(k:ℝ) then 1/(k:ℝ) else 0:=sum_comm
    _≤ d23e A X:=by
      apply sum_le_sum
      intro n hn
      change (∑k∈B,if k∣n ∧ X<(k:ℝ) then 1/(k:ℝ) else 0)≤ d2da n X
      rw [←sum_filter]
      unfold d2da
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨hkB,hkn,hX⟩:=mem_filter.mp hk
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hkn,ne_of_gt (hA n hn)⟩,hX⟩
      · intro k hk hnot
        positivity
theorem d241 (A B:Finset ℕ) (X:ℝ):
    d23e (A∪B) X≤ d23e A X+d23e B X:=by
  classical
  unfold d23e
  have h:=sum_union_inter (s₁:=A) (s₂:=B) (f:=fun n=> d2da n X)
  have hn:0≤∑n∈A∩B,d2da n X:=sum_nonneg (fun n hn=> d2dc n X)
  linarith only [h,hn]
end N31

namespace N32
open Finset Filter Nc0 Nc1
open N31 Na1
open scoped Topology
theorem dc2 (p m R:ℕ) (hp:p.Prime)
    (hm0:0< m) (hm:m< p) (hR:1≤ R) (hRp:2*R≤ p)
    (B:Finset ℕ) (T:ℝ) (hT:0≤ T)
    (hw:∀k∈B,∃r∈Ico R (2*R),T*(r:ℝ)<(k:ℝ) ∧
      (k∣p*r-m ∨ k∣p*r+m)):
    (∑k∈B,1/(k:ℝ))≤
      d23e (d265 p m R) (T*(R:ℝ))+
        d23e (d1e9 p m R) (T*(R:ℝ)):=by
  classical
  have hA:∀n∈d265 p m R∪d1e9 p m R,0< n:=by
    intro n hn
    rcases mem_union.mp hn with h|h
    · exact (d264 p m R hp hm0 hm hR hRp).positive n h
    · exact (d1e8 p m R hp hm0 hm hR hRp).positive n h
  have hW:∀k∈B,∃n∈d265 p m R∪d1e9 p m R,
      k∣n ∧ T*(R:ℝ)<(k:ℝ):=by
    intro k hk
    obtain ⟨r,hr,hsize,hdiv⟩:=hw k hk
    have hRr:(R:ℝ)≤(r:ℝ):=by exact_mod_cast (mem_Ico.mp hr).1
    have hX:T*(R:ℝ)<(k:ℝ):=(mul_le_mul_of_nonneg_left hRr hT).trans_lt hsize
    rcases hdiv with hminus|hplus
    · exact ⟨p*r-m,mem_union.mpr (Or.inr (mem_image.mpr ⟨r,hr,rfl⟩)),hminus,hX⟩
    · exact ⟨p*r+m,mem_union.mpr (Or.inl (mem_image.mpr ⟨r,hr,rfl⟩)),hplus,hX⟩
  exact (d3c8 _ B _ hA hW).trans (d241 _ _ _)
theorem d39d (gamma:ℝ) (hg:0< gamma) (hg1:gamma<1):
    ∀ᶠp:ℕ in atTop,∀hp:p.Prime,∀m R:ℕ,0< m→m< p→1≤ R→2*R≤ p→
      ∀B:Finset ℕ,
      (∀k∈B,∃r∈Ico R (2*R),
        Real.exp ((Real.log (p:ℝ))^gamma)*(r:ℝ)<(k:ℝ) ∧
        (k∣p*r-m ∨ k∣p*r+m))→
      (∑k∈B,1/(k:ℝ))≤2*Real.exp (-(gamma/64)*(Real.log (p:ℝ))^gamma):=by
  filter_upwards [d3a7 gamma hg hg1] with p h
  intro hp m R hm0 hm hR hRp B hw
  exact (dc2 p m R hp hm0 hm hR hRp B _
    (Real.exp_pos _).le hw).trans (h hp m R hm0 hm hR hRp)
end N32

namespace N3b
open Finset Filter N8 N4f
open N32
theorem d119 (P M J:ℕ) (B:Finset ℕ)
    (T E:ℝ) (hT:2≤ T) (hE:0≤ E) (hMP:M< P) (hCap:P≤2^J)
    (hBP:∀k∈B,k< P)
    (ha9:∀k∈B,∃m:ℕ,0< m ∧ m≤ M ∧ ∃r:ℕ,0< r ∧ r< k ∧
      T*(r:ℝ)<(k:ℝ) ∧ (k∣P*r-m ∨ k∣P*r+m))
    (h38:∀m R:ℕ,0< m→m< P→1≤ R→2*R≤ P→∀C:Finset ℕ,
      (∀k∈C,∃r∈Ico R (2*R),T*(r:ℝ)<(k:ℝ) ∧
        (k∣P*r-m ∨ k∣P*r+m))→(∑k∈C,1/(k:ℝ))≤ E):
    (∑k∈B,1/(k:ℝ))≤(M:ℝ)*(J:ℝ)*E:=by
  classical
  let I:Finset (ℕ×ℕ):=(Icc 1 M)×ˢ(range J)
  let C:(ℕ×ℕ)→ℕ→Prop:=fun z k=>∃r:ℕ,r∈Ico ((2:ℕ)^z.2) (2*((2:ℕ)^z.2)) ∧
    T*(r:ℝ)<(k:ℝ) ∧ (k∣P*r-z.1 ∨ k∣P*r+z.1)
  letI:∀z,DecidablePred (C z):=fun z k=> Classical.propDecidable _
  have h2c:∀k∈B,∃z∈I,C z k:=by
    intro k hk
    obtain ⟨m,hm0,hmM,r,hr0,hrk,hTr,hDiv⟩:=ha9 k hk
    have hrCap:r<2^J:=hrk.trans_le ((hBP k hk).le.trans hCap)
    obtain ⟨i,hi,hRi,hrR⟩:=dbf J r hr0 hrCap
    refine ⟨(m,i),mem_product.mpr ⟨mem_Icc.mpr ⟨hm0,hmM⟩,mem_range.mpr hi⟩,r,?_,hTr,hDiv⟩
    exact mem_Ico.mpr ⟨hRi,by simpa only [pow_succ,Nat.mul_comm] using hrR⟩
  have h3a:∀z∈I,(∑k∈B.filter (C z),1/(k:ℝ))≤ E:=by
    intro z hz
    obtain ⟨hm,hi⟩:=mem_product.mp hz
    have hm0:0< z.1:=(mem_Icc.mp hm).1
    have hmP:z.1< P:=((mem_Icc.mp hm).2).trans_lt hMP
    have hR:1≤2^z.2:=one_le_pow₀ (by decide:1≤(2:ℕ))
    by_cases hRp:2*(2^z.2)≤ P
    · exact h38 z.1 (2^z.2) hm0 hmP hR hRp (B.filter (C z))
        (fun k hk=>(mem_filter.mp hk).2)
    · have h3b:B.filter (C z)=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        obtain ⟨hkB,r,hr,hTr,hDiv⟩:=mem_filter.mp hk
        have hRr:((2^z.2:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast (mem_Ico.mp hr).1
        have h2r:2*(r:ℝ)≤ T*(r:ℝ):=
          mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg r)
        have hLow:2*((2^z.2:ℕ):ℝ)≤ T*(r:ℝ):=
          (mul_le_mul_of_nonneg_left hRr (by norm_num)).trans h2r
        have hKP:(k:ℝ)<(P:ℝ):=by exact_mod_cast hBP k hkB
        have h2P:2*((2^z.2:ℕ):ℝ)<(P:ℝ):=hLow.trans_lt (hTr.trans hKP)
        apply hRp
        exact_mod_cast h2P.le
      rw [h3b,sum_empty]
      exact hE
  have h:=d129 B I (fun k:ℕ=>1/(k:ℝ)) C
    (fun k hk=> by positivity) h2c E h3a
  have hI:I.card=M*J:=by
    simp only [I,card_product,Nat.card_Icc,card_range,Nat.add_sub_cancel]
  simpa only [hI,Nat.cast_mul,mul_assoc] using h
theorem d39f (gamma:ℝ) (hg:0< gamma) (hg1:gamma<1):
    ∀ᶠP:ℕ in atTop,∀hp:P.Prime,∀M J:ℕ,M< P→P≤2^J→
      2≤ Real.exp ((Real.log (P:ℝ))^gamma)→∀B:Finset ℕ,(∀k∈B,k< P)→
      (∀k∈B,∃m:ℕ,0< m ∧ m≤ M ∧ ∃r:ℕ,0< r ∧ r< k ∧
        Real.exp ((Real.log (P:ℝ))^gamma)*(r:ℝ)<(k:ℝ) ∧
        (k∣P*r-m ∨ k∣P*r+m))→
      (∑k∈B,1/(k:ℝ))≤
        2*(M:ℝ)*(J:ℝ)*Real.exp (-(gamma/64)*(Real.log (P:ℝ))^gamma):=by
  filter_upwards [d39d gamma hg hg1] with P h
  intro hp M J hMP hCap hT B hBP hW
  have hAll:=d119 P M J B _ _ hT (by positivity)
    hMP hCap hBP hW (h hp)
  convert hAll using 1 <;> ring
end N3b

namespace N3a
open Finset Filter Nda N3b
open N27
def d0 (k D:ℕ) (T:ℝ) (u:ZMod k):Prop:=
  ∀s:ZMod k,s≠0→d8d k s≤ D^2→
    (k:ℝ)/T≤(d8d k (2*s*u):ℝ)
theorem d39e (gamma:ℝ) (hg:0< gamma) (hg1:gamma<1):
    ∀ᶠP:ℕ in atTop,∀hp:P.Prime,∀D J:ℕ,D^2< P→P≤2^J→
      2≤ Real.exp ((Real.log (P:ℝ))^gamma)→∀B:Finset ℕ,
      (∀k∈B,0< k ∧ k< P)→∀u:∀k:ℕ,ZMod k,
      (∀k∈B,(((2*P:ℕ):ZMod k))*u k=1)→
      (∀k∈B,¬d0 k D (Real.exp ((Real.log (P:ℝ))^gamma)) (u k))→
      (∑k∈B,1/(k:ℝ))≤
        2*((D^2:ℕ):ℝ)*(J:ℝ)*Real.exp (-(gamma/64)*(Real.log (P:ℝ))^gamma):=by
  filter_upwards [d39f gamma hg hg1] with P h
  intro hp D J hDP hCap hT B hB u hu hBad
  apply h hp (D^2) J hDP hCap hT B (fun k hk=>(hB k hk).2)
  intro k hk
  letI:NeZero k:=⟨ne_of_gt (hB k hk).1⟩
  have hNot:=hBad k hk
  unfold d0 at hNot
  push_neg at hNot
  obtain ⟨s,hs,h33,hGap⟩:=hNot
  exact d1d6 P k (D^2) (hB k hk).2 (u k) (hu k hk)
    s hs h33 _ (Real.exp_pos _) hGap
end N3a

namespace N42
open Finset Filter Nc5 N75 Ne7
open N3a N62 N55
open Ncd
theorem uniform_remainder_four_costs (gamma:ℝ) (hg:0< gamma) (hg1:gamma<1):
    ∀ᶠP:ℕ in atTop,∀hp:P.Prime,letI:Fact P.Prime:=⟨hp⟩;Odd P→
      ∀M Dt Dh H K J:ℕ,2*M+1=P→2≤ Dt→Dt≤ H→H≤ K→K< P→Dt^2< P→2≤ Dh→Dh^2< P→P≤2^J→
      2≤ Real.exp ((Real.log (P:ℝ))^gamma)→
      Real.exp ((Real.log (P:ℝ))^gamma)*(Dt:ℝ)^2≤(H:ℝ)→
      Real.exp ((Real.log (P:ℝ))^(15/16:ℝ))≤((K/2:ℕ):ℝ)→
      |d3c0 M|≤
        (2/Real.pi)*(1+Real.log (H:ℝ))*(1+Real.log (K:ℝ))+
        ((6/Real.pi)*(J:ℝ)*(4/(Dh:ℝ)+24*(Real.log (P:ℝ))^(-(1/4096:ℝ))*Real.sqrt (Dh:ℝ)))*
          (1+Real.log (H:ℝ))+
        (J:ℝ)*(32/(Real.pi*(Dt:ℝ)))*(1+Real.log (P:ℝ))+
        (4/Real.pi)*(1+Real.log (P:ℝ))*((Dt^2:ℕ):ℝ)*(J:ℝ)*
          Real.exp (-(gamma/64)*(Real.log (P:ℝ))^gamma):=by
  filter_upwards [d3a3,d39e gamma hg hg1] with P h50 h6e
  intro hp
  letI:Fact P.Prime:=⟨hp⟩
  intro hOdd M Dt Dh H K J hEq hDt hDH hHK hKP hDtP hDh hDhP hCap hT h63 hmin
  classical
  let T:ℝ:=Real.exp ((Real.log (P:ℝ))^gamma)
  let u:∀k:ℕ,ZMod k:=fun k=>(((2*P:ℕ):ZMod k)⁻¹)
  let C:ℕ→Prop:=fun k=> d0 k Dt T (u k)
  let B:Finset ℕ:=((Ioc 1 (2*M)).filter Odd).filter (fun k=> H< k)
  let G:Finset ℕ:=B.filter C
  let E:Finset ℕ:=B.filter (fun k=>¬C k)
  have hM:(2*M+1).Prime:=by rw [hEq];exact hp
  have hH:1≤ H:=by omega
  have hK:1≤ K:=by omega
  have hKU:K≤2*M:=by omega
  have hUP:2*M< P:=by omega
  have h5c:2*M≤ K*2^J:=by
    have hMul:=Nat.mul_le_mul_right (2^J) hK
    simp only [Nat.one_mul] at hMul
    omega
  have h4c:P≤ H*2^J:=by
    have hMul:=Nat.mul_le_mul_right (2^J) hH
    simp only [Nat.one_mul] at hMul
    exact hCap.trans hMul
  have h14:∀k∈B,0< k ∧ k< P ∧ Odd k ∧ H< k:=by
    intro k hk
    obtain ⟨hkO,hHk⟩:=mem_filter.mp hk
    obtain ⟨hkI,hkOdd⟩:=mem_filter.mp hkO
    have hI:=mem_Ioc.mp hkI
    exact ⟨by omega,by omega,hkOdd,hHk⟩
  have h98:=d32d P H K ((Ioc 1 K).filter Odd) (by
    intro k hk
    have hI:=mem_Ioc.mp (mem_filter.mp hk).1
    exact ⟨by omega,hI.2.trans_lt hKP,hI.2⟩)
  have hBig:=h50 hp hOdd K (2*M) J H Dh hKU hUP h5c hHK hDh hDhP hmin
  have h49:=d164 P Dt H J hDt T (Real.exp_pos _)
    (by exact_mod_cast hDH) h63 G (by
      intro k hk
      have hb:=h14 k (mem_filter.mp hk).1
      exact ⟨hb.1,hb.2.1,hb.2.2.1,by omega,by omega⟩) (by
        intro k hk
        exact (mem_filter.mp hk).2)
  have h39:=h6e hp Dt J hDtP hCap hT E
    (fun k hk=>⟨(h14 k (mem_filter.mp hk).1).1,(h14 k (mem_filter.mp hk).1).2.1⟩) u
    (by
      intro k hk
      have hb:=h14 k (mem_filter.mp hk).1
      exact d37e P k hb.1 hb.2.1 hb.2.2.1)
    (fun k hk=>(mem_filter.mp hk).2)
  have hBad:=df6 P H E _
    (fun k hk=>⟨(h14 k (mem_filter.mp hk).1).1,(h14 k (mem_filter.mp hk).1).2.1⟩) h39
  have h9b:=d2bc M H K hM hK hKU C
  rw [hEq] at h9b
  change |d3c0 M|≤
    |d3be P H ((Ioc 1 K).filter Odd)|+
    |d3be P H ((Ioc K (2*M)).filter Odd)|+
    |d3c3 P H G|+|d3c3 P H E| at h9b
  apply h9b.trans
  have hAll:=add_le_add (add_le_add (add_le_add h98 hBig) h49) hBad
  convert hAll using 1 <;> ring
end N42

namespace Na4
open Filter N9f Na6
open scoped Topology
noncomputable def tailD (L:ℝ):ℕ:=⌈L^4⌉₊
noncomputable def tailT (L:ℝ):ℝ:=Real.exp (L^(1/65536:ℝ))
noncomputable def d18e (L:ℝ):ℕ:=⌈tailT L*(tailD L:ℝ)^4⌉₊
noncomputable def d1fa (L:ℝ):ℕ:=⌈Real.exp (2*L^(15/16:ℝ))⌉₊
noncomputable def d2b (L:ℝ):ℕ:=⌈4*L⌉₊
theorem d3b (x:ℝ) (hx:1≤ x):(⌈x⌉₊:ℝ)≤2*x:=by
  have h:=Nat.ceil_lt_add_one (show 0≤ x by linarith)
  linarith
theorem d376 (L:ℝ) (hL:1≤ L):
    1≤(tailD L:ℝ) ∧ (tailD L:ℝ)≤2*L^4 ∧ 2≤ tailT L:=by
  have hL0:0≤ L:=by linarith
  have h4:1≤ L^4:=one_le_pow₀ hL
  have hLo:L^4≤(tailD L:ℝ):=Nat.le_ceil _
  have hHi:(tailD L:ℝ)≤2*L^4:=d3b _ h4
  have hPow:1≤ L^(1/65536:ℝ):=Real.one_le_rpow hL (by norm_num)
  have hExp:=Real.add_one_le_exp (L^(1/65536:ℝ))
  exact ⟨h4.trans hLo,hHi,by dsimp [tailT];linarith only [hPow,hExp]⟩
theorem d18f (L:ℝ) (hL:1≤ L):
    (tailD L:ℝ)≤(d18e L:ℝ) ∧ tailT L*(tailD L:ℝ)^2≤(d18e L:ℝ):=by
  obtain ⟨hD,hDu,hT⟩:=d376 L hL
  have hLo:tailT L*(tailD L:ℝ)^4≤(d18e L:ℝ):=Nat.le_ceil _
  have hD2:(tailD L:ℝ)^2≤(tailD L:ℝ)^4:=pow_le_pow_right₀ hD (by decide)
  have hDD:(tailD L:ℝ)≤(tailD L:ℝ)^2:=by nlinarith only [hD]
  have hMul:=mul_le_mul_of_nonneg_left hD2 (by linarith:0≤ tailT L)
  have h13:(tailD L:ℝ)^2≤ tailT L*(tailD L:ℝ)^2:=by
    have h:=mul_le_mul_of_nonneg_right hT (sq_nonneg (tailD L:ℝ))
    nlinarith only [h,sq_nonneg (tailD L:ℝ)]
  exact ⟨hDD.trans (h13.trans (hMul.trans hLo)),hMul.trans hLo⟩
theorem d190 (L:ℝ) (hL:1≤ L):
    Real.log (d18e L:ℝ)≤5*Real.log 2+L^(1/65536:ℝ)+16*Real.log L:=by
  obtain ⟨hD,hDu,hT⟩:=d376 L hL
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hD0:0<(tailD L:ℝ):=by linarith
  have hT0:0< tailT L:=Real.exp_pos _
  have hX:1≤ tailT L*(tailD L:ℝ)^4:=by
    have hD4:1≤(tailD L:ℝ)^4:=one_le_pow₀ hD
    have h:=mul_le_mul (show 1≤ tailT L by linarith) hD4 (by norm_num:(0:ℝ)≤1) hT0.le
    simpa only [one_mul] using h
  have hCut:1≤(d18e L:ℝ):=hX.trans (Nat.le_ceil _)
  have h6a:Real.log (tailD L:ℝ)≤ Real.log 2+4*Real.log L:=by
    have h:=Real.log_le_log hD0 hDu
    rwa [Real.log_mul (by norm_num:(2:ℝ)≠0) (ne_of_gt (pow_pos hL0 4)),Real.log_pow] at h
  have hLog:=Real.log_le_log (show 0<(d18e L:ℝ) by linarith) (d3b _ hX)
  have hX0:tailT L*(tailD L:ℝ)^4≠0:=ne_of_gt (by positivity)
  rw [Real.log_mul (by norm_num:(2:ℝ)≠0) hX0,
    Real.log_mul (ne_of_gt hT0) (ne_of_gt (pow_pos hD0 4)),
    Real.log_pow,tailT,Real.log_exp] at hLog
  norm_num at hLog h6a ⊢
  linarith only [hLog,h6a]
theorem de0:
    ∀ᶠL:ℝ in atTop,Real.log (d18e L:ℝ)≤2*L^(1/65536:ℝ):=by
  filter_upwards [dd4 (5*Real.log 2) 16 (1/65536:ℝ) 1
    (by norm_num) (by norm_num) (by norm_num),eventually_ge_atTop (1:ℝ)] with L h hL
  have hr:=d190 L hL
  norm_num at h
  linarith only [h,hr]
theorem d2c (L:ℝ) (hL:1≤ L):(d2b L:ℝ)≤5*L:=by
  have h:(d2b L:ℝ)<4*L+1:=Nat.ceil_lt_add_one (by linarith)
  linarith
end Na4

namespace N51
open Na4
theorem d14f (L:ℝ) (H K J D:ℕ) (E:ℝ)
    (hL:1≤ L) (hH:Real.log (H:ℝ)≤2*L^(1/65536:ℝ))
    (hK:Real.log (K:ℝ)≤3*L^(15/16:ℝ)) (hJ:(J:ℝ)≤5*L)
    (hDLo:L^4≤(D:ℝ)) (hDHi:(D:ℝ)≤2*L^4)
    (hE0:0≤ E) (hE:E≤ L^(-(1/16384:ℝ))):
    (2/Real.pi)*(1+Real.log (H:ℝ))*(1+Real.log (K:ℝ))+
    ((6/Real.pi)*(J:ℝ)*E)*(1+Real.log (H:ℝ))+
    (J:ℝ)*(32/(Real.pi*(D:ℝ)))*(1+L)+
    (4/Real.pi)*(1+L)*(D:ℝ)^2*(J:ℝ)*
      Real.exp (-((1/65536:ℝ)/64)*L^(1/65536:ℝ))≤
    (1000/Real.pi)*(L^(15/16+1/65536:ℝ)+L^(1-1/16384+1/65536:ℝ)+L^(-(2:ℝ))+
      L^10*Real.exp (-((1/65536:ℝ)/64)*L^(1/65536:ℝ))):=by
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have hD0:0<(D:ℝ):=(pow_pos hL0 4).trans_le hDLo
  let x:ℝ:=L^(1/65536:ℝ)
  let y:ℝ:=L^(15/16:ℝ)
  let z:ℝ:=L^(-(1/16384:ℝ))
  let e:ℝ:=Real.exp (-((1/65536:ℝ)/64)*L^(1/65536:ℝ))
  have hx:1≤ x:=Real.one_le_rpow hL (by norm_num)
  have hy:1≤ y:=Real.one_le_rpow hL (by norm_num)
  have hz:0≤ z:=Real.rpow_nonneg hL0.le _
  have he:0≤ e:=(Real.exp_pos _).le
  have hH0:0≤1+Real.log (H:ℝ):=by linarith only [Real.log_natCast_nonneg H]
  have hK0:0≤1+Real.log (K:ℝ):=by linarith only [Real.log_natCast_nonneg K]
  have hH':1+Real.log (H:ℝ)≤3*x:=by dsimp [x] at hx ⊢;linarith only [hH,hx]
  have hK':1+Real.log (K:ℝ)≤4*y:=by dsimp [y] at hy ⊢;linarith only [hK,hy]
  have hOne:1+L≤2*L:=by linarith
  have h28:∀a:ℝ,a≤1000→a/Real.pi≤1000/Real.pi:=fun a ha=>
    div_le_div_of_nonneg_right ha Real.pi_pos.le
  have h98:(2/Real.pi)*(1+Real.log (H:ℝ))*(1+Real.log (K:ℝ))≤
      (1000/Real.pi)*(x*y):=by
    have hm:=mul_le_mul hH' hK' hK0 (show 0≤3*x by linarith only [hx])
    calc
      _≤(2/Real.pi)*((3*x)*(4*y)):=by
        have h:=mul_le_mul_of_nonneg_left hm (show 0≤2/Real.pi by positivity)
        simpa only [mul_assoc] using h
      _=(24/Real.pi)*(x*y):=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (h28 24 (by norm_num)) (by positivity)
  have hBig:((6/Real.pi)*(J:ℝ)*E)*(1+Real.log (H:ℝ))≤
      (1000/Real.pi)*(L*z*x):=by
    have hEH:=mul_le_mul hE hH' hH0 hz
    have h80:=mul_le_mul hJ hEH (mul_nonneg hE0 hH0) (show 0≤5*L by positivity)
    calc
      _≤(6/Real.pi)*((5*L)*(z*(3*x))):=by
        have h:=mul_le_mul_of_nonneg_left h80 (show 0≤6/Real.pi by positivity)
        simpa only [mul_assoc] using h
      _=(90/Real.pi)*(L*z*x):=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (h28 90 (by norm_num)) (by positivity)
  have hGen:(J:ℝ)*(32/(Real.pi*(D:ℝ)))*(1+L)≤(1000/Real.pi)*L^(-(2:ℝ)):=by
    have hm:=mul_le_mul hJ hOne (show 0≤1+L by linarith) (show 0≤5*L by positivity)
    have hm':(J:ℝ)*(1+L)≤10*L^2:=by nlinarith only [hm]
    calc
      _=(32/Real.pi)*((J:ℝ)*(1+L))/(D:ℝ):=by
        field_simp [Real.pi_ne_zero,ne_of_gt hD0] <;> ring
      _≤(32/Real.pi)*(10*L^2)/(D:ℝ):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by positivity)) hD0.le
      _≤(32/Real.pi)*(10*L^2)/(L^4):=
        div_le_div_of_nonneg_left (by positivity) (pow_pos hL0 4) hDLo
      _=(320/Real.pi)*L^(-(2:ℝ)):=by
        simp only [Real.rpow_neg hL0.le,Real.rpow_ofNat]
        field_simp [Real.pi_ne_zero,ne_of_gt hL0] <;> ring
      _≤ _:=mul_le_mul_of_nonneg_right (h28 320 (by norm_num)) (Real.rpow_nonneg hL0.le _)
  have hBad:(4/Real.pi)*(1+L)*(D:ℝ)^2*(J:ℝ)*e≤
      (1000/Real.pi)*(L^10*e):=by
    have hSq:(D:ℝ)^2≤4*L^8:=by
      have h:(D:ℝ)^2≤(2*L^4)^2:=
        (sq_le_sq₀ (Nat.cast_nonneg D) (by positivity)).mpr hDHi
      nlinarith only [h]
    have h81:=mul_le_mul hOne hSq (sq_nonneg (D:ℝ)) (show 0≤2*L by positivity)
    have h82:=mul_le_mul h81 hJ (Nat.cast_nonneg J)
      (mul_nonneg (show 0≤2*L by positivity) (by positivity:0≤4*L^8))
    calc
      _≤(4/Real.pi)*(((2*L)*(4*L^8))*(5*L))*e:=by
        have h:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h82 (show 0≤4/Real.pi by positivity)) he
        simpa only [mul_assoc] using h
      _=(160/Real.pi)*(L^10*e):=by ring
      _≤ _:=mul_le_mul_of_nonneg_right (h28 160 (by norm_num)) (by positivity)
  have hxy:x*y=L^(15/16+1/65536:ℝ):=by
    dsimp [x,y]
    rw [←Real.rpow_add hL0]
    congr 1
    ring
  have hLzx:L*z*x=L^(1-1/16384+1/65536:ℝ):=by
    calc
      _=L^(1:ℝ)*L^(-(1/16384:ℝ))*L^(1/65536:ℝ):=by rw [Real.rpow_one]
      _=L^((1:ℝ)+(-(1/16384:ℝ))+(1/65536:ℝ)):=by
        rw [←Real.rpow_add hL0,←Real.rpow_add hL0]
      _=_:=by rfl
  rw [hxy] at h98
  rw [hLzx] at hBig
  dsimp [e] at hBad
  have h:=add_le_add (add_le_add (add_le_add h98 hBig) hGen) hBad
  calc
    _≤ _:=h
    _=_:=by ring
end N51

namespace N65
open Filter
open scoped Topology
theorem d19b (t D:ℝ) (ht:52≤ t) (hLo:t^2≤ D) (hHi:D≤ t^2+1):
    4/D+(24/t^4)*Real.sqrt D≤1/t:=by
  have ht0:0< t:=by linarith
  have hD0:0< D:=(sq_pos_of_pos ht0).trans_le hLo
  have hSq:1≤ t^2:=by
    have h:=mul_nonneg (show 0≤ t-1 by linarith) (show 0≤ t+1 by linarith)
    nlinarith only [h]
  have hS:Real.sqrt D≤2*t:=Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hHi,hSq]⟩
  have h1:4/D≤4/t^2:=div_le_div_of_nonneg_left (by norm_num) (pow_pos ht0 2) hLo
  have h2:(24/t^4)*Real.sqrt D≤48/t^3:=by
    calc
      _≤(24/t^4)*(2*t):=mul_le_mul_of_nonneg_left hS (by positivity)
      _=_:=by field_simp [ne_of_gt ht0] <;> ring
  have hPow:t^2≤ t^3:=by
    have h:=mul_nonneg (sq_nonneg t) (show 0≤ t-1 by linarith)
    nlinarith only [h]
  have h3:48/t^3≤48/t^2:=div_le_div_of_nonneg_left (by norm_num) (pow_pos ht0 2) hPow
  have h4:52/t^2≤1/t:=by
    apply (div_le_div_iff₀ (pow_pos ht0 2) ht0).mpr
    have h:=mul_le_mul_of_nonneg_right ht ht0.le
    nlinarith only [h]
  calc
    _≤4/t^2+48/t^3:=add_le_add h1 h2
    _≤4/t^2+48/t^2:=add_le_add le_rfl h3
    _=52/t^2:=by ring
    _≤1/t:=h4
noncomputable def headD (L:ℝ):ℕ:=⌈(L^(1/16384:ℝ))^2⌉₊
theorem de1:
    ∀ᶠL:ℝ in atTop,2≤ headD L ∧
      4/(headD L:ℝ)+24*L^(-(1/4096:ℝ))*Real.sqrt (headD L:ℝ)≤ L^(-(1/16384:ℝ)):=by
  have hδ:0<(1/16384:ℝ):=by norm_num
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hδ).eventually (eventually_ge_atTop (52:ℝ))] with L hL h7c
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  let t:ℝ:=L^(1/16384:ℝ)
  have ht:52≤ t:=h7c
  have hLo:t^2≤(headD L:ℝ):=Nat.le_ceil _
  have hHi:(headD L:ℝ)≤ t^2+1:=(Nat.ceil_lt_add_one (sq_nonneg t)).le
  have hD:2≤ headD L:=by
    have hSq:4≤ t^2:=by
      have h:=mul_nonneg (show 0≤ t-2 by linarith) (show 0≤ t+2 by linarith)
      nlinarith only [h]
    have h88:(2:ℝ)≤(headD L:ℝ):=by linarith only [hLo,hSq]
    exact_mod_cast h88
  have hPow:t^4=L^(1/4096:ℝ):=by
    dsimp [t]
    rw [←Real.rpow_mul_natCast hL0.le]
    norm_num
  have hE:L^(-(1/4096:ℝ))=1/t^4:=by
    rw [Real.rpow_neg hL0.le,←hPow,one_div]
  have hR:L^(-(1/16384:ℝ))=1/t:=by
    simp only [t,Real.rpow_neg hL0.le,one_div]
  refine ⟨hD,?_⟩
  rw [hE,hR]
  have h:=d19b t (headD L:ℝ) ht hLo hHi
  convert h using 1 <;> ring
end N65

namespace Na3
open Filter Na4 N65
open N9f Na6
open scoped Topology
theorem d1fb (L:ℝ) (hL:1≤ L):
    Real.log (d1fa L:ℝ)≤3*L^(15/16:ℝ):=by
  have hPow:1≤ L^(15/16:ℝ):=Real.one_le_rpow hL (by norm_num)
  have hX:1≤ Real.exp (2*L^(15/16:ℝ)):=Real.one_le_exp (by linarith only [hPow])
  have hCut:1≤(d1fa L:ℝ):=hX.trans (Nat.le_ceil _)
  have hLog:=Real.log_le_log (show 0<(d1fa L:ℝ) by linarith)
    (d3b (Real.exp (2*L^(15/16:ℝ))) hX)
  rw [Real.log_mul (by norm_num:(2:ℝ)≠0) (ne_of_gt (Real.exp_pos _)),Real.log_exp] at hLog
  have h2:Real.log 2≤1:=by
    have h:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)
    norm_num at h ⊢
    exact h
  linarith only [hLog,hPow,h2]
theorem ddf:
    ∀ᶠL:ℝ in atTop,d18e L≤ d1fa L:=by
  filter_upwards [de0,eventually_ge_atTop (1:ℝ)] with L hLog hL
  have hPow:L^(1/65536:ℝ)≤ L^(15/16:ℝ):=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  have hH:0<(d18e L:ℝ):=by
    obtain ⟨hD,hDu,hT⟩:=d376 L hL
    have hh:=(d18f L hL).1
    linarith only [hD,hh]
  have h67:Real.log (d18e L:ℝ)≤2*L^(15/16:ℝ):=by linarith only [hLog,hPow]
  have hExp:=Real.exp_le_exp.mpr h67
  rw [Real.exp_log hH] at hExp
  have hCut:Real.exp (2*L^(15/16:ℝ))≤(d1fa L:ℝ):=Nat.le_ceil _
  exact_mod_cast hExp.trans hCut
theorem de5:
    ∀ᶠL:ℝ in atTop,(d1fa L:ℝ)< Real.exp L:=by
  filter_upwards [de9 (15/16:ℝ) 1 3 (1/2) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L h7c hL
  have hLog:=d1fb L hL
  simp only [Real.rpow_one] at h7c
  have h67:Real.log (d1fa L:ℝ)< L:=by linarith only [hLog,h7c,hL]
  have hCut:0<(d1fa L:ℝ):=by
    have hPow:0< L^(15/16:ℝ):=Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hL) _
    have hX:1≤ Real.exp (2*L^(15/16:ℝ)):=Real.one_le_exp (by linarith)
    have hC:Real.exp (2*L^(15/16:ℝ))≤(d1fa L:ℝ):=Nat.le_ceil _
    linarith
  have h:=Real.exp_lt_exp.mpr h67
  rwa [Real.exp_log hCut] at h
theorem de4:
    ∀ᶠL:ℝ in atTop,Real.exp (L^(15/16:ℝ))≤((d1fa L/2:ℕ):ℝ):=by
  filter_upwards [(tendsto_rpow_atTop (by norm_num:0<(15/16:ℝ))).eventually
    (eventually_ge_atTop (4:ℝ))] with L hPow
  let X:ℝ:=Real.exp (L^(15/16:ℝ))
  have hX:4≤ X:=by have h:=Real.add_one_le_exp (L^(15/16:ℝ));dsimp [X];linarith
  have hX2:Real.exp (2*L^(15/16:ℝ))=X^2:=by
    rw [two_mul,Real.exp_add,pow_two]
  have hK:X^2≤(d1fa L:ℝ):=by rw [←hX2];exact Nat.le_ceil _
  have hNat:d1fa L≤2*(d1fa L/2)+1:=by
    have hmod:=Nat.mod_lt (d1fa L) (by decide:0<2)
    have hdiv:=Nat.mod_add_div (d1fa L) 2
    omega
  have hKR:(d1fa L:ℝ)≤2*((d1fa L/2:ℕ):ℝ)+1:=by exact_mod_cast hNat
  have h80:=mul_nonneg (show 0≤ X-3 by linarith) (show 0≤ X+1 by linarith)
  nlinarith only [hK,hKR,h80]
theorem df2:
    ∀ᶠL:ℝ in atTop,(tailD L:ℝ)^2< Real.exp L:=by
  filter_upwards [dd4 (2*Real.log 2) 8 1 (1/2)
    (by norm_num) (by norm_num) (by norm_num),eventually_ge_atTop (1:ℝ)] with L h1b hL
  obtain ⟨hD,hDu,hT⟩:=d376 L hL
  have hD0:0<(tailD L:ℝ):=by linarith
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  have h6a:Real.log (tailD L:ℝ)≤ Real.log 2+4*Real.log L:=by
    have h:=Real.log_le_log hD0 hDu
    rwa [Real.log_mul (by norm_num:(2:ℝ)≠0) (ne_of_gt (pow_pos hL0 4)),Real.log_pow] at h
  simp only [Real.rpow_one] at h1b
  have hLog:Real.log ((tailD L:ℝ)^2)< L:=by
    rw [Real.log_pow]
    norm_num
    linarith only [h6a,h1b,hL]
  have h:=Real.exp_lt_exp.mpr hLog
  rwa [Real.exp_log (pow_pos hD0 2)] at h
theorem d191 (L:ℝ) (hL:1≤ L):headD L≤ tailD L:=by
  apply Nat.ceil_mono
  have hL0:0≤ L:=by linarith
  rw [←Real.rpow_mul_natCast hL0]
  have h:L^((1/16384:ℝ)*2)≤ L^(4:ℝ):=
    Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  simpa only [Nat.cast_ofNat,Real.rpow_ofNat] using h
end Na3

namespace Na2
open Filter Na4 Na3 N65
open N8
open scoped Topology
structure d2 (P:ℕ) (L:ℝ):Prop where
  log_ge_two:2≤ L
  tailD_two:2≤ tailD L
  tailD_head:tailD L≤ d18e L
  head_modulus:d18e L≤ d1fa L
  modulus_lt:d1fa L< P
  tail_square_lt:(tailD L)^2< P
  headD_two:2≤ headD L
  head_square_lt:(headD L)^2< P
  binary_capacity:P≤2^(d2b L)
  tailT_two:2≤ tailT L
  head_large:tailT L*(tailD L:ℝ)^2≤(d18e L:ℝ)
  inverse_prefix:Real.exp (L^(15/16:ℝ))≤((d1fa L/2:ℕ):ℝ)
  head_log:Real.log (d18e L:ℝ)≤2*L^(1/65536:ℝ)
  modulus_log:Real.log (d1fa L:ℝ)≤3*L^(15/16:ℝ)
  binary_count:(d2b L:ℝ)≤5*L
  tailD_lower:L^4≤(tailD L:ℝ)
  tailD_upper:(tailD L:ℝ)≤2*L^4
  head_smoothing_nonneg:0≤4/(headD L:ℝ)+24*L^(-(1/4096:ℝ))*Real.sqrt (headD L:ℝ)
  head_smoothing:4/(headD L:ℝ)+24*L^(-(1/4096:ℝ))*Real.sqrt (headD L:ℝ)≤ L^(-(1/16384:ℝ))
theorem df5:∀ᶠP:ℕ in atTop,d2 P (Real.log (P:ℝ)):=by
  have hLog:Tendsto (fun P:ℕ=> Real.log (P:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [
    hLog.eventually (eventually_ge_atTop (2:ℝ)),
    hLog.eventually ddf,
    hLog.eventually de5,
    hLog.eventually de4,
    hLog.eventually df2,
    hLog.eventually de0,
    hLog.eventually de1,
    eventually_ge_atTop (1:ℕ)] with P hL hHK hKP h7d hD2 h52 h99 hP
  let L:ℝ:=Real.log (P:ℝ)
  have hL1:1≤ L:=by dsimp [L];linarith only [hL]
  have hPR:0<(P:ℝ):=Nat.cast_pos.mpr (by omega)
  have hExp:Real.exp L=(P:ℝ):=Real.exp_log hPR
  have h5f:(d1fa L:ℝ)<(P:ℝ):=by rw [←hExp];exact hKP
  have h5e:d1fa L< P:=by exact_mod_cast h5f
  have h2e:(tailD L:ℝ)^2<(P:ℝ):=by rw [←hExp];exact hD2
  have h2d:(tailD L)^2< P:=by exact_mod_cast h2e
  have hDH:tailD L≤ d18e L:=by exact_mod_cast (d18f L hL1).1
  have h31:headD L≤ tailD L:=d191 L hL1
  have h32:(headD L)^2≤(tailD L)^2:=pow_le_pow_left₀ (Nat.zero_le _) h31 2
  have hDt2:2≤ tailD L:=by
    have hLow:L^4≤(tailD L:ℝ):=Nat.le_ceil _
    have h13:(2:ℝ)≤ L:=hL
    have hPow:(2:ℝ)^4≤ L^4:=pow_le_pow_left₀ (by norm_num) h13 4
    have h2f:(2:ℝ)≤(tailD L:ℝ):=by norm_num at hPow;linarith only [hPow,hLow]
    exact_mod_cast h2f
  obtain ⟨hD,hDu,hT⟩:=d376 L hL1
  have h9a:0≤4/(headD L:ℝ)+24*L^(-(1/4096:ℝ))*Real.sqrt (headD L:ℝ):=by
    apply add_nonneg (by positivity)
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith:0≤ L) _))
      (Real.sqrt_nonneg _)
  exact {
    log_ge_two:=hL
    tailD_two:=hDt2
    tailD_head:=hDH
    head_modulus:=hHK
    modulus_lt:=h5e
    tail_square_lt:=h2d
    headD_two:=h99.1
    head_square_lt:=h32.trans_lt h2d
    binary_capacity:=d2e P (by omega)
    tailT_two:=hT
    head_large:=(d18f L hL1).2
    inverse_prefix:=h7d
    head_log:=h52
    modulus_log:=d1fb L hL1
    binary_count:=d2c L hL1
    tailD_lower:=Nat.le_ceil _
    tailD_upper:=hDu
    head_smoothing_nonneg:=h9a
    head_smoothing:=h99.2 }
end Na2

namespace N37
open Filter Na6 N3c
open scoped Topology
theorem df4 (C epsilon:ℝ) (hC:0< C) (heps:0< epsilon):
    ∀ᶠL:ℝ in atTop,
      C*(L^(15/16+1/65536:ℝ)+L^(1-1/16384+1/65536:ℝ)+L^(-(2:ℝ))+
        L^10*Real.exp (-((1/65536:ℝ)/64)*L^(1/65536:ℝ)))≤ epsilon*L:=by
  have he:0< epsilon/4:=by positivity
  have hce:0< epsilon/(4*C):=by positivity
  filter_upwards [
    de9 (15/16+1/65536:ℝ) 1 C (epsilon/4) (by norm_num) hC he,
    de9 (1-1/16384+1/65536:ℝ) 1 C (epsilon/4) (by norm_num) hC he,
    de9 (-2) 1 C (epsilon/4) (by norm_num) hC he,
    dd9 (1/65536:ℝ) ((1/65536:ℝ)/64) (epsilon/(4*C)) 10
      (by norm_num) (by norm_num) hce (by norm_num),
    eventually_ge_atTop (1:ℝ)] with L h1 h2 h3 h4 hL
  have hL0:0< L:=lt_of_lt_of_le zero_lt_one hL
  simp only [Real.rpow_one] at h1 h2 h3
  have hInv:L^10*L^(-(10:ℝ))=1:=by
    simp only [Real.rpow_neg hL0.le,Real.rpow_ofNat]
    exact mul_inv_cancel₀ (pow_ne_zero 10 (ne_of_gt hL0))
  have hExp:C*(L^10*Real.exp (-((1/65536:ℝ)/64)*L^(1/65536:ℝ)))≤ epsilon/4:=by
    calc
      _≤ C*(L^10*((epsilon/(4*C))*L^(-(10:ℝ)))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (pow_nonneg hL0.le 10)) hC.le
      _=(C*(epsilon/(4*C)))*(L^10*L^(-(10:ℝ))):=by ring
      _=epsilon/4:=by rw [hInv,mul_one];field_simp [ne_of_gt hC]
  have h41:C*(L^10*Real.exp (-((1/65536:ℝ)/64)*L^(1/65536:ℝ)))≤(epsilon/4)*L:=
    hExp.trans (by nlinarith only [hL,heps])
  nlinarith only [h1,h2,h3,h41]
end N37

namespace ThetaEventualRemainder
open Filter N42 N51 Na2
open Na4 N65 N37
open N55
open scoped Topology
theorem eventually_remainder_log_bound:
    ∀ᶠP:ℕ in atTop,∀hp:P.Prime,letI:Fact P.Prime:=⟨hp⟩;Odd P→
      -Real.log (P:ℝ)/(16*Real.pi)≤ d3c0 (P/2):=by
  have hC:0<1000/Real.pi:=by positivity
  have heps:0<1/(16*Real.pi):=by positivity
  have hLog:Tendsto (fun P:ℕ=> Real.log (P:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_remainder_four_costs (1/65536:ℝ) (by norm_num) (by norm_num),
    df5,
    hLog.eventually (df4 (1000/Real.pi) (1/(16*Real.pi)) hC heps)]
    with P h43 h30 h6
  intro hp
  letI:Fact P.Prime:=⟨hp⟩
  intro hOdd
  let L:ℝ:=Real.log (P:ℝ)
  have hEq:2*(P/2)+1=P:=by
    have h:=Nat.odd_iff.mp hOdd
    have hd:=Nat.mod_add_div P 2
    omega
  have hRaw:=h43 hp hOdd (P/2) (tailD L) (headD L) (d18e L) (d1fa L) (d2b L)
    hEq h30.tailD_two h30.tailD_head h30.head_modulus h30.modulus_lt h30.tail_square_lt
    h30.headD_two h30.head_square_lt h30.binary_capacity h30.tailT_two h30.head_large
    h30.inverse_prefix
  have h8d:=d14f L (d18e L) (d1fa L) (d2b L) (tailD L)
    (4/(headD L:ℝ)+24*L^(-(1/4096:ℝ))*Real.sqrt (headD L:ℝ))
    (by have h:=h30.log_ge_two;linarith) h30.head_log h30.modulus_log h30.binary_count
    h30.tailD_lower h30.tailD_upper h30.head_smoothing_nonneg h30.head_smoothing
  have h29:|d3c0 (P/2)|≤
      (1000/Real.pi)*(L^(15/16+1/65536:ℝ)+L^(1-1/16384+1/65536:ℝ)+L^(-(2:ℝ))+
        L^10*Real.exp (-((1/65536:ℝ)/64)*L^(1/65536:ℝ))):=by
    apply hRaw.trans
    simpa only [Nat.cast_pow] using h8d
  have hAbs:|d3c0 (P/2)|≤ L/(16*Real.pi):=by
    have h:|d3c0 (P/2)|≤(1/(16*Real.pi))*L:=h29.trans h6
    calc
      _≤(1/(16*Real.pi))*L:=h
      _=L/(16*Real.pi):=by ring
  have hLow:-(L/(16*Real.pi))≤ d3c0 (P/2):=
    (neg_le_neg hAbs).trans (neg_abs_le _)
  simpa only [neg_div] using hLow
end ThetaEventualRemainder

namespace N5a
open Finset Filter N55
open scoped Topology
theorem d13a (M:ℕ) (hM:6≤ M):
    (((2*M+1:ℕ):ℝ)/(2*Real.pi^2))*Real.log ((2*M+1:ℕ):ℝ)≤ d130 M:=by
  let q:ℕ:=M/2+1
  have hq:4≤ q:=by dsimp [q];omega
  have hM2:M+1≤2*q:=by dsimp [q];omega
  have hq2:4*q≤ q^2:=by nlinarith only [Nat.mul_le_mul_left q hq]
  have hSq:2*M+1≤ q^2:=by nlinarith only [hM2,hq2]
  have hPR:0<((2*M+1:ℕ):ℝ):=by positivity
  have hqR:0<(q:ℝ):=by exact_mod_cast (show 0< q by omega)
  have hlog:Real.log ((2*M+1:ℕ):ℝ)≤2*Real.log (q:ℝ):=by
    have h:=Real.log_le_log hPR (show ((2*M+1:ℕ):ℝ)≤((q^2:ℕ):ℝ) by exact_mod_cast hSq)
    rw [Nat.cast_pow,Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have h13:=d131 M (by omega)
  have hqE:(((M/2:ℕ):ℝ)+1)=(q:ℝ):=by dsimp [q];push_cast;rfl
  rw [hqE] at h13
  have hscaled:=mul_le_mul_of_nonneg_left hlog
    (show 0≤((2*M+1:ℕ):ℝ)/(2*Real.pi^2) by positivity)
  have he:(((2*M+1:ℕ):ℝ)/(2*Real.pi^2))*(2*Real.log (q:ℝ))=
      (((2*M+1:ℕ):ℝ)/Real.pi^2)*Real.log (q:ℝ):=by ring
  rw [he] at hscaled
  exact hscaled.trans h13
theorem db (M:ℕ) (hp:(2*M+1).Prime) (hM:6≤ M)
    (hRem:-Real.log ((2*M+1:ℕ):ℝ)/(16*Real.pi)≤ d3c0 M):
    (((2*M+1:ℕ):ℝ)/(4*Real.pi^2))*Real.log ((2*M+1:ℕ):ℝ)≤
      (Nc6.S (2*M+1):ℝ):=by
  have hP:0<((2*M+1:ℕ):ℝ):=by positivity
  have h44:=d13a M hM
  have hW:=mul_le_mul_of_nonneg_left hRem
    (show 0≤4*((2*M+1:ℕ):ℝ)/Real.pi by positivity)
  calc
    _=(((2*M+1:ℕ):ℝ)/(2*Real.pi^2))*Real.log ((2*M+1:ℕ):ℝ)+
        (4*((2*M+1:ℕ):ℝ)/Real.pi)*(-Real.log ((2*M+1:ℕ):ℝ)/(16*Real.pi)):=by
      field_simp [Real.pi_ne_zero] <;> ring
    _≤ d130 M+(4*((2*M+1:ℕ):ℝ)/Real.pi)*d3c0 M:=add_le_add h44 hW
    _≤ _:=S_ge_first_plus_full_weight M hp
theorem dd1 (S:ℕ→ℤ) (c:ℝ) (hc:0< c)
    (h:∀ᶠP:ℕ in atTop,P.Prime→Odd P→c*(P:ℝ)*Real.log (P:ℝ)≤(S P:ℝ)):
    ∀n:ℕ,∀ᶠP:ℕ in atTop,P.Prime→Odd P→(n:ℤ)*(P:ℤ)< S P:=by
  intro n
  have hLog:Tendsto (fun P:ℕ=> Real.log (P:ℝ)) atTop atTop:=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [h,hLog.eventually (eventually_gt_atTop ((n:ℝ)/c))] with P hP hL
  intro hp hOdd
  have hPR:0<(P:ℝ):=by exact_mod_cast hp.pos
  have hn:(n:ℝ)< c*Real.log (P:ℝ):=by
    have hMul:(n:ℝ)< Real.log (P:ℝ)*c:=(div_lt_iff₀ hc).mp hL
    simpa only [mul_comm] using hMul
  have h80:=mul_lt_mul_of_pos_right hn hPR
  have hSP:=hP hp hOdd
  have h42:(n:ℝ)*(P:ℝ)<(S P:ℝ):=by nlinarith only [h80,hSP]
  exact_mod_cast h42
end N5a

namespace ThetaEventualGrowth
open Filter ThetaEventualRemainder N5a
open scoped Topology
theorem eventually_theta_log_lower:
    ∀ᶠP:ℕ in atTop,P.Prime→Odd P→
      (1/(4*Real.pi^2))*(P:ℝ)*Real.log (P:ℝ)≤(Nc6.S P:ℝ):=by
  filter_upwards [eventually_remainder_log_bound,eventually_ge_atTop (13:ℕ)] with P hRem hP
  intro hp hOdd
  letI:Fact P.Prime:=⟨hp⟩
  have hEq:2*(P/2)+1=P:=by
    have h:=Nat.odd_iff.mp hOdd
    have hd:=Nat.mod_add_div P 2
    omega
  have hM:(2*(P/2)+1).Prime:=by rw [hEq];exact hp
  have hM6:6≤ P/2:=by omega
  have hR:=hRem hp hOdd
  have h6c:=db (P/2) hM hM6 (by simpa only [hEq] using hR)
  rw [hEq] at h6c
  convert h6c using 1 <;> ring
theorem theta_eventual_growth:
    ∀n:ℕ,∀ᶠP:ℕ in atTop,P.Prime→Odd P→(n:ℤ)*(P:ℤ)< Nc6.S P:=
  dd1 Nc6.S (1/(4*Real.pi^2)) (by positivity) eventually_theta_log_lower
end ThetaEventualGrowth

private theorem thetaResearchS_eqCanonical (P : ℕ) :
    Nc6.S P=Arxiv.«2501.03234».S P :=rfl

end OMATheta44

open Filter in
theorem OMA.solution : type_of% @Arxiv.«2501.03234».conjecture_4_4 :=by
  intro n
  filter_upwards [OMATheta44.ThetaEventualGrowth.theta_eventual_growth n] with P hP
  intro hp hOdd
  have h:=hP hp hOdd
  rw [OMATheta44.thetaResearchS_eqCanonical] at h
  exact_mod_cast h
