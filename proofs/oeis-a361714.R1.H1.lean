import OMAReductions.R_oeis_a361714_R1

-- Derived from the merged proof of oeis-a361714.
-- Its declarations are copied below and its main theorem is renamed ancestor_main;
-- the step is a special case of that statement.

/-!
# OEIS A361714

The prime-power localization and weighted reciprocal-sum infrastructure is
adapted from the checked A361715 proof in open-math-agents PR #17970:
https://github.com/lefttosolve2/open-math-agents/pull/17970.
This adaptation replaces its q143 (1-x)^2*(1+x) by (1+x)^2*(1-x),
reproves the signed binomial factorization and affected product/shell formulas,
and transports an auxiliary integer sum to the exact signed target at odd n.
The prime-level proof is new here: q104 of harmonic prefixes proves the
mixed harmonic sum H_{1,3} vanishes modulo p, and the cubic factorization then
gives the required modulus p^5. The predecessor's final theorem is not used.
The predecessor credits its localization infrastructure to @physbuzz's A008793
proof (PR #13260) and the rectangular-box formalization for A352656.
-/


/-!
# OEIS A361714

Peter Bala conjectured the adjacent prime-power congruence for this
binomial sum. His prime-level note (https://oeis.org/A361714/a361715.pdf)
factors each nonzero-index q118 into a cubic prefactor and a product
of shifted ratios. Here that factorization is used at arbitrary prime powers. Separate indices divisible by the
scaling prime, then group the difference by their valuations. Only
the final two nonunit groups need weighted reciprocal-sum cancellation.
The unit group is handled by complete residue blocks and two low-level
expansions.

The localization and prime-power reduction infrastructure is adapted
from @physbuzz's A008793 proof (open-math-agents PR 13260) and our
rectangular-box formalization for A352656.
-/

namespace A361714

open Finset

def q118 (n k : ℕ) : ℤ := (-1)^(k+1)*(n.choose k)*((n+k-1).choose k)^2

noncomputable def a (n:ℕ):ℤ := 1+∑k∈Ico 1 n,q118 n k

def q26 {R : Type*} [CommRing R] (x : R) : R := (1+x)^2*(1-x)

def q143 (n k : ℕ) : ℚ := ∏ j ∈ Ico 1 k, q26 ((n:ℚ)/j)

lemma q121 (n k : ℕ) (_hn : 0<n) (hk : k<n) :
    (q118 n (k+1):ℚ)*(k+1)^3 = -(q118 n k:ℚ)*((n:ℚ)-k)*(n+k)^2 := by
  have hd := Nat.add_one_mul_choose_eq (n+k-1) k
  rw [show n+k-1+1=n+k by omega] at hd
  have h₁ : ((n+k:ℕ):ℚ)*((n+k-1).choose k:ℚ) =
      ((n+k).choose (k+1):ℚ)*(k+1) := by exact_mod_cast hd
  have h₂ : (n.choose (k+1):ℚ)*(k+1)=(n.choose k:ℚ)*((n:ℚ)-k) := by
    have h := congrArg (fun z : ℕ => (z:ℚ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hk.le] at h
    exact h
  unfold q118
  rw [show n+(k+1)-1=n+k by omega]
  push_cast
  calc
    _ = (-1:ℚ)^(k+1+1)*((n.choose (k+1):ℚ)*(k+1))*
      (((n+k).choose (k+1):ℚ)*(k+1))^2 := by ring
    _ = _ := by rw [h₂,←h₁,pow_succ]; push_cast; ring

lemma q144 (n k : ℕ) (hk : 1≤k) :
    q143 n (k+1) = q143 n k * q26 ((n:ℚ)/k) := by
  unfold q143
  rw [prod_Ico_succ_top hk]

lemma q119 {n k : ℕ} (hk0 : 0<k) (hk : k≤n) :
    (q118 n k:ℚ) = ((n:ℚ)/k)^3 * q143 n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : k=0
    · subst k
      simp [q118,q143,Nat.choose_one_right]
      ring
    have hk1 : 1≤k := by omega
    have hkn : k<n := by omega
    apply mul_right_cancel₀ (show ((k:ℚ)+1)^3≠0 by positivity)
    rw [q121 n k (by omega) hkn, ih (by omega) hkn.le, q144 n k hk1]
    unfold q26
    push_cast
    have hkq : (k:ℚ)≠0 := by exact_mod_cast h
    have hsq : (k:ℚ)+1≠0 := by positivity
    field_simp [hkq,hsq]
    ring

lemma q117 {n : ℕ} (_hn : 0<n) :
    a n = 1 + ∑ k ∈ Ico 1 n, q118 n k := rfl

end A361714

namespace A361714
open Finset

def q71 (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | ∃ a : ℤ, ∃ b : ℕ, ¬p∣b ∧ q*b=a}
  zero_mem' := ⟨0,1,(Fact.out : p.Prime).not_dvd_one,by simp⟩
  one_mem' := ⟨1,1,(Fact.out : p.Prime).not_dvd_one,by simp⟩
  add_mem' := by
    rintro x y ⟨a,b,hb,he⟩ ⟨c,d,hd,hf⟩
    refine ⟨a*d+c*b,b*d,fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd,?_⟩
    push_cast
    linear_combination (d:ℚ)*he+(b:ℚ)*hf
  mul_mem' := by
    rintro x y ⟨a,b,hb,he⟩ ⟨c,d,hd,hf⟩
    refine ⟨a*c,b*d,fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd,?_⟩
    push_cast
    linear_combination (y*(d:ℚ))*he+(a:ℚ)*hf
  neg_mem' := by
    rintro x ⟨a,b,hb,h⟩
    exact ⟨-a,b,hb,by push_cast; linarith⟩

lemma linv {p : ℕ} [Fact p.Prime] (x : ℕ) (hx : ¬p∣x) : (x:ℚ)⁻¹ ∈ q71 p := by
  have hn : x≠0 := by rintro rfl; simp at hx
  exact ⟨1,x,hx,by simp [hn]⟩

lemma q52 {p : ℕ} [Fact p.Prime] {m : ℤ} {k : ℕ} {u : ℚ}
    (hu : u∈q71 p) (hm : (m:ℚ)=(p:ℚ)^k*u) : (p:ℤ)^k ∣ m := by
  obtain ⟨a,b,hb,he⟩ := hu
  have h : (p:ℤ)^k∣m*(b:ℤ) := by
    refine ⟨a,?_⟩
    exact_mod_cast (show (m:ℚ)*b=(p:ℚ)^k*a by rw [hm,mul_assoc,he])
  have cop : IsCoprime ((p:ℤ)^k) (b:ℤ) := by
    exact (Nat.Coprime.isCoprime ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hb)).pow_left
  exact cop.dvd_of_dvd_mul_right h

lemma q31 {R : Type*} [CommRing R] (z v : R) (k : ℕ) :
    z^2 ∣ (1+z*v)^k-1-z*(k:R)*v := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u*(1+z*v)+(k:R)*v^2,?_⟩
    rw [pow_succ]; push_cast
    linear_combination (1+z*v)*hu

lemma q32 {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (z : R) (v : ι → R) (k : ι → ℕ) :
    z^2 ∣ (∏ x ∈ s, (1+z*v x)^(k x))-1-z*∑ x ∈ s,(k x:R)*v x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨a,ha⟩ := q31 z (v i) (k i)
    obtain ⟨b,hb⟩ := ih
    rw [prod_insert hi,sum_insert hi]
    let w := ∑ x ∈ s,(k x:R)*v x
    let e := ∏ x ∈ s,(1+z*v x)^(k x)
    change e-1-z*w=z^2*b at hb
    change z^2 ∣ (1+z*v i)^(k i)*e-1-z*((k i:R)*v i+w)
    refine ⟨a*e+b+((k i:R)*v i)*(w+z*b),?_⟩
    linear_combination e*ha+(1+z*(k i:R)*v i)*hb

end A361714

/-! Reduction of these rationals modulo a prime power. -/

namespace A361714
variable {p r : ℕ} [Fact p.Prime]

lemma q99 (hr : 0<r) (x : q71 p) :
    ∃ z : ZMod (p^r), ∀ (a : ℤ) (b : ℕ), ¬p∣b → (x:ℚ)*b=a → z*b=a := by
  obtain ⟨a,b,hb,he⟩ := x.property
  have ub := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hb
  refine ⟨(a:ZMod (p^r))*(b:ZMod (p^r))⁻¹,?_⟩
  intro c d hd hf
  have eq : a*(d:ℤ)=c*(b:ℤ) := by
    exact_mod_cast (show (a:ℚ)*d=(c:ℚ)*b by rw [← he,← hf]; ring)
  have eq' := congrArg (fun t : ℤ => (t : ZMod (p^r))) eq
  push_cast at eq'
  have bi := ZMod.mul_inv_of_unit _ ub
  linear_combination (b:ZMod (p^r))⁻¹*eq'+(c:ZMod (p^r))*bi

noncomputable def red (hr : 0<r) (x : q71 p) := (q99 hr x).choose

lemma q97 (hr : 0<r) (x : q71 p) (a : ℤ) (b : ℕ) (hb : ¬p∣b)
    (he : (x:ℚ)*b=a) : red hr x*b=a := (q99 hr x).choose_spec a b hb he

noncomputable def q98 (hr : 0<r) : q71 p →+* ZMod (p^r) where
  toFun := red hr
  map_zero' := by simpa using q97 (p:=p) hr 0 0 1 (Fact.out : p.Prime).not_dvd_one (by simp)
  map_one' := by simpa using q97 (p:=p) hr 1 1 1 (Fact.out : p.Prime).not_dvd_one (by simp)
  map_add' := by
    intro x y
    obtain ⟨a,b,hb,he⟩ := x.property
    obtain ⟨c,d,hd,hf⟩ := y.property
    have hbd : ¬p∣b*d := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd
    have hz := q97 hr (x+y) (a*d+c*b) (b*d) hbd (by push_cast; linear_combination (d:ℚ)*he+(b:ℚ)*hf)
    have hx := q97 hr x a b hb he
    have hy := q97 hr y c d hd hf
    apply ((ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hbd).mul_left_inj.mp
    push_cast at hz ⊢
    linear_combination hz-(d:ZMod (p^r))*hx-(b:ZMod (p^r))*hy
  map_mul' := by
    intro x y
    obtain ⟨a,b,hb,he⟩ := x.property
    obtain ⟨c,d,hd,hf⟩ := y.property
    have hbd : ¬p∣b*d := fun h => ((Fact.out : p.Prime).dvd_mul.mp h).elim hb hd
    have hz := q97 hr (x*y) (a*c) (b*d) hbd (by push_cast; linear_combination (y.val*(d:ℚ))*he+(a:ℚ)*hf)
    have hx := q97 hr x a b hb he
    have hy := q97 hr y c d hd hf
    apply ((ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hbd).mul_left_inj.mp
    push_cast at hz ⊢
    linear_combination hz-(red hr y*(d:ZMod (p^r)))*hx-(a:ZMod (p^r))*hy

lemma q64 (hr : 0<r) (x : q71 p) (h : q98 hr x=0) : (p:q71 p)^r ∣ x := by
  obtain ⟨a,b,hb,he⟩ := x.property
  have hz := q97 hr x a b hb he
  change red hr x = 0 at h
  rw [h,zero_mul] at hz
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz.symm
  let inv : q71 p := ⟨(b:ℚ)⁻¹,linv b hb⟩
  have bn : b≠0 := by rintro rfl; simp at hb
  refine ⟨(k:q71 p)*inv,Subtype.ext ?_⟩
  change (x:ℚ)=(p:ℚ)^r*((k:ℚ)*(b:ℚ)⁻¹)
  field_simp [bn]
  have hq := congrArg (fun t : ℤ => (t:ℚ)) hk
  push_cast at hq
  linear_combination he+hq

noncomputable def q53 (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : ¬p∣k) : q71 p :=
  ⟨(k:ℚ)⁻¹,linv k hk⟩

lemma q96 (hr : 0<r) (k : ℕ) (hk : ¬p∣k) : q98 hr (q53 p k hk)=(k:ZMod (p^r))⁻¹ := by
  have hn : k≠0 := by rintro rfl; simp at hk
  have he := q97 hr (q53 p k hk) 1 k hk (by simp [q53,hn])
  have un := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hk
  change red hr _ = _
  apply un.mul_left_inj.mp
  simpa only [ZMod.inv_mul_of_unit _ un,Int.cast_one] using he

end A361714

/-! Inverse-square sums over complete blocks of residues. -/

namespace A361714
open Finset
variable {p r : ℕ} [Fact p.Prime]

noncomputable def safe (p : ℕ) [Fact p.Prime] (x : ℕ) : q71 p :=
  if h : ¬p∣x then q53 p x h else 0

lemma q105 (x : ℕ) (h : ¬p∣x) : (x:q71 p)*safe p x = 1 := by
  have nz : x≠0 := by rintro rfl; simp at h
  apply Subtype.ext
  simp [safe,h,q53,nz]

noncomputable def q54 (P : ℕ) (z : ZMod P) : ZMod P := by classical exact if IsUnit z then z⁻¹^2 else 0

lemma q124 (modulus : ℕ) [NeZero modulus] (htwo : IsUnit (2 : ZMod modulus)) :
    3*(∑ z : ZMod modulus, q54 modulus z)=0 := by
  classical
  let u := htwo.unit
  have ue : (u:ZMod modulus)=2 := htwo.unit_spec
  have perm := Equiv.sum_comp u.mulLeft (q54 modulus)
  have point (z : ZMod modulus) : 4*q54 modulus (u.mulLeft z)=q54 modulus z := by
    change 4*q54 modulus ((u:ZMod modulus)*z)=_
    rw [ue]
    by_cases hz : IsUnit z
    · simp only [q54,if_pos hz,if_pos (htwo.mul hz)]
      have a := ZMod.mul_inv_of_unit _ (htwo.mul hz)
      have b := ZMod.mul_inv_of_unit _ hz
      have he : 2*((2:ZMod modulus)*z)⁻¹=z⁻¹ := by
        apply hz.mul_left_inj.mp
        linear_combination a-b
      calc
        4*((2:ZMod modulus)*z)⁻¹^2=(2*((2:ZMod modulus)*z)⁻¹)^2 := by ring
        _ = _ := by rw [he]
    · have bad : ¬ IsUnit ((2:ZMod modulus)*z) := fun h => hz (isUnit_of_mul_isUnit_right h)
      simp [q54,hz,bad]
  have hs : 4*(∑ z : ZMod modulus, q54 modulus z)=(∑ z : ZMod modulus, q54 modulus z) := by
    conv_lhs => rw [← perm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => point z
  linear_combination hs

lemma q89 {P : ℕ} [NeZero P] (hP : 0<P) (n : ℕ) (f : ZMod P → ZMod P) :
    (∑ x ∈ range (n*P), f x)=(n:ZMod P)*∑ z : ZMod P, f z := by
  have block : (∑ x ∈ range P, f x)=∑ z : ZMod P, f z := by
    cases P with
    | zero => omega
    | succ P =>
      rw [← Fin.sum_univ_eq_sum_range]
      apply sum_congr rfl
      intro i hi
      congr 1
      exact ZMod.natCast_zmod_val (n:=P+1) (show ZMod (P+1) from i)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,block,Nat.cast_succ]
    ring

lemma q123 (r N : ℕ) (hr : 0<r) (hN : p^r∣N) (hodd : p≠2) :
    (p:q71 p)^r ∣ 3*(∑ x ∈ range N, (safe p x)^2) := by
  apply q64 hr
  let P := p^r
  have hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
  let _ : NeZero P := ⟨hP.ne'⟩
  have nd2 : ¬p∣2 := by
    intro h
    rcases (Nat.dvd_prime Nat.prime_two).mp h with bad|bad
    · exact (Fact.out : p.Prime).ne_one bad
    · exact hodd bad
  have hu : IsUnit (2:ZMod P) := by
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr nd2
  have each (x : ℕ) : q98 hr (safe p x)^2=q54 P x := by
    by_cases hx : p∣x
    · have bad := mt (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mp (not_not.mpr hx)
      simp [safe,hx,q54,P,bad]
    · have good := (ZMod.isUnit_natCast_iff_not_dvd_pow (Fact.out : p.Prime) hr).mpr hx
      simp [safe,hx,q96,q54,P,good]
  obtain ⟨n,hn⟩ := hN
  simp only [map_mul,map_ofNat,map_sum,map_pow,each]
  have he : N=n*P := by simpa only [P,mul_comm] using hn
  rw [he,q89 hP]
  linear_combination (n:ZMod P)*q124 P hu

end A361714

namespace A361714
open Finset
variable {p : ℕ} [Fact p.Prime]

def q110 (p L : ℕ) := (Ico 1 L).filter (fun x => ¬ p ∣ x)
omit [Fact p.Prime] in
lemma q104 {R : Type*} [AddCommMonoid R] {N : ℕ} (hN : p∣N) (f : ℕ → R) :
    (∑ x ∈ q110 p N,f (N-x))=∑ x ∈ q110 p N,f x := by
  apply sum_bij (fun x _ => N-x)
  · intro x hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
    intro h
    have hh := Nat.dvd_sub hN h
    rw [show N-(N-x)=x by omega] at hh; exact hd hh
  · intro x hx y hy he
    have := mem_Ico.mp (mem_filter.mp hx).1
    have := mem_Ico.mp (mem_filter.mp hy).1
    omega
  · intro x hx
    obtain ⟨hr,hd⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ico.mp hr
    refine ⟨N-x,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩,by omega⟩
    intro h
    have hh := Nat.dvd_sub hN h
    rw [show N-(N-x)=x by omega] at hh; exact hd hh
  · intros; rfl

end A361714
namespace A361714

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma q141 {k : ℕ} (hk : k≠0) :
    k=p^(padicValNat p k)*(k/p^(padicValNat p k)) ∧ ¬p∣k/p^(padicValNat p k) := by
  have d : p^padicValNat p k∣k := (padicValNat_dvd_iff_le hk).2 le_rfl
  have h : p^padicValNat p k*(k/p^padicValNat p k)=k := Nat.mul_div_cancel' d
  refine ⟨h.symm,?_⟩
  rintro ⟨z, hz⟩
  apply pow_succ_padicValNat_not_dvd (p:=p) hk
  refine ⟨z,?_⟩
  nth_rw 1 [←h]
  rw [hz,pow_succ,mul_assoc]

lemma q142 {r k : ℕ} (hk0 : 0<k) (hk : k<p^r) : padicValNat p k<r := by
  by_contra! h
  have hd : p^r∣k := (padicValNat_dvd_iff_le hk0.ne').2 h
  exact (not_le_of_gt hk) (Nat.le_of_dvd hk0 hd)

noncomputable def q65 (p r k : ℕ) [Fact p.Prime] : q71 p :=
  (p:q71 p)^(r-padicValNat p k)*safe p (k/p^(padicValNat p k))

lemma q66 {r k : ℕ} (hk0 : 0<k) (hk : k<p^r) :
    (q65 p r k:ℚ)=(p:ℚ)^r/k := by
  obtain ⟨he,hnd⟩ := q141 (p:=p) hk0.ne'
  have hpow : (p:ℚ)^(r-padicValNat p k)*(p:ℚ)^padicValNat p k=(p:ℚ)^r := by
    rw [←pow_add,Nat.sub_add_cancel (q142 (p:=p) hk0 hk).le]
  have hs : (safe p (k/p^padicValNat p k):ℚ)*(k/p^padicValNat p k:ℕ)=1 := by
    have hh := congrArg (fun q : q71 p => (q:ℚ)) (q105 (k/p^padicValNat p k) hnd)
    change ((k/p^padicValNat p k:ℕ):ℚ)*(safe p (k/p^padicValNat p k):ℚ)=1 at hh
    simpa only [mul_comm] using hh
  change (p:ℚ)^(r-padicValNat p k)*(safe p (k/p^padicValNat p k):ℚ)=_
  apply (eq_div_iff (show (k:ℚ)≠0 by positivity)).mpr
  rw [show (k:ℚ)=(p:ℚ)^padicValNat p k*((k/p^padicValNat p k:ℕ):ℚ) by exact_mod_cast he]
  linear_combination (p:ℚ)^(r-padicValNat p k)*(p:ℚ)^padicValNat p k*hs + hpow

lemma q70 {k r : ℕ} (hk : ¬p∣k) :
    q65 p r k=(p:q71 p)^r*safe p k := by
  simp only [q65,padicValNat.eq_zero_of_not_dvd hk,Nat.sub_zero,pow_zero,Nat.div_one]

lemma q67 {k r : ℕ} (hk0 : 0<k) (hk : k<p^r) :
    (p:q71 p) ∣ q65 p r k := by
  rw [q65]
  apply dvd_mul_of_dvd_left
  simpa only [pow_one] using
    pow_dvd_pow (p:q71 p) (show 1≤r-padicValNat p k by
      have := q142 (p:=p) hk0 hk
      omega)

lemma q68 {r k : ℕ} (hk : k≠0) :
    q65 p r (p*k)=q65 p (r-1) k := by
  have hp := (Fact.out : p.Prime)
  unfold q65
  rw [padicValNat.mul hp.ne_zero hk, padicValNat_self, add_comm 1 (padicValNat p k), pow_succ']
  rw [Nat.mul_div_mul_left _ _ hp.pos]
  rw [show r-(padicValNat p k+1)=r-1-padicValNat p k by omega]

noncomputable def q72 (p r k : ℕ) [Fact p.Prime] : q71 p :=
  ∏ j ∈ Ico 1 k, q26 (q65 p r j)

noncomputable def q133 (p r k : ℕ) [Fact p.Prime] : q71 p :=
  ∏ j ∈ (Ico 1 k).filter (fun j => ¬p∣j), q26 ((p:q71 p)^r*safe p j)

lemma q73 {r k : ℕ} (hk : k≤p^r) :
    (q72 p r k:ℚ)=q143 (p^r) k := by
  unfold q72 q143
  change (q71 p).subtype _ = _
  rw [map_prod]
  apply prod_congr rfl
  intro j hj
  unfold q26
  rw [map_mul,map_pow,map_sub,map_add,map_one]
  have h := mem_Ico.mp hj
  change (1+(q65 p r j:ℚ))^2*(1-(q65 p r j:ℚ))=_
  rw [q66 (by omega) (h.2.trans_le hk)]
  push_cast; rfl

lemma q120 {r k : ℕ} (hk0 : 0<k) (hk : k<p^r) :
    (q118 (p^r) k:q71 p)=q65 p r k^3*q72 p r k := by
  apply Subtype.ext
  change (q118 (p^r) k:ℚ)=(q65 p r k:ℚ)^3*(q72 p r k:ℚ)
  rw [q119 hk0 hk.le,q66 hk0 hk,q73 hk.le]
  push_cast; rfl

lemma q78 (r k : ℕ) :
    q72 p r (p*k)=q72 p (r-1) k * q133 p r (p*k) := by
  let S := Ico 1 (p*k)
  let D := S.filter (fun j => p∣j)
  let E := S.filter (fun j => ¬p∣j)
  have hp := (Fact.out : p.Prime).pos
  have hd : (∏ j ∈ D, q26 (q65 p r j))=q72 p (r-1) k := by
    symm
    unfold q72
    apply prod_bij (fun j _ => p*j)
    · intro j hj
      have h := mem_Ico.mp hj
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp h.1,Nat.mul_lt_mul_of_pos_left h.2 hp⟩,dvd_mul_right _ _⟩
    · intro i hi j hj h
      exact Nat.eq_of_mul_eq_mul_left hp h
    · intro j hj
      obtain ⟨h, u, hu⟩ := mem_filter.mp hj
      have hh := mem_Ico.mp h
      refine ⟨u,mem_Ico.mpr ⟨?_,?_⟩,hu.symm⟩
      · by_contra! hz
        have : u=0 := by omega
        simp [this] at hu
        omega
      · have key : j<p*k := hh.2
        rw [hu] at key
        exact Nat.lt_of_mul_lt_mul_left key
    · intro j hj
      have h := mem_Ico.mp hj
      rw [q68 (by omega)]
  have he : (∏ j ∈ E, q26 (q65 p r j))=q133 p r (p*k) := by
    unfold q133
    apply prod_congr rfl
    intro j hj
    rw [q70 (mem_filter.mp hj).2]
  have hprod : (∏ j ∈ D, q26 (q65 p r j))*(∏ j ∈ E, q26 (q65 p r j)) =
      q72 p r (p*k) := prod_filter_mul_prod_filter_not ..
  rw [←hprod,hd,he]

lemma q122 {r k : ℕ} (hr : 0<r) (hk0 : 0<k) (hk : k<p^(r-1)) :
    (q118 (p^r) (p*k):q71 p)=
      (q118 (p^(r-1)) k:q71 p)*q133 p r (p*k) := by
  have hp := (Fact.out : p.Prime).pos
  have hpk : p*k<p^r := by
    have he : p^r=p*p^(r-1) := by nth_rw 1 [show r=r-1+1 by omega]; rw [pow_succ']
    exact he ▸ (Nat.mul_lt_mul_of_pos_left hk hp)
  rw [q120 (Nat.mul_pos hp hk0) hpk, q120 hk0 hk,
    q68 hk0.ne',q78,mul_assoc]

end A361714
namespace A361714

open Finset

lemma q28 {R : Type*} [CommRing R] (x : R) :
    q26 x = 1+x-x^2-x^3 := by unfold q26; ring

lemma q95 {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (z : R) (v : ι→R) :
    z^3 ∣ 2*((∏ i ∈ s, q26 (z*v i))-1)-2*z*(∑ i ∈ s,v i) -
      z^2*((∑ i ∈ s,v i)^2-3*(∑ i ∈ s,v i^2)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩ := ih
    rw [prod_insert hi,sum_insert hi,sum_insert hi]
    let S := ∑ j ∈ s,v j
    let T := ∑ j ∈ s,v j^2
    let a := v i
    let P := ∏ j ∈ s,q26 (z*v j)
    let F := q26 (z*a)
    change 2*(P-1)-2*z*S-z^2*(S^2-3*T)=z^3*u at hu
    change z^3∣2*(F*P-1)-2*z*(a+S)-z^2*((a+S)^2-3*(a^2+T))
    refine ⟨F*u-2*a^3-2*S*a^2-2*z*S*a^3+(a-z*a^2-z^2*a^3)*(S^2-3*T),?_⟩
    have hf : F=1+z*a-z^2*a^2-z^3*a^3 := by
      dsimp [F]; rw [q28]; ring
    rw [hf]
    linear_combination (1+z*a-z^2*a^2-z^3*a^3)*hu

lemma q94 {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (z : R) (v : ι→R) :
    z^2 ∣ (∏ i ∈ s, q26 (z*v i))-1-z*(∑ i ∈ s,v i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩ := ih
    rw [prod_insert hi,sum_insert hi]
    let S := ∑ j ∈ s,v j
    let a := v i
    let P := ∏ j ∈ s,q26 (z*v j)
    let F := q26 (z*a)
    change P-1-z*S=z^2*u at hu
    change z^2∣F*P-1-z*(a+S)
    refine ⟨F*u-a^2-z*a^3+(a-z*a^2-z^2*a^3)*S,?_⟩
    have hf : F=1+z*a-z^2*a^2-z^3*a^3 := by
      dsimp [F]; rw [q28]; ring
    rw [hf]
    linear_combination (1+z*a-z^2*a^2-z^3*a^3)*hu

end A361714
namespace A361714

open Finset

lemma q93 {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (q : R) (a b : ι→R) (h : ∀ i∈s, q∣a i-b i) :
    q∣(∏ i ∈ s,a i)-(∏ i ∈ s,b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    obtain ⟨u,hu⟩ := h i (mem_insert_self i s)
    obtain ⟨v,hv⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    rw [prod_insert hi,prod_insert hi]
    refine ⟨u*(∏ j ∈ s,b j)+a i*v,?_⟩
    linear_combination (∏ j ∈ s,b j)*hu + a i*hv

lemma q27 {R : Type*} [CommRing R] (x : R) :
    x ∣ q26 x-1 := by
  refine ⟨1-x-x^2,?_⟩
  rw [q28]
  ring

variable {p : ℕ} [Fact p.Prime]

lemma q77 {r k : ℕ} (hk : k≤p^r) :
    (p:q71 p)∣q72 p r k-1 := by
  have h := q93 (Ico 1 k) (p:q71 p)
    (fun j => q26 (q65 p r j)) (fun _ => 1) (fun j hj => by
      have he := mem_Ico.mp hj
      exact (q67 (by omega) (he.2.trans_le hk)).trans (q27 _))
  simpa only [q72,prod_const_one] using h

lemma q76 {r k m : ℕ} (hm : m≤r+1) (hk : k≤p^r) :
    (p:q71 p)^m ∣ q72 p r k -
      ∏ j ∈ (Ico 1 k).filter (fun j => p^(r+1-m)∣j), q26 (q65 p r j) := by
  rw [q72,prod_filter]
  apply q93
  intro j hj
  split
  · simp
  rename_i h
  have hj1 := mem_Ico.mp hj
  have vlt : padicValNat p j<r+1-m := by
    by_contra! hv
    exact h ((padicValNat_dvd_iff_le (by omega)).2 hv)
  have d : (p:q71 p)^m∣q65 p r j := by
    unfold q65
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (show m≤r-padicValNat p j by omega)) _
  have := hj1.2.trans_le hk
  exact d.trans (q27 _)

lemma q29 {P b u : ℕ} (_hP : 0<P) (hu0 : 0<u) (hu : u≤P) :
    (Ico 1 (b*P+u)).filter (fun j => P∣j)=(Ico 1 ((b+1)*P)).filter (fun j => P∣j) := by
  ext j
  simp only [mem_filter,mem_Ico]
  constructor
  · rintro ⟨⟨hj1,hj2⟩,hd⟩
    exact ⟨⟨hj1,by rw [Nat.add_mul,one_mul]; omega⟩,hd⟩
  · rintro ⟨⟨hj1,hj2⟩,k,rfl⟩
    have hk : k≤b := by
      rw [mul_comm (b+1) P] at hj2
      have hh := Nat.lt_of_mul_lt_mul_left hj2
      omega
    have hh : P*k≤b*P := by simpa only [mul_comm] using Nat.mul_le_mul_left P hk
    exact ⟨⟨hj1,by omega⟩,dvd_mul_right _ _⟩

end A361714

namespace A361714

section InverseExpansion

variable {R : Type*} [CommRing R]
variable {x y t : R}

theorem q109 {a b : R} (ha : a*x=1) (hb : b*y=1) (ht : b=a+t) :
    y-x= -t*x*y := by
  rw [ht] at hb
  linear_combination x*hb-y*ha

theorem q57 (h : y-x= -t*x*y) :
    t^2 ∣ y-(x-t*x^2) := by
  refine ⟨x^2*y,?_⟩
  linear_combination (1-t*x)*h

theorem q58 (h : y-x= -t*x*y) :
    t^3 ∣ y-(x-t*x^2+t^2*x^3) := by
  refine ⟨-x^3*y,?_⟩
  linear_combination (1-t*x+t^2*x^2)*h

theorem q62 (h : y-x= -t*x*y) :
    t^4 ∣ y-(x-t*x^2+t^2*x^3-t^3*x^4) := by
  refine ⟨x^4*y,?_⟩
  linear_combination (1-t*x+t^2*x^2-t^3*x^3)*h

theorem q60 (h : y-x= -t*x*y) :
    t^2 ∣ y^2-(x^2-2*t*x^3) := by
  have h₁ := (q57 h).trans (sub_dvd_pow_sub_pow y (x-t*x^2) 2)
  have h₂ : t^2 ∣ (x-t*x^2)^2-(x^2-2*t*x^3) := ⟨x^4,by ring⟩
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

theorem q61 (h : y-x= -t*x*y) :
    t^3 ∣ y^2-(x^2-2*t*x^3+3*t^2*x^4) := by
  have h₁ := (q58 h).trans (sub_dvd_pow_sub_pow y (x-t*x^2+t^2*x^3) 2)
  have h₂ : t^3 ∣ (x-t*x^2+t^2*x^3)^2-(x^2-2*t*x^3+3*t^2*x^4) :=
    ⟨-2*x^5 + t*x^6,by ring⟩
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

theorem q55 (h : y-x= -t*x*y) :
    t^2 ∣ y^3-(x^3-3*t*x^4) := by
  have h₁ := (q57 h).trans (sub_dvd_pow_sub_pow y (x-t*x^2) 3)
  have h₂ : t^2 ∣ (x-t*x^2)^3-(x^3-3*t*x^4) := ⟨3*x^5-t*x^6,by ring⟩
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

theorem q56 (h : y-x= -t*x*y) :
    t^3 ∣ y^3-(x^3-3*t*x^4+6*t^2*x^5) := by
  have h₁ := (q58 h).trans (sub_dvd_pow_sub_pow y (x-t*x^2+t^2*x^3) 3)
  have h₂ : t^3 ∣ (x-t*x^2+t^2*x^3)^3-(x^3-3*t*x^4+6*t^2*x^5) :=
    ⟨-7*x^6+6*t*x^7-3*t^2*x^8+t^3*x^9,by ring⟩
  simpa only [sub_add_sub_cancel] using dvd_add h₁ h₂

end InverseExpansion

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def H (p m K : ℕ) [Fact p.Prime] : q71 p :=
  ∑ j ∈ q110 p K, (safe p j)^m

lemma q107 (hp : p≠2) : ¬p∣2 := by
  intro h
  exact ((Nat.dvd_prime Nat.prime_two).mp h).elim (Fact.out : p.Prime).ne_one hp

lemma q106 (hp : p≠3) : ¬p∣3 := by
  intro h
  exact ((Nat.dvd_prime Nat.prime_three).mp h).elim (Fact.out : p.Prime).ne_one hp

lemma q25 (hp : p≠2) {q v : q71 p} (h : q∣2*v) : q∣v := by
  obtain ⟨u,hu⟩ := h
  have eq := q105 2 (q107 hp)
  norm_cast at eq
  refine ⟨u*safe p 2,?_⟩
  linear_combination safe p 2*hu - v*eq

omit [Fact p.Prime] in
lemma q103 {K j : ℕ} (hK : p∣K) (hj : j∈q110 p K) : ¬p∣K-j := by
  have hlt := (mem_Ico.mp (mem_filter.mp hj).1).2
  intro h
  have d := Nat.dvd_sub hK h
  rw [show K-(K-j)=j by omega] at d
  exact (mem_filter.mp hj).2 d

lemma q102 {K j : ℕ} (hK : p∣K) (hj : j∈q110 p K) :
    safe p (K-j)-(-safe p j)= -(K:q71 p)*(-safe p j)*safe p (K-j) := by
  have a := q105 j (mem_filter.mp hj).2
  have b := q105 (K-j) (q103 hK hj)
  have lo := (mem_Ico.mp (mem_filter.mp hj).1).2.le
  exact q109 (show (-(j:q71 p))*(-safe p j)=1 by simpa using a)
    b (by rw [Nat.cast_sub lo]; ring)

lemma q44 {m K : ℕ} (hp : p≠2) (hK : p∣K) (hm : Odd m) :
    (K:q71 p)∣H p m K := by
  apply q25 hp
  unfold H
  rw [two_mul]
  nth_rw 2 [← q104 hK (fun j => (safe p j)^m)]
  rw [←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q102 hK hj
  have d : (K:q71 p)∣safe p (K-j)-(-safe p j) := by
    refine ⟨-(-safe p j)*safe p (K-j),?_⟩
    rw [h]; ring
  have rd := d.trans (sub_dvd_pow_sub_pow (safe p (K-j)) (-safe p j) m)
  rw [hm.neg_pow] at rd
  simpa [sub_neg_eq_add,add_comm] using rd

lemma q40 {K : ℕ} (hK : p∣K) :
    (K:q71 p)^3 ∣ 2*H p 1 K+(K:q71 p)*H p 2 K+(K:q71 p)^2*H p 3 K := by
  unfold H
  rw [two_mul]
  nth_rw 2 [← q104 hK (fun j => (safe p j)^1)]
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q58 (q102 hK hj)
  convert h using 1; ring

lemma q38 {K : ℕ} (hp : p≠2) (hK : p∣K) :
    (K:q71 p)^3 ∣ 2*H p 1 K+(K:q71 p)*H p 2 K := by
  obtain ⟨u,hu⟩ := q44 hp hK (by decide : Odd (3:ℕ))
  have d : (K:q71 p)^3 ∣ (K:q71 p)^2*H p 3 K := ⟨u,by rw [hu]; ring⟩
  have h := dvd_sub (q40 hK) d
  simpa only [add_sub_cancel_right] using h

lemma q41 {K : ℕ} (hK : p∣K) :
    (K:q71 p)^4 ∣ 2*H p 1 K+(K:q71 p)*H p 2 K+
      (K:q71 p)^2*H p 3 K+(K:q71 p)^3*H p 4 K := by
  unfold H
  rw [two_mul]
  nth_rw 2 [← q104 hK (fun j => (safe p j)^1)]
  rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q62 (q102 hK hj)
  convert h using 1; ring

lemma q36 {K : ℕ} (hK : p∣K) :
    (K:q71 p)^2 ∣ 2*H p 3 K+3*(K:q71 p)*H p 4 K := by
  unfold H
  rw [two_mul]
  nth_rw 2 [← q104 hK (fun j => (safe p j)^3)]
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q55 (q102 hK hj)
  convert h using 1; ring

lemma q49 {m K : ℕ} (hm : 0 < m) :
    H p m K = ∑ j ∈ range K,(safe p j)^m := by
  unfold H
  apply sum_subset
  · intro j hj
    exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hj).1).2
  · intro j hj hno
    have hd : p∣j := by
      by_cases z : j=0
      · simp [z]
      by_contra! h
      exact hno (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp hj⟩,h⟩)
    simp [safe,hd,hm.ne']

lemma q51 {r K : ℕ} (hr : 0<r) (hK : p^r∣K) (hp2 : p≠2) (hp3 : p≠3) :
    (p:q71 p)^r ∣ H p 2 K := by
  have h := q123 (p:=p) r K hr hK hp2
  rw [←q49 (by decide : 0<(2:ℕ))] at h
  obtain ⟨u,hu⟩ := h
  have eq := q105 3 (q106 hp3)
  norm_cast at eq
  refine ⟨u*safe p 3,?_⟩
  linear_combination safe p 3*hu - H p 2 K*eq

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def q6 (p m P b : ℕ) [Fact p.Prime] : q71 p :=
  ∑ j ∈ q110 p P, (safe p (b*P+j))^m

lemma q79 {j : ℕ} (hj : p∣j) : safe p j=0 := by
  simp [safe,hj]

omit [Fact p.Prime] in
lemma q138 {P b j : ℕ} (hP : p∣P) (hj : ¬ p∣j) : ¬p∣b*P+j :=
  fun h => hj ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_right hP b)).mpr h)

lemma q63 {P b j : ℕ} (hP : p∣P) (hj : ¬p∣j) :
    safe p (b*P+j)-safe p j =
       -((b*P:ℕ):q71 p)*safe p j*safe p (b*P+j) := by
  apply q109 (q105 j hj) (q105 (b*P+j) (q138 hP hj))
  push_cast
  ring

omit [Fact p.Prime] in
theorem q18 {R : Type*} [AddCommMonoid R] {P : ℕ}
    (hP : p ∣ P) (f : ℕ → R) (hf : ∀ x, p ∣ x → f x = 0) (b n : ℕ) :
    (∑ x ∈ Ico (b*P) ((b+n)*P), f x) =
      ∑ i ∈ range n, ∑ j ∈ q110 p P, f ((b+i)*P+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ← Finset.sum_Ico_consecutive f (Nat.mul_le_mul_right P (by omega))
      (Nat.mul_le_mul_right P (show b+n ≤ b+(n+1) by omega)), ih]
    congr 1
    rw [Finset.sum_Ico_eq_sum_range, show (b+(n+1))*P-(b+n)*P=P by
      rw [show b+(n+1)=b+n+1 by omega,Nat.add_mul,one_mul]; omega]
    symm
    apply sum_subset
    · intro j hj
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hj).1).2
    · intro j hj hout
      apply hf
      have jp : p ∣ j := by
        by_cases jz : j=0
        · simp [jz]
        by_contra h
        exact hout (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp hj⟩,h⟩)
      exact dvd_add (dvd_mul_of_dvd_right hP _) jp

lemma q34 {m P : ℕ} (hm : 0 < m) (hP : p∣P) (n : ℕ) :
    H p m (n*P) = ∑ b ∈ range n, q6 p m P b := by
  have he := q18 hP (fun j => (safe p j)^m)
    (fun j hj => by rw [q79 hj,zero_pow hm.ne']) 0 n
  simpa only [q49 hm,zero_mul,zero_add,←range_eq_Ico,q6] using he

lemma q125 {R : Type*} [CommRing R] {q u : R} (h : q∣u) (k : ℕ) :
    q^k ∣ u^k := pow_dvd_pow_of_dvd h k

lemma q16 (s b : ℕ) :
    (p:q71 p)^s∣((b*p^s:ℕ):q71 p) := by
  refine ⟨(b:q71 p),?_⟩
  push_cast
  ring

lemma q113 {P b : ℕ} (hP : p∣P) :
    ((b*P:ℕ):q71 p)^2 ∣
      q6 p 2 P b-(H p 2 P-2*((b*P:ℕ):q71 p)*H p 3 P) := by
  unfold q6 H
  rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
  exact Finset.dvd_sum fun j hj => q60 (q63 hP (mem_filter.mp hj).2)

lemma q114 {P b : ℕ} (hP : p∣P) :
    ((b*P:ℕ):q71 p)^3 ∣
      q6 p 2 P b-(H p 2 P-2*((b*P:ℕ):q71 p)*H p 3 P+
        3*((b*P:ℕ):q71 p)^2*H p 4 P) := by
  unfold q6 H
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
  exact Finset.dvd_sum fun j hj => q61 (q63 hP (mem_filter.mp hj).2)

lemma q21 {P b : ℕ} (hP : p∣P) :
    ((b*P:ℕ):q71 p)^3 ∣
      q6 p 3 P b-(H p 3 P-3*((b*P:ℕ):q71 p)*H p 4 P+
        6*((b*P:ℕ):q71 p)^2*H p 5 P) := by
  unfold q6 H
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_sub_distrib]
  exact Finset.dvd_sum fun j hj => q56 (q63 hP (mem_filter.mp hj).2)

lemma q115 {s : ℕ} (hs : 0 < s) (hp : p≠2) (n : ℕ) :
    (p:q71 p)^(2*s) ∣ H p 2 (n*p^s)-(n:q71 p)*H p 2 (p^s) := by
  have pd : p∣p^s := dvd_pow_self p hs.ne'
  rw [q34 (by decide) pd,
    show (n:q71 p)*H p 2 (p^s)=∑ _ ∈ range n,H p 2 (p^s) by simp,
    ←sum_sub_distrib,mul_comm 2 s,pow_mul]
  apply Finset.dvd_sum
  intro b _
  have hh : (p:q71 p)^s∣H p 3 (p^s) := by
    simpa using q44 hp pd (by decide : Odd (3:ℕ))
  have hd : ((p:q71 p)^s)^2 ∣
      (2:q71 p)*((b*p^s:ℕ):q71 p)*H p 3 (p^s) := by
    have hmul := mul_dvd_mul (q16 (p:=p) s b) hh
    simpa only [pow_two,mul_assoc,mul_left_comm,mul_comm] using dvd_mul_of_dvd_right hmul (2:q71 p)
  have he := (q125 (q16 (p:=p) s b) 2).trans (q113 pd)
  convert dvd_sub he hd using 1 ; ring

lemma q101 {m : ℕ} (hm : 0 < m) (n : ℕ) :
    q98 (p:=p) (r:=1) (by decide) (H p m (n*p)) =
      (n:ZMod (p^1))*∑ z : ZMod (p^1), z⁻¹^m := by
  have hr : 0 < (1:ℕ) := by decide
  have hP : 0 < p^1 := pow_pos (Fact.out : p.Prime).pos _
  let _ : NeZero (p^1) := ⟨hP.ne'⟩
  have hu (x : ℕ) : q98 (p:=p) hr (safe p x)^m = (((x:ZMod (p^1))⁻¹)^m) := by
    by_cases hx : p∣x
    · have hcast : (x:ZMod (p^1))=0 := (ZMod.natCast_eq_zero_iff _ _).2 (by simpa only [pow_one] using hx)
      simp [q79 hx,hcast,hm.ne', ZMod.inv_zero]
    · simp [safe,hx,q96 hr]
  rw [q49 hm,map_sum]
  simp only [map_pow,hu]
  rw [show n*p=n*(p^1) by rw [pow_one]]
  exact q89 hP n (fun z => z⁻¹^m)

lemma q50 {m : ℕ} (hm : 0 < m) (hlt : m < p-1) (n : ℕ) :
    (p:q71 p) ∣ H p m (n*p) := by
  have hr : 0 < (1:ℕ) := by decide
  let _ : Fact (Nat.Prime (p^1)) := ⟨by simpa only [pow_one] using (Fact.out : p.Prime)⟩
  have eq := Equiv.sum_comp (Equiv.inv (ZMod (p^1))) (fun z : ZMod (p^1) => z^m)
  have hz := FiniteField.sum_pow_lt_card_sub_one (ZMod (p^1)) m (by simpa only [ZMod.card,pow_one] using hlt)
  change (∑ z : ZMod (p^1), z⁻¹^m) = _ at eq
  have he := q101 (p:=p) hm n
  rw [eq,hz,mul_zero] at he
  simpa only [pow_one] using q64 hr _ he

lemma q42 (hp : 7≤p) (n : ℕ) :
    (p:q71 p)∣H p 4 (n*p) := q50 (by decide) (by omega) n

lemma q35 (hp : 7≤p) (n : ℕ) :
    (p:q71 p)^2∣H p 3 (n*p) := by
  have hK : p∣n*p := dvd_mul_left .. 
  have hb := q36 (p:=p) hK
  have hd := q42 (p:=p) hp n
  have hs : (p:q71 p)∣((n*p:ℕ):q71 p) := by
    simpa only [pow_one] using q16 (p:=p) 1 n
  have h1 := (pow_dvd_pow_of_dvd hs 2).trans hb
  have h2 : (p:q71 p)^2 ∣ 3*((n*p:ℕ):q71 p)*H p 4 (n*p) := by
    rw [pow_two,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hs hd) _
  apply q25 (by omega : p≠2)
  simpa only [add_sub_cancel_right] using dvd_sub h1 h2

lemma q116 (hp : 7≤p) (n : ℕ) :
    (p:q71 p)^3 ∣ H p 2 (n*p)-(n:q71 p)*H p 2 p := by
  rw [q34 (by decide) (dvd_refl p),
    show (n:q71 p)*H p 2 p=∑ _ ∈ range n,H p 2 p by simp,
    ←sum_sub_distrib]
  have h3 : (p:q71 p)^2 ∣ H p 3 p := by
    simpa using q35 (p:=p) hp 1
  have h4 : (p:q71 p) ∣ H p 4 p := by
    simpa using q42 (p:=p) hp 1
  apply Finset.dvd_sum
  intro b _
  have hs : (p:q71 p)∣((b*p:ℕ):q71 p) := by
    simpa only [pow_one] using q16 (p:=p) 1 b
  have h1 := (pow_dvd_pow_of_dvd hs 3).trans (q114 (p:=p) (b:=b) (dvd_refl p))
  have h2 : (p:q71 p)^3 ∣ 2*((b*p:ℕ):q71 p)*H p 3 p := by
    rw [pow_succ',mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul hs h3) _
  have h4' : (p:q71 p)^3 ∣ 3*((b*p:ℕ):q71 p)^2*H p 4 p := by
    rw [pow_succ,mul_assoc]
    exact dvd_mul_of_dvd_right (mul_dvd_mul (pow_dvd_pow_of_dvd hs 2) h4) _
  convert dvd_add (dvd_sub h1 h2) h4' using 1 ; ring

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma q15 {P b j : ℕ} (hP : p∣P) (hj : j∈q110 p P) :
    safe p (b*P+(P-j))-(-safe p (b*P+j)) =
      -(((2*b+1)*P:ℕ):q71 p)*(-safe p (b*P+j))*safe p (b*P+(P-j)) := by
  have jp := (mem_filter.mp hj).2
  have jl := (mem_Ico.mp (mem_filter.mp hj).1).2.le
  have jp' := q103 hP hj
  apply q109
    (show (-(↑(b*P+j):q71 p))*(-safe p (b*P+j))=1 by
      simpa only [neg_mul_neg] using q105 (b*P+j) (q138 hP jp))
    (q105 _ (q138 hP jp'))
  push_cast
  rw [Nat.cast_sub jl]
  ring

lemma q14 {P b : ℕ} (hP : p∣P) :
    (((2*b+1)*P:ℕ):q71 p)^2 ∣
      2*q6 p 3 P b+3*(((2*b+1)*P:ℕ):q71 p)*q6 p 4 P b := by
  rw [two_mul (q6 p 3 P b)]
  unfold q6
  nth_rw 2 [← q104 hP (fun j => (safe p (b*P+j))^3)]
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q55 (q15 (b:=b) hP hj)
  convert h using 1 ; ring

lemma q81 {s : ℕ} (hs : 0 < s) (hp : p≠2) (b d : ℕ)
    (hsq : d≤2*s) (hfour : (p:q71 p)^d ∣
      ((p:q71 p)^s)*q6 p 4 (p^s) b) :
    (p:q71 p)^d∣q6 p 3 (p^s) b := by
  have hd := q16 (p:=p) s (2*b+1)
  have hleft : (p:q71 p)^d ∣
        (((2*b+1)*p^s:ℕ):q71 p)^2 :=
    (pow_dvd_pow _ hsq).trans (by
      rw [mul_comm 2 s,pow_mul]
      exact pow_dvd_pow_of_dvd hd 2)
  have he := hleft.trans (q14 (b:=b) (dvd_pow_self p hs.ne'))
  have ht : (p:q71 p)^d ∣
      3*(((2*b+1)*p^s:ℕ):q71 p)*q6 p 4 (p^s) b := by
    obtain ⟨w,hw⟩ := hfour
    refine ⟨3*((2*b+1:ℕ):q71 p)*w,?_⟩
    push_cast
    linear_combination 3*(2*(b:q71 p)+1)*hw
  apply q25 hp
  simpa only [add_sub_cancel_right] using dvd_sub he ht

lemma q19 {s : ℕ} (hs : 3 ≤ s) (hp : p≠2) (b : ℕ) :
    (p:q71 p)^3 ∣ q6 p 3 (p^s) b :=
  q81 (by omega) hp b 3 (by omega)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ hs) _)

lemma q43 :
    (p:q71 p) ∣ H p 4 (p^2) := by
  have hr : 0 < (1:ℕ) := by decide
  have he := q101 (p:=p) (m:=4) (by decide) p
  have hz : (p:ZMod (p^1))=0 := by
    exact (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  rw [hz,zero_mul,←pow_two] at he
  simpa only [pow_one] using q64 hr _ he

lemma q33 {P : ℕ} (hP : p∣P) (b : ℕ) :
    (p:q71 p)∣q6 p 4 P b-H p 4 P := by
  unfold H q6
  rw [←sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q63 (b:=b) hP (mem_filter.mp hj).2
  obtain ⟨q,hq⟩ := dvd_mul_of_dvd_right hP b
  have hcast : (((b*P:ℕ):q71 p))=(p:q71 p)*(q:q71 p) := by exact_mod_cast hq
  apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ 4)
  refine ⟨-(q:q71 p)*safe p j*safe p (b*P+j),?_⟩
  rw [h,hcast]
  ring

lemma q20 (hp : p≠2) (b : ℕ) :
    (p:q71 p)^3 ∣ q6 p 3 (p^2) b := by
  have hfour : (p:q71 p)∣q6 p 4 (p^2) b := by
    have he := q33 (p:=p) (P:=p^2) (dvd_pow_self p (by decide)) b
    simpa only [sub_add_cancel] using dvd_add he q43
  apply q81 (by decide : 0 < (2:ℕ)) hp b 3 (by decide)
  rw [pow_succ']
  convert mul_dvd_mul (dvd_refl ((p:q71 p)^2)) hfour using 1 ; ring

lemma q37 {K : ℕ} (hK : p∣K) :
    (K:q71 p)^3 ∣ 2*H p 3 K+3*(K:q71 p)*H p 4 K+6*(K:q71 p)^2*H p 5 K := by
  unfold H
  rw [two_mul]
  nth_rw 2 [← q104 hK (fun j => (safe p j)^3)]
  rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib,←sum_add_distrib]
  apply Finset.dvd_sum
  intro j hj
  have h := q56 (q102 hK hj)
  convert h using 1 ; ring

lemma q22 (hp : 7 ≤ p) (b : ℕ) :
    (p:q71 p)^3 ∣
      2*q6 p 3 p b+3*((2*b+1:ℕ):q71 p)*(p:q71 p)*H p 4 p := by
  have hf : (p:q71 p)∣H p 5 p := by
    simpa only [one_mul] using q50 (p:=p) (m:=5) (by decide) (by omega) 1
  have dq : (p:q71 p)^3∣(p:q71 p)^2*H p 5 p := by
    rw [pow_succ]
    exact mul_dvd_mul_left _ hf
  have qr := q37 (p:=p) (dvd_refl p)
  have q := dvd_sub qr (dvd_mul_of_dvd_right dq (6:q71 p))
  have hd : (p:q71 p)∣((b*p:ℕ):q71 p) := by
    simpa only [pow_one] using q16 (p:=p) 1 b
  have dd := (pow_dvd_pow_of_dvd hd 3).trans (q21 (p:=p) (b:=b) (dvd_refl p))
  obtain ⟨h,hh⟩ := dd
  obtain ⟨t,ht⟩ := q
  obtain ⟨v,hv⟩ := dq
  refine ⟨2*h+t+12*(b:q71 p)^2*v,?_⟩
  push_cast at hh ⊢
  linear_combination 2*hh+ht+12*(b:q71 p)^2*hv

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma q82 {R : Type*} [CommMonoid R] {q a b : R} {i j : ℕ}
    (h : q^i∣a) (k : q^j∣b) : q^(i+j)∣a*b := by
  rw [pow_add]
  exact mul_dvd_mul h k

lemma q17 {s K : ℕ} (h : p^s∣K) :
    (p:q71 p)^s∣(K:q71 p) := by
  simpa only [Nat.cast_pow] using (Nat.cast_dvd_cast (α:=q71 p) h)

lemma q45 {s K : ℕ} (hs : 0<s) (hK : p^s∣K) (hp2 : p≠2) (hp3 : p≠3) :
    (p:q71 p)^(2*s)∣H p 1 K := by
  have pd := (dvd_pow_self p hs.ne').trans hK
  have dk := q17 hK
  have hdiv : (p:q71 p)^(s*3)∣(K:q71 p)^3 := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd dk 3
  have he := (pow_dvd_pow (p:q71 p) (show 2*s ≤ s*3 by omega)).trans
    (hdiv.trans (q38 hp2 pd))
  have hsq : (p:q71 p)^(2*s)∣(K:q71 p)*H p 2 K := by
    simpa only [two_mul] using q82 dk (q51 hs hK hp2 hp3)
  apply q25 hp2
  simpa only [add_sub_cancel_right] using dvd_sub he hsq

lemma q46 {K : ℕ} (hK : p∣K) (hp2 : p≠2)
    (h4 : (p:q71 p)∣H p 4 K) :
    (p:q71 p)^4∣2*H p 1 K+(K:q71 p)*H p 2 K := by
  have dk := Nat.cast_dvd_cast (α:=q71 p) hK
  have hc := (pow_dvd_pow_of_dvd dk 2).trans (q36 hK)
  have h3part : (p:q71 p)^2∣3*(K:q71 p)*H p 4 K := by
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right
    simpa only [pow_one] using q82 (i:=1) (j:=1)
      (show (p:q71 p)^1∣(K:q71 p) by simpa) (show (p:q71 p)^1∣H p 4 K by simpa)
  have h3 : (p:q71 p)^2∣H p 3 K := by
    apply q25 hp2
    simpa only [add_sub_cancel_right] using dvd_sub hc h3part
  have hbase := (pow_dvd_pow_of_dvd dk 4).trans (q41 hK)
  have h₃ : (p:q71 p)^4∣(K:q71 p)^2*H p 3 K :=
    q82 (pow_dvd_pow_of_dvd dk 2) h3
  have h₄ : (p:q71 p)^4∣(K:q71 p)^3*H p 4 K :=
    q82 (j:=1) (pow_dvd_pow_of_dvd dk 3) (by simpa)
  convert dvd_sub (dvd_sub hbase h₄) h₃ using 1
  ring

lemma q137 (r K : ℕ) :
    (p:q71 p)^(3*r) ∣ 2*(q133 p r K-1)-2*(p:q71 p)^r*H p 1 K -
     (p:q71 p)^(2*r)*((H p 1 K)^2-3*H p 2 K) := by
  have h := q95 (q110 p K) ((p:q71 p)^r) (safe p)
  simpa only [H,q133,q110,pow_one,←pow_mul, Nat.mul_comm] using h

lemma q135 {r s K : ℕ} (hsr : s≤r) (hs : 0<s)
    (hk : p^s∣K) (hp2 : p≠2) (hp3 : p≠3) :
    (p:q71 p)^(r+2*s)∣q133 p r K-1 := by
  let q : q71 p := p
  have h1 := q45 hs hk hp2 hp3
  have h2 := q51 hs hk hp2 hp3
  have d1 : q^(r+2*s)∣2*q^r*H p 1 K := by
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (q82 (dvd_refl (q^r)) h1) _
  have d2aux : q^s∣H p 1 K^2-3*H p 2 K := by
    apply dvd_sub
    · have z := (pow_dvd_pow q (show s≤2*s by omega)).trans h1
      simpa only [pow_two] using dvd_mul_of_dvd_left z (H p 1 K)
    · exact dvd_mul_of_dvd_right h2 _
  have d2 : q^(r+2*s)∣q^(2*r)*((H p 1 K)^2-3*H p 2 K) :=
    (pow_dvd_pow q (show r+2*s≤2*r+s by omega)).trans (q82 (dvd_refl _) d2aux)
  have d := (pow_dvd_pow q (show r+2*s≤3*r by omega)).trans (q137 (p:=p) r K)
  apply q25 hp2
  convert dvd_add (dvd_add d d2) d1 using 1
  dsimp [q]
  ring

lemma q136 {r s K u d e target : ℕ} (hs : 0<s) (hsr : s≤r)
    (hk : p^s∣K) (hp2 : p≠2) (hp3 : p≠3)
    (hd : target≤r+d) (he : target≤r+s+e) (hq : target≤2*r+4*s) (hbase : target≤3*r)
    (hH1 : (p:q71 p)^d∣2*H p 1 K+(K:q71 p)*H p 2 K)
    (hH2 : (p:q71 p)^e∣H p 2 K-(u:q71 p)*H p 2 (p^s)) :
    (p:q71 p)^target ∣
      2*(q133 p r K-1)-
      (-(p:q71 p)^r*K-3*(p:q71 p)^(2*r))*((u:q71 p)*H p 2 (p^s)) := by
  let q : q71 p := p
  have err := (pow_dvd_pow q hbase).trans (q137 (p:=p) r K)
  have first : q^target∣q^r*(2*H p 1 K+(K:q71 p)*H p 2 K) :=
    (pow_dvd_pow q hd).trans (q82 (dvd_refl _) hH1)
  have h1 := q45 hs hk hp2 hp3
  have sqH1 : q^(4*s)∣(H p 1 K)^2 := by
    rw [show 4*s=2*s*2 by ring,pow_mul]
    exact pow_dvd_pow_of_dvd h1 2
  have quad : q^target∣q^(2*r)*(H p 1 K)^2 :=
    (pow_dvd_pow q hq).trans (q82 (dvd_refl _) sqH1)
  have coeK := q17 hk
  have dz : q^(r+s)∣-q^r*K-3*q^(2*r) := by
    apply dvd_sub
    · simpa only [neg_mul] using dvd_neg.mpr (q82 (dvd_refl (q^r)) coeK)
    exact dvd_mul_of_dvd_right (pow_dvd_pow q (show r+s≤2*r by omega)) _
  have last : q^target∣(-q^r*K-3*q^(2*r))*(H p 2 K-(u:q71 p)*H p 2 (p^s)) :=
    (pow_dvd_pow q he).trans (q82 dz hH2)
  convert dvd_add (dvd_add (dvd_add err first) quad) last using 1
  ring

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def q23 (p r K m : ℕ) [Fact p.Prime] : q71 p :=
  ∏ j ∈ (Ico 1 K).filter (fun j => m∣j), q26 (q65 p r j)

lemma q75 {r K : ℕ} :
    q72 p r K = q23 p r K p * q133 p r K := by
  unfold q72 q23 q133
  rw [←prod_filter_mul_prod_filter_not (Ico 1 K) (fun j => p∣j)]
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [q70 (mem_filter.mp hj).2]

lemma q24 (r b : ℕ) :
    q23 p r (p*b) p=q72 p (r-1) b := by
  have hp := (Fact.out : p.Prime).pos
  symm
  unfold q72 q23
  apply prod_bij (fun j _ => p*j)
  · intro j hj
    have h := mem_Ico.mp hj
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp h.1,Nat.mul_lt_mul_of_pos_left h.2 hp⟩,dvd_mul_right _ _⟩
  · intro i hi j hj h
    exact Nat.eq_of_mul_eq_mul_left hp h
  · intro j hj
    obtain ⟨h, u, rfl⟩ := mem_filter.mp hj
    have hh := mem_Ico.mp h
    refine ⟨u,mem_Ico.mpr ⟨?_,Nat.lt_of_mul_lt_mul_left hh.2⟩,rfl⟩
    by_contra! h0
    have e : u=0 := by omega
    rw [e,mul_zero] at hh
    omega
  · intro j hj
    have h := mem_Ico.mp hj
    rw [q68 (by omega)]

lemma q139 {r b j : ℕ} (hr : 3≤r) (h0 : 0<j) (hPj : j ≤ p^(r-2))
    (hk : b*p^(r-2)+j≤p^r) :
    (p:q71 p)^3 ∣
      q72 p r (b*p^(r-2)+j)-q23 p r ((b+1)*p^(r-2)) (p^(r-2)) := by
  have h := q76 (p:=p) (m:=3) (by omega) hk
  rw [show r+1-3=r-2 by omega, q29 (pow_pos (Fact.out : p.Prime).pos _) h0 hPj] at h
  exact h

lemma q74 {r b : ℕ} (hr : 3≤r) (hk : (b+1)*p^(r-2) ≤ p^r) :
    (p:q71 p) ∣ q23 p r ((b+1)*p^(r-2)) (p^(r-2))-1 := by
  have d := q76 (p:=p) (m:=3) (by omega) hk
  rw [show r+1-3=r-2 by omega] at d
  change (p:q71 p)^3 ∣ q72 p r ((b+1)*p^(r-2)) -
    q23 p r ((b+1)*p^(r-2)) (p^(r-2)) at d
  have d' : (p:q71 p)∣q72 p r ((b+1)*p^(r-2)) -
    q23 p r ((b+1)*p^(r-2)) (p^(r-2)) :=
      (show (p:q71 p)∣(p:q71 p)^3 from dvd_pow_self _ (by decide)).trans d
  simpa only [sub_sub_sub_cancel_left] using dvd_sub (q77 hk) d'

lemma q140 {b j : ℕ} (h0 : 0<j) (hj : j≤p) :
    q72 p 2 (b*p+j)=q72 p 1 (b+1)*q133 p 2 (b*p+j) := by
  rw [q75]
  have hd : q23 p 2 (b*p+j) p=q23 p 2 ((b+1)*p) p := by
    unfold q23
    rw [q29 (Fact.out : p.Prime).pos h0 hj]
  rw [hd,mul_comm (b+1) p,q24]

lemma q134 (r K : ℕ) :
    (p:q71 p)^(2*r)∣q133 p r K-1-(p:q71 p)^r*H p 1 K := by
  have h := q94 (q110 p K) ((p:q71 p)^r) (safe p)
  simpa only [H,q133,q110,pow_one,←pow_mul, Nat.mul_comm] using h

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def V (p r : ℕ) [Fact p.Prime] : q71 p :=
  ∑ k ∈ q110 p (p^r), (safe p k)^3*q72 p r k

noncomputable def D (p r : ℕ) [Fact p.Prime] : q71 p :=
  ∑ k ∈ Ico 1 (p^(r-1)), (q118 (p^(r-1)) k:q71 p)*(q133 p r (p*k)-1)

lemma q12 {r : ℕ} (hr : 0<r) :
    (a (p^r):q71 p)-(a (p^(r-1)):q71 p)=
      (p:q71 p)^(3*r)*V p r+D p r := by
  let S := Ico 1 (p^r)
  let P := S.filter (fun k => p∣k)
  let P' := q110 p (p^r)
  let f := fun k => (q118 (p^r) k:q71 p)
  have hp := (Fact.out : p.Prime).pos
  have e : p^r=p*p^(r-1) := by nth_rw 1 [show r=r-1+1 by omega]; rw [pow_succ']
  have part : (∑ k∈P,f k)+(∑ k∈P',f k)=∑ k∈S,f k :=
    sum_filter_add_sum_filter_not ..
  have divs : (∑ k∈P,f k) =
      ∑ k ∈ Ico 1 (p^(r-1)), (q118 (p^(r-1)) k:q71 p)*q133 p r (p*k) := by
    symm
    apply sum_bij (fun k _ => p*k)
    · intro k hk
      have h := mem_Ico.mp hk
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp h.1,?_⟩,dvd_mul_right _ _⟩
      rw [e]
      exact Nat.mul_lt_mul_of_pos_left h.2 hp
    · intro i hi j hj he
      exact Nat.eq_of_mul_eq_mul_left hp he
    · intro k hk
      obtain ⟨h, j, rfl⟩ := mem_filter.mp hk
      obtain ⟨l,u⟩ := mem_Ico.mp h
      refine ⟨j,mem_Ico.mpr ⟨?_,?_⟩,rfl⟩
      · by_contra! bad
        have e : j=0 := by omega
        rw [e,mul_zero] at l
        omega
      · rw [e] at u
        exact Nat.lt_of_mul_lt_mul_left u
    · intro k hk
      have h := mem_Ico.mp hk
      exact (q122 hr (by omega) h.2).symm
  have units : (∑ k∈P',f k)=(p:q71 p)^(3*r)*V p r := by
    unfold V
    rw [mul_sum]
    apply sum_congr rfl
    intro k hk
    obtain ⟨h,hd⟩ := mem_filter.mp hk
    obtain ⟨l,u⟩ := mem_Ico.mp h
    dsimp [f]
    rw [q120 (by omega) u,q70 hd,mul_pow,←pow_mul,mul_comm r 3]
    ring
  rw [q117 (pow_pos hp r),q117 (pow_pos hp (r-1))]
  push_cast
  change (1+∑ k∈S,f k)-(1+_)=_
  rw [←part,divs,units]
  unfold D
  simp only [mul_sub,mul_one,sum_sub_distrib]
  ring

lemma q30 {r : ℕ} (hr : 0<r)
    (hV : (p:q71 p)^3∣V p r)
    (hD : (p:q71 p)^(3*r+3)∣D p r) :
    (p:ℤ)^(3*r+3) ∣ a (p^r)-a (p^(r-1)) := by
  have e := dvd_add (q82 (dvd_refl ((p:q71 p)^(3*r))) hV) hD
  rw [←q12 hr] at e
  obtain ⟨u,hu⟩ := e
  have eq : (((a (p^r):ℤ)-(a (p^(r-1)):ℤ):ℤ):ℚ)=(p:ℚ)^(3*r+3)*(u:ℚ) := by
    have he := congrArg (fun z : q71 p => (z:ℚ)) hu
    push_cast
    exact he
  exact q52 u.property eq

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma q84 (n : ℕ) :
    (∑ b ∈ range n, (2*(b:q71 p)+1))=(n:q71 p)^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    push_cast
    ring

lemma q146 {n : ℕ} {C : q71 p} {F T : ℕ → q71 p}
    (hp2 : p≠2) (hn : p∣n) (hC : (p:q71 p)^2∣C)
    (hF : ∀ b<n, (p:q71 p)∣F b-1)
    (hT : ∀ b<n, (p:q71 p)^3∣2*T b+C*(2*(b:q71 p)+1)) :
    (p:q71 p)^3∣∑ b∈range n,F b*T b := by
  let q : q71 p := p
  apply q25 hp2
  have h (b : ℕ) (hb : b∈range n) :
      q^3∣2*(F b*T b)+C*(2*(b:q71 p)+1) := by
    have h₁ := dvd_mul_of_dvd_right (hT b (mem_range.mp hb)) (F b)
    have hf := hF b (mem_range.mp hb)
    have h₂ : q^3∣(F b-1)*C*(2*(b:q71 p)+1) := by
      apply dvd_mul_of_dvd_left
      exact q82 (i:=1) (j:=2) (by simpa only [pow_one]) hC
    convert dvd_sub h₁ h₂ using 1
    ring
  have hs := Finset.dvd_sum h
  rw [sum_add_distrib,←mul_sum,←mul_sum,q84] at hs
  have hnR : q∣(n:q71 p) := Nat.cast_dvd_cast hn
  have hnPow : q^3∣C*(n:q71 p)^2 := by
    apply q82 (i:=2) (j:=1) hC
    simpa only [pow_one,pow_two] using dvd_mul_of_dvd_left hnR (n:q71 p)
  simpa only [add_sub_cancel_right] using dvd_sub hs hnPow

lemma q7 {r P n : ℕ} (e : p^r=n*P) (hP : p∣P) :
    V p r=∑ b ∈ range n, ∑ j∈q110 p P,
      (safe p (b*P+j))^3*q72 p r (b*P+j) := by
  let f := fun k => (safe p k)^3*q72 p r k
  have hf (i : ℕ) (hi : p∣i) : f i=0 := by simp [f,safe,hi]
  have erange : V p r=∑ k∈range (p^r), f k := by
    unfold V
    apply sum_subset
    · intro k hk
      exact mem_range.mpr (mem_Ico.mp (mem_filter.mp hk).1).2
    · intro k hk ho
      apply hf
      by_cases z : k=0
      · simp [z]
      by_contra! h
      exact ho (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp hk⟩,h⟩)
  have hIco : Ico 0 (n*P)=range (n*P) := by ext i; simp
  rw [erange,e,←hIco]
  simpa only [Nat.zero_mul,Nat.zero_add] using q18 hP f hf 0 n

lemma q8 {r : ℕ} (hr : 3≤r) :
    (p:q71 p)^3 ∣ V p r -
      ∑ b ∈ range (p^2),
        q23 p r ((b+1)*p^(r-2)) (p^(r-2))*q6 p 3 (p^(r-2)) b := by
  let P := p^(r-2)
  have hpP : p∣P := dvd_pow_self _ (by omega)
  have e : p^r=p^2*P := by dsimp [P]; rw [←pow_add]; congr 1; omega
  rw [q7 e hpP,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro b hb
  unfold q6
  rw [mul_sum,←sum_sub_distrib]
  apply Finset.dvd_sum
  intro j hj
  have jl := mem_Ico.mp (mem_filter.mp hj).1
  have hbP : (b+1)*P≤p^r := by
    rw [e]
    exact Nat.mul_le_mul_right _ (by have := mem_range.mp hb; omega)
  have hbJ : b*p^(r-2)+j≤p^r := by
    change b*P+j≤p^r
    rw [Nat.add_mul,one_mul] at hbP
    omega
  have hpt := q139 (p:=p) (r:=r) (b:=b) (j:=j) hr (by omega) jl.2.le hbJ
  have h := dvd_mul_of_dvd_right hpt ((safe p (b*P+j))^3)
  convert h using 1
  ring

lemma q9 {r : ℕ} (hr : 3≤r)
    (h : ∀ b<p^2, (p:q71 p)^3∣q6 p 3 (p^(r-2)) b) :
    (p:q71 p)^3∣V p r := by
  have hd : (p:q71 p)^3 ∣ ∑ b ∈ range (p^2),
      q23 p r ((b+1)*p^(r-2)) (p^(r-2))*q6 p 3 (p^(r-2)) b :=
    Finset.dvd_sum fun b hb => dvd_mul_of_dvd_right (h b (mem_range.mp hb)) _
  simpa only [sub_add_cancel] using dvd_add (q8 hr) hd

lemma q10 (hp2 : p≠2) {C : q71 p}
    (hC : (p:q71 p)^2∣C)
    (hblock : ∀ b<p^2, (p:q71 p)^3 ∣ 2*q6 p 3 p b+C*(2*(b:q71 p)+1)) :
    (p:q71 p)^3∣V p 3 := by
  let F := fun b => q23 p 3 ((b+1)*p) p
  have he := q146 (p:=p) (n:=p^2) (F:=F)
    (T:=fun b => q6 p 3 p b) hp2 (dvd_pow_self _ (by decide)) hC (fun b hb => by
      have hh : (b+1)*p^(3-2) ≤ p^3 := by
        have hm := Nat.mul_le_mul_right p (show b+1≤p^2 by omega)
        rw [show 3-2=1 by decide, pow_one,show p^3=p^2*p from pow_succ p 2]
        exact hm
      simpa only [F,show 3-2=1 by decide,pow_one] using
        q74 (p:=p) (by decide : 3≤3) hh) hblock
  have hc := q8 (p:=p) (by decide : 3≤3)
  have hc' : (p:q71 p)^3∣ V p 3-∑ b∈range (p^2),F b*q6 p 3 p b := by
    simpa only [F,show 3-2=1 by decide,pow_one] using hc
  simpa only [sub_add_cancel] using dvd_add hc' he

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma q59 {b j : ℕ} (hj : ¬p∣j) :
    (p:q71 p)∣safe p (b*p+j)-safe p j := by
  have hd : ¬p∣b*p+j := fun h => hj (Nat.dvd_add_iff_right (dvd_mul_left _ _) |>.mpr h)
  have eq : ((b*p+j:ℕ):q71 p)=(j:q71 p)+((b:q71 p)*p) := by
    push_cast
    ring
  have eh := q109 (q105 j hj) (q105 (b*p+j) hd) eq
  refine ⟨-(b:q71 p)*safe p j*safe p (b*p+j),?_⟩
  rw [eh]
  ring

lemma q5 {b j : ℕ} (hp2 : p≠2) :
    (p:q71 p)∣H p 1 (b*p+j)-H p 1 j := by
  have hB : p∣b*p := dvd_mul_left _ _
  have h₁ := (Nat.cast_dvd_cast (α:=q71 p) hB).trans
    (q44 hp2 hB (by decide : Odd (1:ℕ)))
  rw [q49 (by decide : 0 < (1:ℕ)),q49 (by decide : 0 < (1:ℕ)),
    sum_range_add, ←q49 (by decide : 0 < (1:ℕ))]
  have h₂ : (p:q71 p) ∣ (∑ i∈range j, safe p (b*p+i)^1) - ∑ i∈range j, safe p i^1 := by
    rw [←sum_sub_distrib]
    apply Finset.dvd_sum
    intro i hi
    simp only [pow_one]
    by_cases h : p∣i
    · have hh := dvd_add hB h
      simp [safe,h,hh]
    · exact q59 h
  convert dvd_add h₁ h₂ using 1
  ring

lemma q132 {b j : ℕ} (hb : b<p) (hj : j∈q110 p p)
    (hSlice : (p:q71 p)∣H p 1 (b*p+j)-H p 1 j) :
    (p:q71 p)^3∣
      (safe p (b*p+j))^3*q72 p 2 (b*p+j)-
      ((safe p (b*p+j))^3*q72 p 1 (b+1)-
        -(p:q71 p)^2*((safe p j)^3*H p 1 j)) := by
  let q : q71 p := p
  let F := q72 p 1 (b+1)
  let x := safe p (b*p+j)
  let y := safe p j
  have jl := mem_Ico.mp (mem_filter.mp hj).1
  have w := q140 (p:=p) (b:=b) (j:=j) (by omega) jl.2.le
  have d0 := (pow_dvd_pow q (show 3≤2*2 by decide)).trans (q134 (p:=p) 2 (b*p+j))
  have d1 : q^3∣q^2*(H p 1 (b*p+j)-H p 1 j) :=
    q82 (i:=2) (j:=1) (dvd_refl _) (by simpa only [pow_one])
  have hu : q^3∣q133 p 2 (b*p+j)-1-q^2*H p 1 j := by
    convert dvd_add d0 d1 using 1
    dsimp [q]
    ring
  have d2 : q^3∣ (x^3*F)*(q133 p 2 (b*p+j)-1-q^2*H p 1 j) :=
    dvd_mul_of_dvd_right hu _
  have d3 : q∣x^3-y^3 :=
    (q59 (b:=b) (mem_filter.mp hj).2).trans (sub_dvd_pow_sub_pow x y 3)
  have dF : q∣F-1 := q77 (p:=p) (by simpa only [pow_one] using Nat.succ_le_of_lt hb)
  have d4 : q∣x^3*F-y^3 := by
    convert dvd_add (dvd_mul_of_dvd_right dF (x^3)) d3 using 1
    ring
  have dp : q^3∣q^2*((x^3*F-y^3)*H p 1 j) :=
    q82 (i:=2) (j:=1) (dvd_refl _) (by
      simpa only [pow_one] using dvd_mul_of_dvd_left d4 (H p 1 j))
  rw [w]
  simp only [neg_mul,sub_neg_eq_add]
  change q^3∣x^3*(F*q133 p 2 (b*p+j))-(x^3*F+q^2*(y^3*H p 1 j))
  convert dvd_add d2 dp using 1
  ring

lemma q11 (hp2 : p≠2) {C : q71 p}
    (hC : (p:q71 p)^2∣C)
    (hblock : ∀ b<p, (p:q71 p)^3 ∣ 2*q6 p 3 p b+C*(2*(b:q71 p)+1))
    (hSlice : ∀ b<p, ∀ j∈q110 p p, (p:q71 p)∣H p 1 (b*p+j)-H p 1 j) :
    (p:q71 p)^3∣V p 2 := by
  let F := fun b => q72 p 1 (b+1)
  let q : q71 p := p
  let A := ∑ b∈range p,F b*q6 p 3 p b
  let B := ∑ j∈q110 p p,(safe p j)^3*H p 1 j
  have hd : q^3∣A := q146 hp2 (dvd_refl _) hC (fun b hb =>
    q77 (p:=p) (by simpa only [pow_one] using Nat.succ_le_of_lt hb)) hblock
  have d : q^3∣V p 2-(A+q^3*B) := by
    rw [q7 (by rw [pow_two]) (dvd_refl p)]
    have e (b : ℕ) (hb : b∈range p) :
        q^3∣(∑ j∈q110 p p,(safe p (b*p+j))^3*q72 p 2 (b*p+j))-
          (F b*q6 p 3 p b+q^2*B) := by
      unfold q6 B
      rw [mul_sum,mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply Finset.dvd_sum
      intro j hj
      have hh := q132 (mem_range.mp hb) hj (hSlice b (mem_range.mp hb) j hj)
      convert hh using 1
      dsimp [F,q]
      ring
    have hh := Finset.dvd_sum e
    rw [sum_sub_distrib,sum_add_distrib] at hh
    have count : (∑ _∈range p,q^2*B)=q^3*B := by
      simp only [sum_const,card_range,nsmul_eq_mul]
      dsimp [q]
      ring
    rw [count] at hh
    exact hh
  have hz : q^3∣A+q^3*B := dvd_add hd (dvd_mul_right _ _)
  simpa only [sub_add_cancel] using dvd_add d hz

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def q1 (p r k : ℕ) [Fact p.Prime] : q71 p :=
  (q118 (p^(r-1)) k:q71 p)*(q133 p r (p*k)-1)

noncomputable def q0 (p r s : ℕ) [Fact p.Prime] : q71 p :=
  ∑ u∈q110 p (p^(r-s)), (safe p u)^3*q72 p (r-1) (p^(s-1)*u)*
    (q133 p r (p^s*u)-1)

lemma q87 {t u : ℕ} (hu : ¬p∣u) :
    padicValNat p (p^t*u)=t := by
  have h0 : u≠0 := by rintro rfl; exact hu (dvd_zero _)
  have hp := (Fact.out : p.Prime).pos
  rw [padicValNat.mul (pow_pos hp _).ne' h0,padicValNat.prime_pow,padicValNat.eq_zero_of_not_dvd hu,add_zero]

lemma q69 {r t u : ℕ} (hu : ¬p∣u) :
    q65 p r (p^t*u)=(p:q71 p)^(r-t)*safe p u := by
  have hp := (Fact.out : p.Prime).pos
  rw [q65,q87 hu,Nat.mul_div_cancel_left u (pow_pos hp _)]

lemma q3 {r s : ℕ} (hs : 0<s) (hsr : s<r) :
    (∑ k∈(Ico 1 (p^(r-1))).filter (fun k => padicValNat p k+1=s), q1 p r k) =
      (p:q71 p)^(3*(r-s))*q0 p r s := by
  let t := s-1
  have hpt : 0<p^t := pow_pos (Fact.out : p.Prime).pos _
  have et : p^t*p^(r-s)=p^(r-1) := by rw [←pow_add]; congr 1; dsimp [t]; omega
  have etc : p*p^t=p^s := by rw [←pow_succ']; congr 1; dsimp [t]; omega
  unfold q0
  rw [mul_sum]
  symm
  apply sum_bij (fun u _ => p^t*u)
  · intro u hu
    obtain ⟨h,hd⟩ := mem_filter.mp hu
    obtain ⟨l,hi⟩ := mem_Ico.mp h
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hpt l,?_⟩,?_⟩
    · rw [←et]
      exact Nat.mul_lt_mul_of_pos_left hi hpt
    · rw [q87 hd]
      dsimp [t]
      omega
  · intro u _ v _ hh
    exact Nat.eq_of_mul_eq_mul_left hpt hh
  · intro k hk
    obtain ⟨h,ht⟩ := mem_filter.mp hk
    obtain ⟨l,hi⟩ := mem_Ico.mp h
    obtain ⟨decomp,pu⟩ := q141 (p:=p) (show k≠0 by omega)
    have te : padicValNat p k=t := by dsimp [t]; omega
    rw [te] at decomp pu
    have pp : k/p^t < p^(r-s) := by
      rw [decomp,←et] at hi
      exact Nat.lt_of_mul_lt_mul_left hi
    exact ⟨k/p^t,mem_filter.mpr ⟨mem_Ico.mpr ⟨by
      have z : k/p^t≠0 := fun e => by rw [e,mul_zero] at decomp; omega
      exact Nat.one_le_iff_ne_zero.mpr z,pp⟩,pu⟩,decomp.symm⟩
  · intro u hu
    obtain ⟨h,hd⟩ := mem_filter.mp hu
    obtain ⟨l,hi⟩ := mem_Ico.mp h
    have h0 : 0<p^t*u := Nat.mul_pos hpt l
    have hb : p^t*u<p^(r-1) := by rw [←et]; exact Nat.mul_lt_mul_of_pos_left hi hpt
    unfold q1
    rw [q120 h0 hb,q69 hd,mul_pow,←pow_mul,
      ←mul_assoc p (p^t) u,etc]
    have ee : (r-1-t)*3=3*(r-s) := by dsimp [t]; omega
    rw [ee]
    ring

lemma q4 {r k : ℕ} (hp2 : p≠2) (hp3 : p≠3) (hk : k∈Ico 1 (p^(r-1)))
    (hlo : padicValNat p k+1 ≤ r-3) :
    (p:q71 p)^(3*r+3)∣q1 p r k := by
  obtain ⟨k0,kh⟩ := mem_Ico.mp hk
  let s := padicValNat p k+1
  have s0 : 0<s := by dsimp [s]; omega
  have hs : s≤r-3 := hlo
  have dv : p^s∣p*k := by
    dsimp [s]
    rw [pow_succ']
    exact Nat.mul_dvd_mul (dvd_refl p)
      ((padicValNat_dvd_iff_le (show k≠0 by omega)).2 le_rfl)
  have hl := q135 (show s≤r by omega) s0 dv hp2 hp3
  have d : (p:q71 p)^(r-s)∣q65 p (r-1) k := by
    unfold q65
    have ee : r-1-padicValNat p k=r-s := by dsimp [s]; omega
    rw [ee]
    exact dvd_mul_right _ _
  have dc : (p:q71 p)^(3*(r-s))∣(q118 (p^(r-1)) k:q71 p) := by
    rw [q120 (by omega) kh, mul_comm 3 (r-s),pow_mul]
    exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd d 3) _
  exact (pow_dvd_pow _ (show 3*r+3≤3*(r-s)+(r+2*s) by omega)).trans (q82 dc hl)

lemma q2 {r : ℕ} (hr : 2≤r) (hp2 : p≠2) (hp3 : p≠3)
    (ht : (p:q71 p)^(3*r)∣q0 p r (r-1))
    (hn : 3≤r → (p:q71 p)^(3*r-3)∣q0 p r (r-2)) :
    (p:q71 p)^(3*r+3)∣D p r := by
  let S := Ico 1 (p^(r-1))
  let v := fun k => padicValNat p k+1
  let T := S.filter (fun k => v k=r-1)
  let M := (S.filter fun k => v k≠r-1).filter (fun k => v k=r-2)
  let L := (S.filter fun k => v k≠r-1).filter (fun k => v k≠r-2)
  have p1 : (∑ k∈T,q1 p r k)+(∑ k∈S.filter (fun k => v k≠r-1),q1 p r k)=D p r :=
    sum_filter_add_sum_filter_not ..
  have p2 : (∑ k∈M,q1 p r k)+(∑ k∈L,q1 p r k)=
      ∑ k∈S.filter (fun k => v k≠r-1),q1 p r k :=
    sum_filter_add_sum_filter_not ..
  have htop : (p:q71 p)^(3*r+3)∣∑ k∈T,q1 p r k := by
    change (p:q71 p)^(3*r+3)∣∑ k∈S.filter (fun k => padicValNat p k+1=r-1),q1 p r k
    rw [q3 (by omega : 0<r-1) (by omega : r-1<r)]
    have ee : 3*(r-(r-1))=3 := by omega
    rw [ee,show 3*r+3=3+3*r by omega]
    exact q82 (dvd_refl _) ht
  have hmid : (p:q71 p)^(3*r+3)∣∑ k∈M,q1 p r k := by
    by_cases h3 : 3≤r
    · have eq : M=S.filter (fun k => padicValNat p k+1=r-2) := by
        ext k
        simp only [M,v,mem_filter]
        constructor
        · intro h; exact ⟨h.1.1,h.2⟩
        · intro h; exact ⟨⟨h.1,by omega⟩,h.2⟩
      rw [eq,show S=Ico 1 (p^(r-1)) from rfl,q3 (by omega : 0<r-2) (by omega : r-2<r)]
      have ee : 3*(r-(r-2))=6 := by omega
      rw [ee,show 3*r+3=6+(3*r-3) by omega]
      exact q82 (dvd_refl _) (hn h3)
    · have e : M=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro k hk
        have h := (mem_filter.mp hk).2
        dsimp [v] at h
        omega
      simp [e]
  have hlo : (p:q71 p)^(3*r+3)∣∑ k∈L,q1 p r k := by
    apply Finset.dvd_sum
    intro k hk
    have hf := mem_filter.mp (show k∈(S.filter (fun k => v k≠r-1)).filter (fun k => v k≠r-2) from hk)
    obtain ⟨h,h₁⟩ := mem_filter.mp hf.1
    have h₂ := hf.2
    have kh := mem_Ico.mp h
    have vl := q142 (p:=p) (show 0<k by omega) kh.2
    apply q4 hp2 hp3 h
    dsimp [v] at h₁ h₂
    omega
  rw [←p1,←p2]
  exact dvd_add htop (dvd_add hmid hlo)

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

noncomputable def WH (p r s m : ℕ) [Fact p.Prime] : q71 p :=
  ∑ u∈q110 p (p^(r-s)), (safe p u)^m*q72 p (r-1) (p^(s-1)*u)

lemma q147 {r s m : ℕ} (hs : 0<s) (hsr : s<r) :
    (p:q71 p)∣WH p r s m-H p m (p^(r-s)) := by
  unfold WH H
  rw [←sum_sub_distrib]
  apply Finset.dvd_sum
  intro u hu
  have hu' := (mem_Ico.mp (mem_filter.mp hu).1).2
  have e : p^(s-1)*p^(r-s)=p^(r-1) := by rw [←pow_add]; congr 1; omega
  have hu'' : p^(s-1)*u≤p^(r-1) := by
    rw [←e]
    exact Nat.mul_le_mul_left _ hu'.le
  have he := dvd_mul_of_dvd_right (q77 hu'') ((safe p u)^m)
  convert he using 1
  ring

lemma q148 {r s : ℕ} (hs : 0<s) (hsr : s<r) (hp2 : p≠2) :
    (p:q71 p)∣WH p r s 1 := by
  have P : p∣p^(r-s) := dvd_pow_self _ (by omega)
  have d := (Nat.cast_dvd_cast (α:=q71 p) P).trans
    (q44 hp2 P (by decide : Odd (1:ℕ)))
  simpa only [sub_add_cancel] using dvd_add (q147 (m:=1) hs hsr) d

lemma q149 {r s : ℕ} (hs : 0<s) (hsr : s<r) (hp2 : p≠2) (hp3 : p≠3) :
    (p:q71 p)∣WH p r s 2 := by
  have P : p∣p^(r-s) := dvd_pow_self _ (by omega)
  have d : (p:q71 p)∣H p 2 (p^(r-s)) := by
    simpa only [pow_one] using q51 (p:=p) (show 0<(1:ℕ) by decide) (by simpa only [pow_one]) hp2 hp3
  simpa only [sub_add_cancel] using dvd_add (q147 (m:=2) hs hsr) d

lemma q108 {r s target : ℕ} (hp2 : p≠2)
    (hMain : ∀ u∈q110 p (p^(r-s)), (p:q71 p)^target ∣
      2*(q133 p r (p^s*u)-1)-
      (-(p:q71 p)^r*((p^s*u:ℕ):q71 p)-3*(p:q71 p)^(2*r))*
        ((u:q71 p)*H p 2 (p^s)))
    (hA : (p:q71 p)^target∣(p:q71 p)^(r+s)*H p 2 (p^s)*WH p r s 1)
    (hB : (p:q71 p)^target∣3*(p:q71 p)^(2*r)*H p 2 (p^s)*WH p r s 2) :
    (p:q71 p)^target∣q0 p r s := by
  let q : q71 p := p
  let Q := H p 2 (p^s)
  let C1 := -q^(r+s)*Q
  let C2 := 3*q^(2*r)*Q
  let W := fun u => q72 p (r-1) (p^(s-1)*u)
  let U := fun u => q133 p r (p^s*u)-1
  have d (u : ℕ) (hu : u∈q110 p (p^(r-s))) :
      q^target∣2*((safe p u)^3*W u*U u)-
        (C1*((safe p u)^1*W u)-C2*((safe p u)^2*W u)) := by
    have z := dvd_mul_of_dvd_right (hMain u hu) ((safe p u)^3*W u)
    have hi := q105 u (mem_filter.mp hu).2
    have hi₁ : (u:q71 p)^2*(safe p u)^3=safe p u := by
      rw [show (u:q71 p)^2*(safe p u)^3=((u:q71 p)*safe p u)^2*safe p u by ring,hi]
      simp
    have hi₂ : (u:q71 p)*(safe p u)^3=(safe p u)^2 := by
      rw [show (u:q71 p)*(safe p u)^3=((u:q71 p)*safe p u)*(safe p u)^2 by ring,hi,one_mul]
    convert z using 1
    dsimp [q,C1,C2,Q,W,U]
    push_cast
    rw [pow_add,pow_one]
    linear_combination (-((p:q71 p)^r*(p:q71 p)^s*H p 2 (p^s)*q72 p (r-1) (p^(s-1)*u)))*hi₁
      - (3*(p:q71 p)^(2*r)*H p 2 (p^s)*q72 p (r-1) (p^(s-1)*u))*hi₂
  have h := Finset.dvd_sum d
  rw [sum_sub_distrib, sum_sub_distrib,←mul_sum,←mul_sum,←mul_sum] at h
  change q^target∣2*q0 p r s-(C1*WH p r s 1-C2*WH p r s 2) at h
  have hA' := dvd_neg.mpr hA
  have hA'' : q^target∣C1*WH p r s 1 := by
    simpa only [C1,neg_mul] using hA'
  change q^target∣C2*WH p r s 2 at hB
  apply q25 hp2
  simpa only [sub_add_cancel] using dvd_add h (dvd_sub hA'' hB)

lemma q39 {s K : ℕ} (hs : 0<s) (hK : p^s∣K) (hp2 : p≠2) :
    (p:q71 p)^(3*s)∣2*H p 1 K+(K:q71 p)*H p 2 K := by
  have d := pow_dvd_pow_of_dvd (q17 hK) 3
  have h := d.trans (q38 hp2 ((dvd_pow_self p hs.ne').trans hK))
  simpa only [←pow_mul,mul_comm s 3] using h

lemma q88 {r : ℕ} (hr : 3≤r) (hp2 : p≠2) (hp3 : p≠3) :
    (p:q71 p)^(3*r-3)∣q0 p r (r-2) := by
  let s := r-2
  have hs : 0<s := by dsimp [s]; omega
  have hsr : s<r := by dsimp [s]; omega
  have hQ : (p:q71 p)^s∣H p 2 (p^s) := q51 hs (dvd_refl _) hp2 hp3
  apply q108 (r:=r) (s:=s) hp2
  · intro u hu
    have hk : p^s∣p^s*u := dvd_mul_right _ _
    apply q136 (s:=s) (d:=3*s) (e:=2*s) hs hsr.le hk hp2 hp3
      (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) (by omega)
      (q39 hs hk hp2)
    simpa only [mul_comm (p^s) u] using q115 (p:=p) hs hp2 u
  · have d₁ := q82 (dvd_refl ((p:q71 p)^(r+s))) hQ
    have d₂ : (p:q71 p)^1∣WH p r s 1 := by
      simpa only [pow_one] using q148 hs hsr hp2
    have h := q82 d₁ d₂
    rw [show 3*r-3=(r+s+s)+1 by dsimp [s]; omega]
    exact h
  · have d₁ := q82 (dvd_refl ((p:q71 p)^(2*r))) hQ
    have hd := (pow_dvd_pow (p:q71 p) (show 3*r-3≤2*r+s by dsimp [s]; omega)).trans d₁
    rw [mul_assoc 3 _ _,mul_assoc 3 _ _]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _

lemma q126 {r : ℕ} (hr : 2≤r) (hp2 : p≠2) (hp3 : p≠3)
    (hseven : r=2 → 7≤p)
    (hWeight : (p:q71 p)^2∣WH p r (r-1) 1) :
    (p:q71 p)^(3*r)∣q0 p r (r-1) := by
  let s := r-1
  have hs : 0<s := by dsimp [s]; omega
  have hsr : s<r := by dsimp [s]; omega
  have hQ : (p:q71 p)^s∣H p 2 (p^s) := q51 hs (dvd_refl _) hp2 hp3
  apply q108 (r:=r) (s:=s) hp2
  · intro u hu
    have hk : p^s∣p^s*u := dvd_mul_right _ _
    by_cases hr' : 3≤r
    · apply q136 (s:=s) (d:=3*s) (e:=2*s) hs hsr.le hk hp2 hp3
        (by dsimp [s]; omega) (by dsimp [s]; omega) (by dsimp [s]; omega) (by omega)
        (q39 hs hk hp2)
      simpa only [mul_comm (p^s) u] using q115 (p:=p) hs hp2 u
    · have e : r=2 := by omega
      have s1 : s=1 := by dsimp [s]; omega
      have kp : p∣p^s*u := by simpa only [s1,pow_one] using hk
      have hp7 := hseven e
      apply q136 (s:=s) (d:=4) (e:=3) hs hsr.le hk hp2 hp3
        (by omega) (by omega) (by dsimp [s]; omega) (by omega)
      · apply q46 kp hp2
        simpa only [s1,pow_one,mul_comm p u] using q42 (p:=p) hp7 u
      · simpa only [s1,pow_one,mul_comm p u] using q116 (p:=p) hp7 u
  · have h := q82 (q82 (dvd_refl ((p:q71 p)^(r+s))) hQ) hWeight
    rw [show 3*r=(r+s+s)+2 by dsimp [s]; omega]
    exact h
  · have d₁ := q82 (dvd_refl ((p:q71 p)^(2*r))) hQ
    have d₂ : (p:q71 p)^1∣WH p r s 2 := by
      simpa only [pow_one] using q149 hs hsr hp2 hp3
    have h := dvd_mul_of_dvd_right (q82 d₁ d₂) (3:q71 p)
    rw [show 3*r=(2*r+s)+1 by dsimp [s]; omega]
    simpa only [mul_assoc] using h

end A361714
namespace A361714

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma q145 {r u : ℕ} (hr : 2 ≤ r) (hu : u ∈ q110 p p) :
    (p : q71 p)^2 ∣
      q72 p (r-1) (p^(r-2)*u)-1-(p : q71 p)*H p 1 u := by
  have hp := (Fact.out : p.Prime).pos
  have hup := (mem_Ico.mp (mem_filter.mp hu).1).2
  let M := p^(r-2)
  have hM : 0 < M := pow_pos hp _
  have hP : M*p=p^(r-1) := by
    dsimp [M]
    rw [←pow_succ, show r-2+1=r-1 by omega]
  have hk : M*u < p^(r-1) := by
    rw [←hP]
    exact Nat.mul_lt_mul_of_pos_left hup hM
  have hprod : q72 p 1 u =
      ∏ j ∈ (Ico 1 (M*u)).filter (fun j => M∣j), q26 (q65 p (r-1) j) := by
    unfold q72
    apply prod_bij (fun j _ => M*j)
    · intro j hj
      have h := mem_Ico.mp hj
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨?_,Nat.mul_lt_mul_of_pos_left h.2 hM⟩,dvd_mul_right _ _⟩
      exact Nat.mul_pos hM h.1
    · intro i hi j hj h
      exact Nat.eq_of_mul_eq_mul_left hM h
    · intro j hj
      obtain ⟨h,v,rfl⟩ := mem_filter.mp hj
      have hv := mem_Ico.mp h
      refine ⟨v,mem_Ico.mpr ⟨?_,Nat.lt_of_mul_lt_mul_left hv.2⟩,rfl⟩
      by_contra! h0
      have e : v=0 := by omega
      rw [e,mul_zero] at hv
      omega
    · intro j hj
      congr 1
      have hj' := mem_Ico.mp hj
      have hjp : 0 < j := hj'.1
      have hMjp : 0 < M*j := Nat.mul_pos hM hjp
      have hMj : M*j < p^(r-1) :=
        (Nat.mul_lt_mul_of_pos_left hj'.2 hM).trans hk
      apply Subtype.ext
      have hjp' : j < p^1 := by simpa using hj'.2.trans hup
      rw [q66 hjp hjp',q66 hMjp hMj,pow_one]
      have hPQ : (M : ℚ)*(p : ℚ)=(p : ℚ)^(r-1) := by exact_mod_cast hP
      rw [←hPQ,Nat.cast_mul]
      field_simp [show (M:ℚ)≠0 by positivity,show (j:ℚ)≠0 by positivity]
  have hd := q76 (p:=p) (r:=r-1) (k:=M*u) (m:=2) (by omega) hk.le
  rw [show r-1+1-2=r-2 by omega] at hd
  change (p:q71 p)^2 ∣ q72 p (r-1) (M*u) -
    ∏ j ∈ (Ico 1 (M*u)).filter (fun j => M∣j), q26 (q65 p (r-1) j) at hd
  rw [←hprod] at hd
  have huweight : q72 p 1 u = q133 p 1 u := by
    rw [q75]
    have he : (Ico 1 u).filter (fun j => p∣j) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      have ⟨h,hdv⟩ := mem_filter.mp hj
      have hj' := mem_Ico.mp h
      exact (not_le_of_gt (hj'.2.trans hup)) (Nat.le_of_dvd hj'.1 hdv)
    simp [q23,he]
  have hlin := q134 (p:=p) 1 u
  rw [←huweight] at hlin
  convert dvd_add hd (show (p:q71 p)^2 ∣
      q72 p 1 u-1-(p:q71 p)*H p 1 u by simpa using hlin) using 1
  dsimp [M]
  ring

omit [Fact p.Prime] in
lemma q112 (K : ℕ) :
    q110 p (K+1) = if p∣K then q110 p K else insert K (q110 p K) := by
  by_cases h : p∣K
  · rw [if_pos h]
    ext j
    simp only [q110,mem_filter,mem_Ico]
    constructor
    · rintro ⟨⟨hj1,hj2⟩,hn⟩
      have he : j≠K := by rintro rfl; exact hn h
      exact ⟨⟨hj1,by omega⟩,hn⟩
    · exact fun ⟨⟨a,b⟩,c⟩ => ⟨⟨a,by omega⟩,c⟩
  · rw [if_neg h]
    have hK : 1≤K := by cases K <;> simp_all
    ext j
    simp only [q110,mem_filter,mem_Ico,mem_insert]
    constructor
    · rintro ⟨⟨hj1,hj2⟩,hn⟩
      by_cases e : j=K
      · exact Or.inl e
      · exact Or.inr ⟨⟨hj1,by omega⟩,hn⟩
    · rintro (rfl | ⟨⟨a,b⟩,c⟩)
      · exact ⟨⟨hK,by omega⟩,h⟩
      · exact ⟨⟨a,by omega⟩,c⟩

lemma q48 (K : ℕ) :
    2 * (∑ u ∈ q110 p K, safe p u * H p 1 u) =
      (H p 1 K)^2 - H p 2 K := by
  induction K with
  | zero => simp [q110,H]
  | succ K ih =>
    by_cases h : p∣K
    · have hs : q110 p (K+1) = q110 p K := by simp [q112,h]
      have he (m : ℕ) : H p m (K+1) = H p m K := by simp only [H,hs]
      rw [hs,he,he]
      exact ih
    · have hs : q110 p (K+1) = insert K (q110 p K) := by simp [q112,h]
      have hn : K ∉ q110 p K := by simp [q110]
      have he (m : ℕ) : H p m (K+1) = (safe p K)^m + H p m K := by
        simp only [H,hs,sum_insert hn]
      rw [hs,sum_insert hn,he,he,pow_one]
      linear_combination ih

lemma q127 {r : ℕ} (hr : 2 ≤ r) (hp2 : p≠2) (hp3 : p≠3) :
    (p:q71 p)^2 ∣
      ∑ u ∈ q110 p p, safe p u * q72 p (r-1) (p^(r-2)*u) := by
  let q := (p:q71 p)
  let S := ∑ u ∈ q110 p p, safe p u * H p 1 u
  have hQ2 : q ∣ H p 2 p := by
    simpa [q] using q51 (p:=p) (r:=1) (K:=p) (by decide) (by simp) hp2 hp3
  have hm : q^2 ∣ q*H p 2 p := by simpa [pow_two] using mul_dvd_mul_left q hQ2
  have hQ1 : q^2 ∣ H p 1 p := by
    have hb := q38 hp2 (dvd_refl p)
    have hb' : q^2 ∣ 2*H p 1 p+q*H p 2 p :=
      (pow_dvd_pow q (by decide : (2:ℕ)≤3)).trans hb
    apply q25 hp2
    simpa only [add_sub_cancel_right] using dvd_sub hb' hm
  have hS : q ∣ S := by
    apply q25 hp2
    change q ∣ 2 * (∑ u ∈ q110 p p, safe p u * H p 1 u)
    rw [q48]
    have h : q∣H p 1 p := (dvd_pow_self q (by decide : (2:ℕ)≠0)).trans hQ1
    exact dvd_sub (h.trans (dvd_pow_self _ (by decide : (2:ℕ)≠0))) hQ2
  have hpS : q^2 ∣ q*S := by simpa [pow_two] using mul_dvd_mul_left q hS
  have herror : q^2 ∣ ∑ u ∈ q110 p p, safe p u *
      (q72 p (r-1) (p^(r-2)*u)-1-q*H p 1 u) := by
    apply Finset.dvd_sum
    intro u hu
    exact dvd_mul_of_dvd_right (q145 hr hu) _
  have hrewrite : (∑ u ∈ q110 p p, safe p u *
      (q72 p (r-1) (p^(r-2)*u)-1-q*H p 1 u)) =
      (∑ u ∈ q110 p p, safe p u * q72 p (r-1) (p^(r-2)*u)) - H p 1 p - q*S := by
    have he : H p 1 p = ∑ u ∈ q110 p p,safe p u := by simp [H]
    rw [he]
    dsimp only [S]
    rw [mul_sum,←sum_sub_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro u hu
    ring
  rw [hrewrite] at herror
  convert dvd_add (dvd_add herror hpS) hQ1 using 1
  ring

end A361714

namespace A361714


end A361714

namespace A361714
open Finset

theorem q128 (p r:ℕ) (hp:p.Prime) (hp7:7≤p) (hr:2≤r) :
    (p:ℤ)^(3*r+3) ∣ a (p^r)-a (p^(r-1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : p≠2 := by omega
  have h3 : p≠3 := by omega
  have h7 (_h : r≤3) : 7≤p := hp7
  have hV : (p:q71 p)^3∣V p r := by
    by_cases h4 : 4≤r
    · apply q9 (by omega)
      intro b hb
      by_cases hr4 : r=4
      · rw [hr4,show 4-2=2 by decide]
        exact q20 h2 b
      · exact q19 (by omega) h2 b
    · have hp7 := h7 (by omega)
      let C := 3*(p:q71 p)*H p 4 p
      have hC : (p:q71 p)^2∣C := by
        have h := q42 (p:=p) hp7 1
        rw [one_mul] at h
        have hh := q82 (i:=1) (j:=1) (dvd_refl ((p:q71 p)^1))
          (show (p:q71 p)^1∣H p 4 p by simpa only [pow_one])
        simpa only [C,pow_one,mul_assoc] using dvd_mul_of_dvd_right hh (3:q71 p)
      have ha (b : ℕ) : (p:q71 p)^3∣2*q6 p 3 p b+C*(2*(b:q71 p)+1) := by
        have h := q22 (p:=p) hp7 b
        convert h using 1
        dsimp [C]
        push_cast
        ring
      have rr : r=2 ∨ r=3 := by omega
      rcases rr with rfl|rfl
      · exact q11 h2 hC (fun b _ => ha b) (fun _ _ _ _ => q5 h2)
      · exact q10 h2 hC (fun b _ => ha b)
  have hW : (p:q71 p)^2∣WH p r (r-1) 1 := by
    unfold WH
    rw [show r-(r-1)=1 by omega,show r-1-1=r-2 by omega,pow_one]
    simp only [pow_one]
    exact q127 hr h2 h3
  have hD := q2 hr h2 h3 (q126 hr h2 h3 (fun h => h7 (by omega)) hW)
    (fun h => q88 h h2 h3)
  exact q30 (by omega) hV hD

end A361714

namespace A361714
open Finset

def q85 (n:ℕ):ℤ := ∑k∈range n,(-1:ℤ)^(n+k+1)*
  ((n.choose k)*((n+k-1).choose k)^2:ℕ)

lemma q83 {n:ℕ} (hn:Odd n) (k:ℕ) :
    (-1:ℤ)^(n+k+1) = -(-1:ℤ)^(k+1) := by
  obtain ⟨t,rfl⟩ := hn
  rw [show 2*t+1+k+1=2*(t+1)+k by omega,pow_add,pow_mul]
  norm_num [pow_succ]

lemma q86 {n:ℕ} (hn:1≤n) (hodd:Odd n) : q85 n=2-a n := by
  have hall : q85 n= -(∑k∈range n,q118 n k) := by
    unfold q85
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro k hk
    rw [q83 hodd k]
    unfold q118
    push_cast
    ring
  have hsum : (∑k∈range n,q118 n k)= -1+∑k∈Ico 1 n,q118 n k := by
    rw [←sum_range_add_sum_Ico (q118 n) hn]
    simp [q118]
  rw [hall,hsum]
  unfold a
  ring

theorem q129 (p r:ℕ) (hp:p.Prime) (hp7:7≤p) (hr:2≤r) :
    (p:ℤ)^(3*r+3) ∣ q85 (p^r)-q85 (p^(r-1)) := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [q86 (pow_pos hp.pos _) (hodd.pow),
    q86 (pow_pos hp.pos _) (hodd.pow)]
  have he : (2-a (p^r))-(2-a (p^(r-1))) = -(a (p^r)-a (p^(r-1))) := by ring
  rw [he]
  exact dvd_neg.mpr (q128 p r hp hp7 hr)

end A361714

namespace A361714
open Finset
variable {p:ℕ} [Fact p.Prime]

lemma q92 {k:ℕ} (hk:k≤p) : q72 p 1 k=q133 p 1 k := by
  rw [q75]
  have he : (Ico 1 k).filter (fun j=>p∣j)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    have hj0 := (mem_Ico.mp (mem_filter.mp hj).1).1
    have hjp := lt_of_lt_of_le (mem_Ico.mp (mem_filter.mp hj).1).2 hk
    have := Nat.le_of_dvd hj0 (mem_filter.mp hj).2
    omega
  simp [q23,he]

lemma q90 (hp7:7≤p)
    (h13:(p:q71 p)∣∑k∈q110 p p,(safe p k)^3*H p 1 k) :
    (p:ℤ)^5 ∣ a p-a 1 := by
  let q : q71 p := p
  have hp := (Fact.out:p.Prime)
  have her : ∀k∈Ico 1 p,q^5∣(q118 p k:q71 p)-q^3*(safe p k)^3-
      q^4*((safe p k)^3*H p 1 k) := by
    intro k hk
    have hk0 := (mem_Ico.mp hk).1
    have hkp := (mem_Ico.mp hk).2
    have hku : ¬p∣k := by
      intro hd
      have := Nat.le_of_dvd hk0 hd
      omega
    have hw := q134 (p:=p) 1 k
    rw [←q92 hkp.le] at hw
    simp only [pow_one] at hw
    have he := q82 (i:=3) (j:=2) (dvd_refl (q^3)) hw
    have hem := dvd_mul_of_dvd_right he ((safe p k)^3)
    have hterm := q120 (r:=1) (by omega : 0<k) (by simpa only [pow_one] using hkp)
    rw [q70 hku,pow_one] at hterm
    simp only [pow_one] at hterm
    rw [hterm]
    convert hem using 1 <;> dsimp [q] <;> ring
  have herr := Finset.dvd_sum her
  have hsmall : q110 p p=Ico 1 p := by
    apply filter_eq_self.mpr
    intro k hk hd
    have := Nat.le_of_dvd (mem_Ico.mp hk).1 hd
    have := (mem_Ico.mp hk).2
    omega
  have h3 := q35 (p:=p) hp7 1
  simp only [one_mul] at h3
  have h3' := q82 (i:=3) (j:=2) (dvd_refl (q^3)) h3
  have h13' := q82 (i:=4) (j:=1) (dvd_refl (q^4)) (by simpa only [pow_one] using h13)
  have hsum : q^5∣∑k∈Ico 1 p,(q118 p k:q71 p) := by
    unfold H at h3'
    rw [hsmall] at h3' h13'
    simp only [sum_sub_distrib,←mul_sum] at herr
    convert dvd_add (dvd_add herr h3') h13' using 1 <;> ring
  have hlocal : q^5∣((a p-a 1:ℤ):q71 p) := by
    have h1 : a 1=1 := by simp [a]
    rw [h1,q117 hp.pos]
    push_cast
    simpa only [add_sub_cancel_left] using hsum
  obtain ⟨u,hu⟩ := hlocal
  apply q52 u.property
  have he := congrArg (fun x:q71 p=>(x:ℚ)) hu
  dsimp [q] at he
  push_cast at he ⊢
  exact he
end A361714


open Finset
namespace A361714

lemma q131 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R)
    (hodd : ∀ k ∈ Ico 1 p, f (p-k) = -f k)
    (hzero : ∑ k ∈ Ico 1 p, f k = 0) {k : ℕ} (hk : k ∈ Ico 1 p) :
    ∑ j ∈ Ico 1 (p-k), f j = (∑ j ∈ Ico 1 k, f j)+f k := by
  have hlo := (mem_Ico.mp hk).1
  have hhi := (mem_Ico.mp hk).2
  have hr := sum_Ico_reflect f (k+1) (m:=p) (n:=p) (by omega)
  simp only [Nat.add_sub_cancel_left, show p+1-(k+1)=p-k by omega] at hr
  have hl : (∑ j ∈ Ico (k+1) p, f (p-j)) = -(∑ j ∈ Ico (k+1) p, f j) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    apply hodd
    exact mem_Ico.mpr ⟨by have := (mem_Ico.mp hj).1; omega, (mem_Ico.mp hj).2⟩
  rw [hl] at hr
  have hs := sum_Ico_consecutive f (show 1≤k+1 by omega) (show k+1≤p by omega)
  rw [sum_Ico_succ_top hlo, hzero] at hs
  linear_combination -hs-hr

lemma q130 {R : Type*} [CommRing R] (p : ℕ) (f : ℕ → R)
    (hodd : ∀ k ∈ Ico 1 p, f (p-k) = -f k)
    (hzero : ∑ k ∈ Ico 1 p, f k = 0)
    (hfour : ∑ k ∈ Ico 1 p, f k^4 = 0) :
    2*(∑ k ∈ Ico 1 p, f k^3*(∑ j ∈ Ico 1 k, f j)) = 0 := by
  let F (k : ℕ) : R := f k^3*(∑ j ∈ Ico 1 k, f j)
  have hr := sum_Ico_reflect F 1 (m:=p) (n:=p) (by omega)
  simp only [Nat.add_sub_cancel_left, Nat.add_sub_cancel_right] at hr
  have he : (∑ k ∈ Ico 1 p, F (p-k)) =
      -(∑ k ∈ Ico 1 p, F k) - ∑ k ∈ Ico 1 p, f k^4 := by
    rw [← sum_neg_distrib, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    dsimp [F]
    rw [hodd k hk, q131 p f hodd hzero hk]
    ring
  rw [he,hfour] at hr
  dsimp [F] at hr
  linear_combination -hr

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
lemma q111 {K : ℕ} (hK : K ≤ p) : q110 p K = Ico 1 K := by
  apply filter_eq_self.mpr
  intro j hj
  have h := mem_Ico.mp hj
  exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)

lemma q100 {x : q71 p} (hx : (p:q71 p) ∣ x) :
    q98 (p:=p) (r:=1) (by decide) x = 0 := by
  obtain ⟨y,rfl⟩ := hx
  rw [map_mul, map_natCast]
  have hz : (p:ZMod (p^1))=0 := by exact (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  rw [hz,zero_mul]

/-- Prime-level depth-two harmonic sum of q143 four. -/
lemma q47 (hp7 : 7 ≤ p) :
    (p:q71 p) ∣ ∑ k ∈ q110 p p, (safe p k)^3 * H p 1 k := by
  let red := q98 (p:=p) (r:=1) (by decide)
  let f (k : ℕ) := red (safe p k)
  have hzeroP : red (p:q71 p)=0 := by
    dsimp [red]
    rw [map_natCast]
    exact (ZMod.natCast_eq_zero_iff _ _).2 (by simp)
  have hodd : ∀ k ∈ Ico 1 p, f (p-k) = -f k := by
    intro k hk
    have hmem : k ∈ q110 p p := by rwa [q111 (le_refl p)]
    have hh := congrArg red (q102 (p:=p) (dvd_refl p) hmem)
    simp only [map_sub,map_neg,map_mul,hzeroP,zero_mul,neg_zero,sub_eq_zero] at hh
    exact hh
  have hH (m K : ℕ) (hK : K≤p) :
      red (H p m K) = ∑ j ∈ Ico 1 K, f j^m := by
    simp only [H, map_sum,map_pow,q111 hK]
    rfl
  have hzero : ∑ k ∈ Ico 1 p, f k = 0 := by
    have hd := q50 (p:=p) (m:=1) (by decide) (by omega) 1
    simp only [one_mul] at hd
    have hh : red (H p 1 p)=0 := q100 hd
    rw [hH 1 p (le_refl p)] at hh
    simpa only [pow_one] using hh
  have hfour : ∑ k ∈ Ico 1 p, f k^4 = 0 := by
    have hd := q42 (p:=p) hp7 1
    simp only [one_mul] at hd
    simpa only [← hH 4 p (le_refl p)] using q100 hd
  have hc := q130 p f hodd hzero hfour
  apply q25 (by omega : p≠2)
  have hz : red (2*(∑ k ∈ q110 p p, (safe p k)^3 * H p 1 k))=0 := by
    simp only [map_mul,map_ofNat,map_sum,map_pow,q111 (le_refl p)]
    convert hc using 1
    congr 1
    apply sum_congr rfl
    intro k hk
    rw [hH 1 k (mem_Ico.mp hk).2.le]
    simp only [pow_one]
    rfl
  simpa only [pow_one] using q64 (p:=p) (r:=1) (by decide) _ hz
end A361714

namespace A361714

theorem q91 (p:ℕ) (hp:p.Prime) (hp7:7≤p) :
    (p:ℤ)^5 ∣ q85 p-q85 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h := q90 hp7 (q47 hp7)
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  rw [q86 hp.one_le hodd,q86 (by decide : 1≤1) odd_one]
  have he : (2-a p)-(2-a 1)= -(a p-a 1) := by ring
  rw [he]
  exact dvd_neg.mpr h

theorem main_original :
    (∀p:ℕ,p.Prime→7≤p→(p:ℤ)^5∣q85 p-q85 1) ∧
    ∀p r:ℕ,p.Prime→7≤p→2≤r→(p:ℤ)^(3*r+3)∣q85 (p^r)-q85 (p^(r-1)) :=
  ⟨q91,q129⟩

end A361714

theorem ancestor_main : type_of% @OMA.S_oeis_a361714.main := by
  exact A361714.main_original

theorem OMA.solution : OMA.R_oeis_a361714_R1.H1 := ancestor_main.1
