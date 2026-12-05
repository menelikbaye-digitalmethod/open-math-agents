import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2

/-! The power q^16 fails the visit test of Pixelstorm44's PR 91041 for
every prime q at least 53. Use eight geometric layers with ratio q².
If a layer spent none of the visits to 3, 37 or 257, its terminal mass
would be a power of two. The even-layer forest estimate would then force
a Mersenne prime with exponent divisible by three. Eight layers need
at least eight visits, while the visit budgets allow only seven.

The Mersenne estimate and dyadic pinning below come from VestigeClub's
registered PR 49794, using its earlier imported prime-forest bounds.
The conservation identity here derives a forest directly from
the multiplicative visit function in this target. -/
namespace E11EightMod48
namespace ForestMersenneTail

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (geom_bound)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem progression {q b : ℕ} (hq : q.Prime) (hb : Odd b) (hb3 : 3 ≤ b)
    (hsize : 2^b < q) (hm : ∃ e, q+1 = 2^e) :
    ∃ j : ℕ, q+1 = (4*2^b)*4^j := by
  obtain ⟨e,he⟩ := hm
  have h8 : 8 ≤ 2^b := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hb3
  have hbe : b < e := by
    by_contra! h
    have h' := Nat.pow_le_pow_right (by decide : 0 < 2) h
    omega
  have heodd : Odd e := by
    rcases Nat.even_or_odd e with ev | od
    · obtain ⟨k,hk⟩ := ev
      have hz : (2:ZMod 3)^e = 1 := by
        rw [show e=2*k by omega,pow_mul,show (2:ZMod 3)^2=1 by decide,one_pow]
      have hqz : (q:ZMod 3)+1 = (2:ZMod 3)^e := by
        simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
          congrArg (fun n : ℕ => (n : ZMod 3)) he
      have hd : 3 ∣ q := (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination hqz + hz)
      have hq3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    · exact od
  have bb := Nat.odd_iff.mp hb
  have ee := Nat.odd_iff.mp heodd
  let j := (e-b-2)/2
  have hade : e=b+2+2*j := by dsimp [j]; omega
  refine ⟨j,?_⟩
  rw [he,hade,pow_add,pow_add,pow_mul]
  norm_num
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The Graham bound on a set of Mersenne leaves strictly above a binary threshold.
The exponents are odd, so the admissible powers form a progression of ratio four. -/
theorem leaf_bound {b : ℕ} (hb : Odd b) (hb3 : 3 ≤ b) (L : Finset ℕ)
    (leaves : ∀ q ∈ L, q.Prime ∧ 2^b < q ∧ ∃ e, q+1=2^e) :
    (∏ q ∈ L, (((q:ℚ)+1)/(q-1:ℚ))) ≤
      (4*(2:ℚ)^b)/(4*(2:ℚ)^b-3) := by
  classical
  have witnesses : ∀ q ∈ L, ∃ j : ℕ, q+1=(4*2^b)*4^j := fun q hq =>
    progression (leaves q hq).1 hb hb3 (leaves q hq).2.1 (leaves q hq).2.2
  choose! J hJ using witnesses
  let f (j : ℕ) : ℚ := (4*(2:ℚ)^b*4^j)/(4*(2:ℚ)^b*4^j-2)
  have hinj : Set.InjOn J L := by
    intro q hq q' hq' he
    have h := hJ q hq
    rw [he, ←hJ q' hq'] at h
    omega
  calc
    _ = ∏ q ∈ L, f (J q) := by
      apply Finset.prod_congr rfl
      intro q hq
      have he : (q:ℚ)+1=4*2^b*4^(J q) := by exact_mod_cast hJ q hq
      have he' : (q:ℚ)-1=4*2^b*4^(J q)-2 := by linarith
      simp only [f,he,he']
    _ = ∏ j ∈ L.image J, f j := (Finset.prod_image hinj).symm
    _ ≤ _ := by
      have h := geom_bound (v := 4*2^b) (z := 4) (c := 2) (by decide)
        (L.image J).card (L.image J) 0 rfl (by
          have h := Nat.one_le_pow b 2 (by decide)
          simpa using (show 4 ≤ 4*2^b by omega)) (fun _ _ => Nat.zero_le _)
      simpa [f, show (2:ℚ)+1=3 by norm_num] using h

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem required_exceeds (B : ℚ) (hB : 8 ≤ B) (u : ℕ) (hu : 2 ≤ u) :
    4*B/(4*B-3) < (1+1/B)/(1+1/B^u) := by
  have hBpos : 0 < B := by linarith
  have hfirst : 4*B/(4*B-3) < (1+1/B)/(1+1/B^2) := by
    apply (div_lt_div_iff₀ (by linarith) (by positivity)).mpr
    have he : 4*B*(1+1/B^2)=4*B+4/B := by field_simp
    have he' : (1+1/B)*(4*B-3)=4*B+1-3/B := by field_simp; ring
    rw [he,he']
    have hseven : 7/B < 1 := (div_lt_one hBpos).mpr (by linarith)
    simp only [div_eq_mul_inv] at hseven ⊢
    linarith
  apply hfirst.trans_le
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hi := one_div_le_one_div_of_le (by positivity : 0 < B^2)
    (pow_le_pow_right₀ (show 1 ≤ B by linarith) hu)
  linarith

end ForestMersenneTail

namespace ForestMersenneTail

open scoped BigOperators

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- On the even binary layer a component with zero ternary valuation has
a specific terminal Mersenne prime, not just a lower bound on its leaves. -/
theorem forced_even_leaf {b u : ℕ} (hb : Even b) (hb3 : 3≤b) (hu : 2≤u)
    (L : Finset ℕ) (A : ℚ)
    (value : A=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u))
    (leaves : ∀ q∈L, q.Prime ∧ ∃ e : ℕ, q+1=2^e)
    (factor_le : ∀ q∈L, 1+1/(q:ℚ)≤A)
    (graham : A≤∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ))) :
    2^(b+1)-1 ∈ L := by
  by_contra absent
  let B : ℚ := (2:ℚ)^b
  have hB : 8≤B := by
    calc (8:ℚ)=(2:ℚ)^3 := by norm_num
         _ ≤ B := pow_le_pow_right₀ (by norm_num) hb3
  have hpos : 0<B := by linarith
  change A=(1+1/B)/(1+1/B^u) at value
  have hrequired : A<1+1/B := by
    rw [value]
    apply div_lt_self (by positivity)
    have hi : 0<1/B^u := by positivity
    linarith
  have first {q} (hq : q∈L) : 2^b<q := by
    by_contra! small
    have qpos : 0<(q:ℚ) := by exact_mod_cast (leaves q hq).1.pos
    have qle : (q:ℚ)≤B := by dsimp [B]; exact_mod_cast small
    have inv := one_div_le_one_div_of_le qpos qle
    linarith [factor_le q hq]
  have large {q} (hq : q∈L) : 2^(b+1)<q := by
    obtain ⟨e,he⟩ := (leaves q hq).2
    have qb := first hq
    have low : b<e := by
      by_contra! bh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) bh
      omega
    by_contra! limit
    have high : e≤b+1 := by
      by_contra! eh
      have pw := Nat.pow_le_pow_right (by decide : 0<2) (show b+1+1≤e by omega)
      have bp : 0<2^(b+1) := by positivity
      rw [pow_succ] at pw
      omega
    have eq : e=b+1 := by omega
    rw [eq] at he
    exact absent ((show q=2^(b+1)-1 by omega) ▸ hq)
  have bo : Odd (b+1) := by obtain ⟨k,hk⟩:=hb; exact ⟨k,by omega⟩
  have atNext := leaf_bound bo (by omega) L
    (fun q hq => ⟨(leaves q hq).1,large hq,(leaves q hq).2⟩)
  rw [pow_succ] at atNext
  change (∏ q∈L,(((q:ℚ)+1)/(q-1:ℚ)))≤(4*(B*2))/(4*(B*2)-3) at atNext
  have monotone : (4*(B*2))/(4*(B*2)-3)≤4*B/(4*B-3) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  have upper := (graham.trans atNext).trans monotone
  have lower := required_exceeds B hB u hu
  linarith

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le one_add_le_B B_step two_pow_of_no_odd_prime)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem forced_even_forest {b u : ℕ} (hb : Even b) (hb3 : 3 ≤ b) (hu : 2 ≤ u)
    (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2)
    (closed : ∀ p ∈ Q, ∀ q, q.Prime → q ≠ 2 → q ∣ p+1 → q ∈ Q)
    (unique : ∀ q ∈ Q, ∀ p ∈ Q, ∀ r ∈ Q, q ∣ p+1 → q ∣ r+1 → p=r)
    (value : (∏ p ∈ Q, (1+1/(p:ℚ))) = (1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u)) :
    2^(b+1)-1 ∈ Q := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let β (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1:ℚ)
  let L := Q.filter (fun q => g q ∉ Q)
  have positive (p : ℕ) (hp : p ∈ Q) : 0 < p := (hQ p hp).1.pos
  have path := path_bound g β Q.card Q rfl positive
    (fun p hp hc => by
      have h := two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1
      have := (hQ _ hc).1.two_le
      omega)
    (fun p hp r hr hc he => unique (g p) hc p hp r hr (hg p).1 (he ▸ (hg r).1))
    (fun p hp => one_add_le_B (hQ p hp).1.two_le)
    (fun p hp hc => B_step (hQ _ hc).1.two_le
      (two_mul_le (hQ _ hc).1 (hQ _ hc).2 (hQ p hp).1 (hQ p hp).2 (hg p).1))
  have hleaves : ∀ q ∈ L, q.Prime ∧ ∃ e, q+1=2^e := by
    intro q hq
    obtain ⟨hQq,hgq⟩ := Finset.mem_filter.mp hq
    have hg1 : g q=1 := by
      by_contra hn
      obtain ⟨hprime,hodd,_⟩ := (hg q).2.2.1 hn
      exact hgq (closed q hQq (g q) hprime hodd (hg q).1)
    refine ⟨(hQ _ hQq).1, two_pow_of_no_odd_prime ?_⟩
    intro c hc hc2 hcd
    exact Finset.notMem_empty c ((hg q).2.1 hg1 c hc hc2 hcd)
  apply (show L ⊆ Q from Finset.filter_subset _ _)
  apply forced_even_leaf hb hb3 hu L _ value hleaves _ path
  intro q hq
  have hQq := (Finset.mem_filter.mp hq).1
  have hp : ({q} : Finset ℕ) ⊆ Q := by simpa using hQq
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := fun i : ℕ => 1+1/(i:ℚ)) hp
    (fun i _ => by positivity) (fun i _ _ => by
      have h : 0 ≤ 1/(i:ℚ) := by positivity
      linarith)
  simpa using h


set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- When three divides the candidate Mersenne exponent, the exceptional
terminal is composite. -/
theorem exceptional_composite {b : ℕ} (hb : 3≤b) (hd : 3∣b+1) :
    ¬Nat.Prime (2^(b+1)-1) := by
  intro pr
  obtain ⟨k,hk⟩ := hd
  have hpow : (2:ZMod 7)^(b+1)=1 := by
    rw [hk,pow_mul,show (2:ZMod 7)^3=1 by decide,one_pow]
  have pos : 1≤(2:ℕ)^(b+1) := Nat.one_le_pow _ _ (by decide)
  have hz : ((2^(b+1)-1 : ℕ) : ZMod 7)=0 := by
    rw [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,hpow,sub_self]
  have div := (ZMod.natCast_eq_zero_iff _ 7).mp hz
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) pr).mp div
  have big : (2:ℕ)^4 ≤ 2^(b+1) := Nat.pow_le_pow_right (by decide) (by omega)
  norm_num at big
  omega

end ForestMersenneTail

namespace EvenLayer

open Finset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The quotient lies strictly between two consecutive dyadic thresholds.
This pins down the binary valuation in a component with no ternary charge. -/
theorem dyadic_exponent {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    t=b*(u-1) := by
  let d := b*(u-1)
  let B := (2:ℕ)^b
  let Y := (2:ℕ)^d
  have split : b*u=b+d := by
    dsimp [d]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ,Nat.add_comm]
  have geom : C*(B+1)=B*Y+1 := by
    simpa only [split,pow_add,B,Y] using shape
  have ypos : 1<Y := by
    have dp : 1≤d := Nat.mul_pos (by omega) (by omega)
    exact Nat.pow_le_pow_right (by decide : 0<2) dp
  have bpos : 1≤B := Nat.one_le_pow b 2 (by decide)
  have below : C<Y := by
    by_contra! hy
    have mult := Nat.mul_le_mul_right (B+1) hy
    nlinarith only [geom,mult,ypos]
  have above : Y<2*C := by
    by_contra! hc
    have mult := Nat.mul_le_mul_right (B+1) hc
    have m := Nat.mul_le_mul_right Y bpos
    nlinarith only [geom,mult,m]
  change t=d
  rcases lt_trichotomy t d with h | e | h
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show t+1≤d by omega)
    rw [pow_succ] at shift
    change 2^t*2≤Y at shift
    omega
  · exact e
  · have shift := Nat.pow_le_pow_right (by decide : 0<2) (show d+1≤t by omega)
    rw [pow_succ] at shift
    change Y*2≤2^t at shift
    omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_value {b u C t : ℕ} (hb : 1≤b) (hu : 2≤u)
    (shape : C*(2^b+1)=2^(b*u)+1) (low : C≤2^t) (high : 2^t≤2*C) :
    (2:ℚ)^t/(C:ℚ)=(1+1/(2:ℚ)^b)/(1+1/((2:ℚ)^b)^u) := by
  rw [dyadic_exponent hb hu shape low high]
  let B := (2:ℚ)^b
  let Y := (2:ℚ)^(b*(u-1))
  have bp : 0<B := by dsimp [B]; positivity
  have cp : 0<(C:ℚ) := by
    have hn : C≠0 := by rintro rfl; simp at shape
    exact_mod_cast Nat.pos_of_ne_zero hn
  have split : b*(u-1)+b=b*u := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show u≠0 by omega)
    rw [hk,Nat.succ_sub_one,Nat.mul_succ]
  have YB : Y*B=B^u := by
    rw [show Y*B=(2:ℚ)^(b*(u-1)+b) by rw [pow_add],split,pow_mul]
  have cs : (C:ℚ)*(B+1)=B^u+1 := by
    dsimp [B]
    rw [←pow_mul]
    exact_mod_cast shape
  change Y/(C:ℚ)=(1+1/B)/(1+1/B^u)
  have bu : 0<B^u := pow_pos bp _
  have bu1 : 0<B^u+1 := by positivity
  rw [show 1+1/B=(B+1)/B by field_simp,show 1+1/B^u=(B^u+1)/B^u by field_simp]
  have eq : Y*B*(B^u+1)=(C:ℚ)*(B+1)*B^u := by rw [YB,cs]; ring
  field_simp
  linear_combination eq

end EvenLayer

end E11EightMod48

/-! Multiplicative visit counts in Pixelstorm44's reduction, PR 91041.
For a finite bound containing the prime factors of a component, the
nonterminal visits telescope into its exact product of successor ratios. -/
namespace OMA.ElevenTowerMass
open Finset

abbrev stops : Finset ℕ := {2,3,37,257}
abbrev MulLaw (v : ℕ → ℕ → ℕ) := ∀r x y, x ≠ 0 → y ≠ 0 → v r (x*y)=v r x+v r y
abbrev StopLaw (v : ℕ → ℕ → ℕ) := ∀r p, p∈stops → v r p=if r=p then 1 else 0
abbrev StepLaw (v : ℕ → ℕ → ℕ) := ∀r p : ℕ, p.Prime → p∉stops →
  v r p=v r (p+1)+(if r=p then 1 else 0)
def ordinary (N : ℕ) := (range (N+1)).filter (fun r : ℕ => r.Prime ∧ r∉stops)
def weight (v : ℕ → ℕ → ℕ) (I : Finset ℕ) (f : ℕ → ℕ) (x : ℕ) :=
  ∏ r∈I,(f r)^(v r x)
abbrev mass (v : ℕ → ℕ → ℕ) := weight v stops id

theorem mass_formula (v : ℕ → ℕ → ℕ) (x : ℕ) :
    mass v x=2^(v 2 x)*3^(v 3 x)*37^(v 37 x)*257^(v 257 x) := by
  simp [mass,weight,stops]; ring

private theorem weight_mul {v} (vm : MulLaw v) (I : Finset ℕ) (f : ℕ → ℕ)
    {x y : ℕ} (hx : x≠0) (hy : y≠0) :
    weight v I f (x*y)=weight v I f x*weight v I f y := by
  simp only [weight,vm _ _ _ hx hy,pow_add,Finset.prod_mul_distrib]

private theorem weight_one {v} (vm : MulLaw v) (I : Finset ℕ) (f : ℕ → ℕ) :
    weight v I f 1=1 := by
  have zero (r : ℕ) : v r 1=0 := by
    have h:=vm r 1 1 (by decide) (by decide)
    simp only [one_mul] at h
    omega
  simp [weight,zero]

private theorem weight_stop {v} (vt : StopLaw v) (I : Finset ℕ) (f : ℕ → ℕ)
    {p : ℕ} (hp : p∈stops) : weight v I f p=if p∈I then f p else 1 := by
  classical
  by_cases h : p∈I <;> simp [weight,fun r=>vt r p hp,apply_ite,h]

private theorem weight_step {v} (vs : StepLaw v) (I : Finset ℕ) (f : ℕ → ℕ)
    {p : ℕ} (hp : p.Prime) (hn : p∉stops) :
    weight v I f p=weight v I f (p+1)*(if p∈I then f p else 1) := by
  classical
  simp only [weight,fun r=>vs r p hp hn,pow_add,Finset.prod_mul_distrib]
  by_cases h : p∈I <;> simp [apply_ite,h]

private abbrev Conserves (v : ℕ → ℕ → ℕ) (I : Finset ℕ) (x : ℕ) :=
  mass v x * weight v I id x=x * weight v I (·+1) x

private theorem lift_mass {v} (vm : MulLaw v) {I : Finset ℕ} {x : ℕ} (hx : x≠0)
    (primes : ∀p, p.Prime → p∣x → Conserves v I p) : Conserves v I x := by
  induction x using Nat.recOnMul with
  | zero => contradiction
  | one => simp only [Conserves,mass,weight_one vm,one_mul]
  | prime p hp => exact primes p hp dvd_rfl
  | mul a b ia ib =>
    have za:=left_ne_zero_of_mul hx
    have zb:=right_ne_zero_of_mul hx
    have ha:=ia za (fun p hp hd=>primes p hp (hd.mul_right b))
    have hb:=ib zb (fun p hp hd=>primes p hp (hd.mul_left a))
    dsimp only [Conserves,mass] at ha hb ⊢
    simp only [weight_mul vm _ _ za zb]
    calc _ = (weight v stops id a * weight v I id a)*(weight v stops id b * weight v I id b) := by ring
         _ = _ := by rw [ha,hb]; ring

theorem conserve {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    (N x : ℕ) (hx : x≠0) (bound : ∀p, p.Prime → p∣x → p≤N) :
    mass v x * weight v (ordinary N) id x=x * weight v (ordinary N) (·+1) x := by
  let I:=ordinary N
  apply lift_mass vm hx
  suffices all : ∀p, p.Prime → p≤N → Conserves v I p by
    exact fun p hp hd=>all p hp (bound p hp hd)
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro pp lim
    by_cases stop : p∈stops
    · have off : p∉I := fun h=>(mem_filter.mp h).2.2 stop
      simp only [Conserves,mass,weight_stop vt _ _ stop,if_pos stop,if_neg off,id_eq,mul_one]
    · have inI : p∈I := mem_filter.mpr ⟨mem_range.mpr (by omega),pp,stop⟩
      have p2 : p≠2 := by rintro rfl; exact stop (by decide)
      have odd:=pp.eq_two_or_odd.resolve_left p2
      have decomp : p+1=2*((p+1)/2) := by omega
      have two:=pp.two_le
      have next : Conserves v I (p+1) := by
        apply lift_mass vm (Nat.succ_ne_zero _)
        intro r rp hit
        change r∣p+1 at hit
        rw [decomp] at hit
        have little : r<p := by
          rcases rp.dvd_mul.mp hit with divides|divides
          · have := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp divides
            omega
          · have := Nat.le_of_dvd (show 0<(p+1)/2 by omega) divides
            omega
        exact ih r little rp (little.le.trans lim)
      dsimp only [Conserves,mass] at next ⊢
      rw [weight_step vs _ _ pp stop,weight_step vs I id pp stop,weight_step vs I (·+1) pp stop]
      simp only [if_neg stop,if_pos inI,id_eq,mul_one]
      calc _ = p*(weight v stops id (p+1)*weight v I id (p+1)) := by ring
           _ = _ := by rw [next]; ring

theorem mass_ge {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {x : ℕ} (hx : x≠0) : x ≤ mass v x := by
  let I:=ordinary x
  have eq:=conserve vm vt vs x x hx (fun _ _ hd=>Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd)
  have comp : weight v I id x≤weight v I (·+1) x :=
    Finset.prod_le_prod' (fun r _=>Nat.pow_le_pow_left (Nat.le_succ r) _)
  have pos : 0<weight v I id x :=
    Finset.prod_pos (fun r hr=>pow_pos (mem_filter.mp hr).2.1.pos _)
  apply Nat.le_of_mul_le_mul_right _ pos
  exact (Nat.mul_le_mul_left x comp).trans eq.symm.le

theorem mass_part {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {x X : ℕ} (hz : X≠0) (dv : x∣X) (high : mass v X≤2*X) : mass v x≤2*x := by
  obtain ⟨y,rfl⟩:=dv
  have z:=right_ne_zero_of_mul hz
  have m:=mass_ge vm vt vs z
  change weight v stops id (x*y)≤2*(x*y) at high
  rw [weight_mul vm _ _ (left_ne_zero_of_mul hz) z,←mul_assoc] at high
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ m).trans high) (Nat.pos_of_ne_zero z)

end OMA.ElevenTowerMass

/-! A geometric layer with no visit to 3, 37 or 257 would force a
Mersenne prime with exponent divisible by three. The Mersenne bound and
the exact dyadic value are the component estimates of PR 49794. -/
namespace OMA.ElevenTowerMass
open Finset E11EightMod48

private theorem incoming {C t : ℕ} {Q : Finset ℕ} (nz : C≠0)
    (pr : ∀p∈Q,p.Prime) (eq : 2^t*(∏p∈Q,p)=C*(∏p∈Q,(p+1)))
    {r : ℕ} (rp : r.Prime) (r2 : r≠2) :
    (∑p∈Q,(p+1).factorization r) ≤ if r∈Q then 1 else 0 := by
  have factor : (∏p∈Q,p).factorization r=if r∈Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp=>(pr p hp).ne_zero)]
    calc _ = ∑p∈Q, if p=r then 1 else 0 := by
                apply sum_congr rfl
                intro p hp
                simp [(pr p hp).factorization,Finsupp.single_apply,eq_comm]
         _ = _ := by simp
  have h:=congrArg (fun x : ℕ=>x.factorization r) eq
  have off : ¬r∣2^t := fun d=>r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow d))
  rw [Nat.factorization_mul (by positivity) (prod_ne_zero_iff.mpr (fun p h=>(pr p h).ne_zero)),
      Nat.factorization_mul nz (prod_ne_zero_iff.mpr (fun p _=>Nat.succ_ne_zero p)),
      Finsupp.add_apply,Finsupp.add_apply,factor,Nat.factorization_eq_zero_of_not_dvd off,
      Nat.factorization_prod_apply (fun p _=>Nat.succ_ne_zero p)] at h
  simp only [zero_add] at h
  change (if r∈Q then 1 else 0) = C.factorization r + (∑p∈Q,(p+1).factorization r) at h
  rw [h]; omega

theorem charged {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {b u C : ℕ} (even : Even b) (large : 3 ≤ b) (mult : 2 ≤ u) (three : 3∣b+1)
    (geom : C*(2^b+1)=2^(b*u)+1) (nz : C≠0)
    (budget : ∀r, r≠2 → r≠3 → v r C ≤ 1) (upper : mass v C ≤ 2*C) :
    1 ≤ v 3 C+v 37 C+v 257 C := by
  classical
  by_contra! zero
  have z3 : v 3 C=0 := by omega
  have z37 : v 37 C=0 := by omega
  have z257 : v 257 C=0 := by omega
  let I:=ordinary C
  let Q:=I.filter (fun p=>v p C=1)
  have cap {p} (h : p∈I) : v p C ≤ 1 := by
    have exclude:=(mem_filter.mp h).2.2
    exact budget p (fun e=>exclude (e ▸ (by decide : 2∈stops)))
      (fun e=>exclude (e ▸ (by decide : 3∈stops)))
  have compress (f : ℕ → ℕ) : weight v I f C=∏p∈Q,f p := by
    rw [show Q=I.filter (fun p=>v p C=1) by rfl,Finset.prod_filter]
    apply prod_congr rfl
    intro p hp
    by_cases one : v p C=1
    · simp [one]
    · have z : v p C=0 := by have := cap hp; omega
      simp [z]
  have mem {p} (h : p∈Q) : p∈I := (mem_filter.mp h).1
  have pr (p : ℕ) (h : p∈Q) : p.Prime := (mem_filter.mp (mem h)).2.1
  have off (p : ℕ) (h : p∈Q) : p≠2 := by
    rintro rfl
    exact (mem_filter.mp (mem h)).2.2 (by decide)
  have only : mass v C=2^(v 2 C) := by rw [mass_formula,z3,z37,z257]; simp
  have low:=mass_ge vm vt vs nz
  rw [only] at upper low
  have eq:=conserve vm vt vs C C nz (fun p _ d=>Nat.le_of_dvd (Nat.pos_of_ne_zero nz) d)
  change mass v C*weight v I id C=C*weight v I (·+1) C at eq
  rw [only,compress,compress] at eq
  change 2^(v 2 C)*(∏p∈Q,p)=C*(∏p∈Q,(p+1)) at eq
  have forest := ForestMersenneTail.forced_even_forest even large mult Q (fun p h=>⟨pr p h,off p h⟩)
  have leaf : 2^(b+1)-1∈Q := by
    apply forest
    · intro p hp r rp r2 hit
      have pos:=rp.factorization_pos_of_dvd (Nat.succ_ne_zero p) hit
      change 0 < (p+1).factorization r at pos
      have localBound:=single_le_sum (f:=fun p : ℕ=>(p+1).factorization r) (fun _ _=>Nat.zero_le _) hp
      have total:=incoming nz pr eq rp r2
      by_contra missing
      rw [if_neg missing] at total
      omega
    · intro r hr p hp s hs one two
      by_contra distinct
      have total:=incoming nz pr eq (pr r hr) (off r hr)
      rw [if_pos hr,←add_sum_erase Q (fun k : ℕ=>(k+1).factorization r) hp] at total
      have ps:=(pr r hr).factorization_pos_of_dvd (Nat.succ_ne_zero p) one
      have ss:=(pr r hr).factorization_pos_of_dvd (Nat.succ_ne_zero s) two
      change 0 < (p+1).factorization r at ps
      change 0 < (s+1).factorization r at ss
      have localBound:=single_le_sum (f:=fun k : ℕ=>(k+1).factorization r) (fun _ _=>Nat.zero_le _)
        (mem_erase.mpr ⟨Ne.symm distinct,hs⟩ : s∈Q.erase p)
      omega
    · rw [←EvenLayer.dyadic_value (by omega : 1≤b) mult geom low upper]
      have pc : 0<(C:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero nz
      have pp : 0<(∏p∈Q,(p:ℚ)) :=
        prod_pos (fun p h=>by exact_mod_cast (pr p h).pos)
      have ec : (2:ℚ)^(v 2 C)*(∏p∈Q,(p:ℚ))=(C:ℚ)*(∏p∈Q,((p:ℚ)+1)) := by
        simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_prod,Nat.cast_add,Nat.cast_one]
          using congrArg (fun n : ℕ=>(n:ℚ)) eq
      calc (∏p∈Q,(1+1/(p:ℚ))) = ∏p∈Q,(((p:ℚ)+1)/p) := by
              apply prod_congr rfl
              intro p h
              rw [add_div,div_self (by exact_mod_cast (pr p h).ne_zero)]
           _ = _ := by
              rw [prod_div_distrib]
              apply (div_eq_div_iff pp.ne' pc.ne').mpr
              linarith only [ec]
  exact ForestMersenneTail.exceptional_composite large three (pr _ leaf)

end OMA.ElevenTowerMass

/-! At index q^16, the eight successive q² layers each spend an odd
terminal visit. Their starting binary exponents are all 2 modulo 3.
The available budgets at 3, 37 and 257 sum to seven. -/
namespace OMA.ElevenTowerMass

private theorem bounded_tower {v} (vm : MulLaw v) (vt : StopLaw v) (vs : StepLaw v)
    {q : ℕ} (pr : q.Prime) (big : 53 ≤ q)
    (budget : ∀r, r≠2 → r≠3 → v r (256^(q^16)+1) ≤ 1)
    (three : v 3 (256^(q^16)+1) ≤ 5)
    (upper : mass v (256^(q^16)+1) ≤ 2*(256^(q^16)+1)) : False := by
  let B (i : ℕ) := 8*(q^2)^i
  let X (i : ℕ) := 2^(B i)+1
  have xpositive (i : ℕ) : 0<X i := by dsimp [X]; positivity
  have endval : X 8=256^(q^16)+1 := by
    dsimp [X,B]
    have ex : (q^2)^8=q^16 := (pow_mul q 2 8).symm
    rw [ex,pow_mul (2:ℕ) 8 (q^16),show (2:ℕ)^8=256 by decide]
  rw [←endval] at three upper budget
  have odd := pr.odd_of_ne_two (by omega)
  have oddSq : Odd (q^2) := odd.pow
  have mult : 2≤q^2 := by nlinarith
  have nxt (i : ℕ) : B (i+1)=B i*q^2 := by dsimp [B]; rw [pow_succ,←Nat.mul_assoc]
  have step (i : ℕ) : X i ∣ X (i+1) := by
    change 2^(B i)+1∣2^(B (i+1))+1
    rw [nxt,pow_mul (2:ℕ) (B i) (q^2)]
    simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2^(B i) : ℕ) 1 oddSq
  have nested {i j : ℕ} (h : i≤j) : X i∣X j := by
    induction h with
    | refl => exact dvd_rfl
    | step _ h => exact h.trans (step _)
  have qnz : q%3≠0 := by
    intro h
    have e:=(Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have sq : q^2%3=1 := by
    have h : q%3=1 ∨ q%3=2 := by omega
    rw [pow_two,Nat.mul_mod]
    rcases h with h|h <;> rw [h] <;> decide
  have pow3 (i : ℕ) : (q^2)^i%3=1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih,sq]
  have spend (i : ℕ) (hi : i<8) :
      v 3 (X i)+v 37 (X i)+v 257 (X i)+1 ≤ v 3 (X (i+1))+v 37 (X (i+1))+v 257 (X (i+1)) := by
    obtain ⟨C,split⟩:=step i
    have nz : C≠0 := right_ne_zero_of_mul (split ▸ (xpositive (i+1)).ne')
    have dv : C∣X 8 := (show C∣X (i+1) by rw [split]; exact dvd_mul_left _ _).trans (nested (by omega))
    have bound (r : ℕ) (r2 : r≠2) (r3 : r≠3) : v r C ≤ 1 := by
      obtain ⟨D,hd⟩:=dv
      have dz : D≠0 := right_ne_zero_of_mul (hd ▸ (xpositive 8).ne')
      have cap:=budget r r2 r3
      rw [hd,vm _ _ _ nz dz] at cap
      omega
    have geom : C*(2^(B i)+1)=2^(B i*(q^2))+1 := by
      change C*X i=_
      rw [Nat.mul_comm,←split,←nxt]
    have mul3 : 3∣B i+1 := by
      apply Nat.dvd_of_mod_eq_zero
      dsimp [B]
      rw [Nat.add_mod,Nat.mul_mod,pow3 i]
    have isEven : Even (B i) := ⟨4*(q^2)^i,by dsimp [B]; ring⟩
    have highB : 3 ≤ B i := by
      have h : 0<(q^2)^i := pow_pos (by positivity) _
      dsimp [B]; omega
    have spent := charged vm vt vs isEven highB mult mul3 geom nz bound
      (mass_part vm vt vs (xpositive 8).ne' dv upper)
    rw [split,vm 3 _ _ (xpositive i).ne' nz,vm 37 _ _ (xpositive i).ne' nz,
        vm 257 _ _ (xpositive i).ne' nz]
    omega
  have count (i : ℕ) (hi : i≤8) : i ≤ v 3 (X i)+v 37 (X i)+v 257 (X i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := spend i (by omega)
      omega
  have eight := count 8 (by decide)
  have one := budget 37 (by decide) (by decide)
  have two := budget 257 (by decide) (by decide)
  omega

theorem tower_step :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2.H2 := by
  intro v vm vt vs
  dsimp only
  intro q pr big _ _ _
  refine ⟨16,?_⟩
  rintro ⟨bounds,narrow⟩
  apply bounded_tower vm vt vs pr big
  · intro r r2 r3
    have h:=bounds r r2
    rw [if_neg r3] at h
    split at h <;> omega
  · simpa using bounds 3 (by decide)
  · rw [←mass_formula] at narrow
    change 2097152 * mass v (256^(q^16)+1) < 2310687 * (256^(q^16)+1) at narrow
    omega

end OMA.ElevenTowerMass

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R2.H2 := OMA.ElevenTowerMass.tower_step
