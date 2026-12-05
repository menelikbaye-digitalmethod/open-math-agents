import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
# Branching Fermat divisors and pairs of Mersenne primes

Let t be the exponent of 2 in a. For a counted prime divisor q of the Fermat
number F_t, the squarefree half (q+1)/2 contains at least two odd primes.
When all of them are Mersenne primes, their two smallest exponents e<f are
determined by q. They satisfy v₂(q-1)=e+1 and v₂(q-1+2^(e+1))=f+1.
The quadratic character of 2 also gives e≥t+1. Distinct roots have distinct
first exponents because their children have a unique supplier.

Otherwise follow two different children, including a non-Mersenne one,
through odd prime divisors of successive shifts. Strict descent guarantees
termination. The unitary divisor identity gives a unique predecessor and
rules out predecessors of roots. After charging at most
∑_{p|c}(v_p(c)+1) roots to the fixed core, the two paths end in distinct
Mersenne primes. The resulting pairs are disjoint across all remaining
roots. If m roots supply such pairs, then (2m)(2m+1) ≤ 2·2^t. The bound
uses the product of the Fermat divisors and is independent of the odd part
of a.

The two sufficient uniform estimates now involve only ordinary Fermat and
Mersenne arithmetic. The earlier two-level computation by @sn31122 uses
the odd-prime demand budget. The rooted-tree arguments in the project's
Mersenne-sink reductions motivate the full descent. The elementary
triangular sum estimate follows the merged R2.H2.R1.H3.R1.H1.R2.H2.R1
reduction. Credit for the earlier contributions remains with their authors.
-/

-- Credit: @davidiach
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H2_R2

section
open Finset

theorem leaf_cast {b k : ℕ} (bk : b ≤ k) :
    ((2^k-1:ℕ):ZMod (2^b)) = -1 := by
  rw [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1 ≤ (2:ℕ)^k),Nat.cast_one]
  have hz := (ZMod.natCast_eq_zero_iff (2^k) (2^b)).mpr (Nat.pow_dvd_pow 2 bk)
  rw [hz, zero_sub]

theorem all_negative {J : Finset ℕ} {b : ℕ} (jb : ∀ j∈J, b≤j) :
    ((∏ j∈J, (2^j-1:ℕ) : ℕ):ZMod (2^b)) = (-1)^J.card := by
  rw [Nat.cast_prod]
  calc (∏ j∈J, ((2^j-1:ℕ):ZMod (2^b))) = ∏ _j∈J, (-1:ZMod (2^b)) := prod_congr rfl (fun j h => leaf_cast (jb j h))
    _ = _ := prod_const _

theorem even_arity {J : Finset ℕ} {q h : ℕ} (jb : ∀ j∈J, 2≤j)
    (fac : h=∏j∈J,(2^j-1)) (qh : q+1=2*h) (q8 : q%8=1) : Even J.card := by
  have h4 : h%4=1 := by omega
  have mod := all_negative jb
  rw [←fac] at mod
  have eq : (h:ZMod (2^2))=1 := (ZMod.natCast_eq_natCast_iff h 1 4).mpr (by exact h4)
  rw [eq] at mod
  rcases Nat.even_or_odd J.card with even | odd
  · exact even
  · rw [odd.neg_one_pow] at mod
    exact False.elim ((by decide : (1:ZMod 4) ≠ -1) mod)

theorem exact_power {x k : ℕ} (val : (x:ZMod (2^(k+1))) = ((2^k:ℕ):ZMod (2^(k+1)))) :
    x.factorization 2=k := by
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp val
  have hx : x % 2^(k+1) = 2^k := by
    have p : 0<(2:ℕ)^k := by positivity
    simpa [Nat.ModEq,pow_succ,Nat.mod_eq_of_lt (show (2:ℕ)^k<2^k*2 by omega)] using hm
  have h2 : 2^k∣x := (Nat.dvd_mod_iff (Nat.pow_dvd_pow 2 (by omega : k≤k+1))).mp (by rw [hx])
  have hn : ¬2^(k+1)∣x := by rw [Nat.dvd_iff_mod_eq_zero,hx]; positivity
  have nz : x≠0 := fun zero => hn (zero ▸ dvd_zero _)
  have low := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two nz).mp h2
  have high : ¬ k+1 ≤ x.factorization 2 := fun h => hn ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two nz).mpr h)
  omega

theorem recover {h q k : ℕ} (qh : q+1=2*h) (_qpos : 1 ≤ q)
    (hv : h+2^k ≡ 1 [MOD 2^(k+1)]) : (q-1).factorization 2=k+1 := by
  have hv2 := hv.mul_left' 2
  change 2*(h+2^k) ≡ 2*1 [MOD 2*2^(k+1)] at hv2
  apply exact_power
  have heq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hv2
  rw [←pow_succ' (2:ℕ) (k+1)] at heq
  have qq : q-1+2=2*h := by omega
  have res := congrArg (fun j : ℕ => (j:ZMod (2^(k+1+1)))) qq
  push_cast at res heq ⊢
  have zero : (2:ZMod (2^(k+1+1)))^(k+1+1)=0 := by
    exact_mod_cast ZMod.natCast_self (2^(k+1+1))
  linear_combination res + heq - zero

theorem first_digit {J : Finset ℕ} {q h e : ℕ} (he : e∈J) (hm : ∀ j∈J, e≤j)
    (jb : ∀ j∈J, 2≤j) (fac : h=∏j∈J,(2^j-1)) (qh : q+1=2*h) (q8 : q%8=1) :
    (q-1).factorization 2=e+1 := by
  have ev := even_arity jb fac qh q8
  have deg : Odd (J.erase e).card := by
    rw [card_erase_of_mem he]
    have pos := card_pos.mpr ⟨e,he⟩
    obtain ⟨b,hb⟩ := ev
    exact ⟨b-1,by omega⟩
  have cast := all_negative (b:=e+1) (J:=J.erase e) (fun j hj => by
    obtain ⟨hne,hmem⟩ := mem_erase.mp hj
    have := hm j hmem
    omega)
  rw [deg.neg_one_pow] at cast
  have eqh : (h:ZMod (2^(e+1))) = 1-2^e := by
    rw [fac,←mul_prod_erase _ _ he,Nat.cast_mul,cast,Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1≤(2:ℕ)^e)]
    push_cast; ring
  have hv : h+2^e ≡ 1 [MOD 2^(e+1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast; rw [eqh]; ring
  exact recover qh (by omega) hv

theorem second_digit {J : Finset ℕ} {q h e f : ℕ} (he : e∈J) (hf : f∈J) (ef : e<f)
    (second : ∀ j∈J, j≠e → f≤j) (jb : ∀ j∈J, 2≤j)
    (fac : h=∏j∈J,(2^j-1)) (qh : q+1=2*h) (q8 : q%8=1) :
    (q-1+2^(e+1)).factorization 2=f+1 := by
  have ev := even_arity jb fac qh q8
  have fm : f∈J.erase e := mem_erase.mpr ⟨by omega,hf⟩
  have pos := card_pos.mpr ⟨f,fm⟩
  rw [card_erase_of_mem he] at pos
  have deg : Even ((J.erase e).erase f).card := by
    rw [card_erase_of_mem fm,card_erase_of_mem he]
    obtain ⟨b,hb⟩ := ev
    exact ⟨b-1,by omega⟩
  have cast := all_negative (b:=f+1) (J:=(J.erase e).erase f) (fun j hj => by
    obtain ⟨jne,jm⟩ := mem_erase.mp hj
    obtain ⟨j0,jj⟩ := mem_erase.mp jm
    have := second j jj j0
    omega)
  rw [deg.neg_one_pow] at cast
  have zmod : (2:ZMod (2^(f+1)))^(e+f)=0 := by
    have h : 2^(f+1) ∣ (2:ℕ)^(e+f) := Nat.pow_dvd_pow 2 (by have := jb e he; omega)
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hneg : h+2^e+2^f ≡ 1 [MOD 2^(f+1)] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [fac,←mul_prod_erase _ _ he,←mul_prod_erase _ _ fm]
    push_cast [Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1≤(2:ℕ)^e), Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) : 1≤(2:ℕ)^f)] at cast ⊢
    rw [cast]
    linear_combination zmod
  have qpos : 1 ≤ q := by omega
  have assocSub : q+2^(e+1)-1=q-1+2^(e+1) := by rw [Nat.add_comm q, Nat.add_sub_assoc qpos, Nat.add_comm]
  have main := recover (h:=h+2^e) (q:=q+2^(e+1)) (k:=f)
    (by rw [pow_succ]; omega) (qpos.trans (Nat.le_add_right ..)) hneg
  simpa only [assocSub] using main
end

section
open Finset
open Relation

theorem root_unique {α : Type*} {E : α → α → Prop}
    (uniq : ∀ {a b y}, E a y → E b y → a=b) {r s y : α}
    (nr : ∀ x, ¬E x r) (ns : ∀ x, ¬E x s) (pr : ReflTransGen E r y) (ps : ReflTransGen E s y) : r=s := by
  induction pr with
  | refl =>
    cases ps with
    | refl => rfl
    | tail _ edge => exact False.elim (nr _ edge)
  | tail h edge ih =>
    cases ps with
    | refl => exact False.elim (ns _ edge)
    | tail path step =>
      have eqn := uniq edge step
      subst eqn
      exact ih path

theorem first_reaches {E : ℕ→ℕ→Prop} {U : Finset ℕ} (P : ℕ→Prop)
    (go : ∀ z∈U, P z ∨ ∃ x∈U, E z x ∧ x<z) (z : ℕ) (hz : z∈U) :
    ∃ x∈U, ReflTransGen E z x ∧ x≤z ∧ P x := by
  induction z using Nat.strong_induction_on with
  | h z ih =>
    rcases go z hz with yes | ⟨w,hw,edge,lt⟩
    · exact ⟨z,hz,.refl,le_rfl,yes⟩
    · obtain ⟨x,hx,path,le,yes⟩ := ih w lt hw
      exact ⟨x,hx,path.head edge,le.trans lt.le,yes⟩

theorem intersect_descendants {E : ℕ→ℕ→Prop} {R : Finset ℕ}
    (uniq : ∀ {a b y}, E a y → E b y → a=b)
    {r s u v x : ℕ} (rm : r∈R) (sm : s∈R) (eu : E r u) (ev : E s v)
    (pu : ReflTransGen (fun i j => i∉R ∧ E i j) u x)
    (pv : ReflTransGen (fun i j => i∉R ∧ E i j) v x) : r=s ∧ u=v := by
  have nr (j) : ¬ (j∉R ∧ E j u) := fun edge => edge.1 (uniq edge.2 eu ▸ rm)
  have ns (j) : ¬ (j∉R ∧ E j v) := fun edge => edge.1 (uniq edge.2 ev ▸ sm)
  have uv := root_unique (fun ha hb => uniq ha.2 hb.2) nr ns pu pv
  subst v
  exact ⟨uniq eu ev,rfl⟩
end

section
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1 OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1

theorem leaf_prime {p : ℕ} (pp : p.Prime) (leaf : ordCompl[2] (1+p)=1) :
    let k := (1+p).factorization 2
    k.Prime ∧ 2≤k ∧ 2^k-1=p := by
  intro k
  have h := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
  rw [leaf,mul_one] at h
  change 2^k=1+p at h
  have eqn : 2^k-1=p := by omega
  have kp := Nat.Prime.of_mersenne (show (mersenne k).Prime by simpa only [mersenne,eqn] using pp)
  exact ⟨kp,kp.two_le,eqn⟩

theorem bud {c seed : ℕ} {S : Finset ℕ} {d : ℕ → ℕ}
    (hc : c≠0) (hz : seed≠0) (pd : ∀ s∈S, d s≠0) (hp : ∀ p∈S,p.Prime ∧ ¬p∣c)
    (bal : seed*(∏s∈S,d s) ∣ c*∏s∈S,s) :
    (∀ p∈S, ∀ u∈S, ∀ v∈S, p∣d u → p∣d v → u=v) ∧
    (∀ p∈S, p∣seed → ∀u∈S, ¬p∣d u) ∧
    (∀ u∈S, ∀ p∈(d u).primeFactors, p∣c ∨ p∈S) := by
  have prime := fun p h => (hp p h).1
  have hbal : ∏s∈S,d s ∣ c*∏s∈S,s := (dvd_mul_left _ _).trans bal
  have prodpos : ∏s∈S,s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun s h => (hp s h).1.ne_zero)
  constructor
  · intro p pm u um v vm hu hv
    have un := demand_budget hc prime pd hbal (hp p pm).1
    rw [Nat.factorization_eq_zero_of_not_dvd (hp p pm).2, if_pos pm,zero_add] at un
    exact Finset.card_le_one.mp un u (mem_filter.mpr ⟨um,hu⟩) v (mem_filter.mpr ⟨vm,hv⟩)
  constructor
  · intro p pm dvd u um hit
    have d := (Nat.mul_dvd_mul_left seed (Finset.dvd_prod_of_mem d um)).trans bal
    have v := (Nat.factorization_le_iff_dvd (mul_ne_zero hz (pd u um)) (mul_ne_zero hc prodpos)).mpr d p
    rw [Nat.factorization_mul hz (pd u um), Nat.factorization_mul hc prodpos, Finsupp.add_apply,Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (hp p pm).2,factorization_prime_prod prime,if_pos pm] at v
    have a := (hp p pm).1.factorization_pos_of_dvd hz dvd
    have b := (hp p pm).1.factorization_pos_of_dvd (pd u um) hit
    omega
  · intro u um p pm
    have pri := Nat.prime_of_mem_primeFactors pm
    have d := (Nat.dvd_of_mem_primeFactors pm).trans ((Finset.dvd_prod_of_mem _ um).trans hbal)
    rcases pri.dvd_mul.mp d with keep | hit
    · exact Or.inl keep
    · obtain ⟨s,sm,ps⟩ := (pri.prime.dvd_finsetProd_iff _).mp hit
      have e := (Nat.prime_dvd_prime_iff_eq pri (hp s sm).1).mp ps
      exact Or.inr (e ▸ sm)

theorem child_lt {p q : ℕ} (pp : p.Prime) (qp : q.Prime) (p2 : p≠2) (q2 : q≠2)
    (hit : q∣1+p) : q<p := by
  have le := Nat.le_of_dvd (by omega : 0<1+p) hit
  have po := pp.odd_of_ne_two p2
  have qo := qp.odd_of_ne_two q2
  have ne : q≠p := by rintro rfl; exact pp.not_dvd_one ((Nat.dvd_add_iff_left dvd_rfl).mpr hit)
  obtain ⟨k,hk⟩ := po
  obtain ⟨l,hl⟩ := qo
  omega
end

section
open Finset Relation
open scoped Classical

theorem terminal {c : ℕ} {S R : Finset ℕ} (d : ℕ → ℕ)
    (standard : ∀ s∈S, d s=ordCompl[2] (1+s)) (hp : ∀ s∈S,s.Prime ∧ s≠2)
    (hc : c≠0) (noin : ∀ q∈R,∀s∈S, ¬q∣d s)
    (closed : ∀s∈S, ∀p∈(d s).primeFactors, p∣c ∨ p∈S) (w : ℕ) (wu : w∈S\R) :
    let E := fun i j : ℕ => i∈S ∧ j∈S ∧ j∣d i
    let Bad := c.primeFactors.biUnion (fun p => S.filter (fun s => p∣d s))
    ∃ x∈S\R, ReflTransGen (fun i j => i∉R ∧ E i j) w x ∧ x≤w ∧ (d x=1 ∨ x∈Bad) := by
  intro E Bad
  apply first_reaches (U:=S\R) (fun s => d s=1 ∨ s∈Bad) _ w wu
  intro s sm
  obtain ⟨ss,sr⟩ := mem_sdiff.mp sm
  by_cases one : d s=1
  · exact Or.inl (Or.inl one)
  have dp : 0 < d s := standard s ss ▸ Nat.ordCompl_pos 2 (by omega)
  let p := (d s).minFac
  have prime : p.Prime := Nat.minFac_prime one
  have divides : p∣d s := Nat.minFac_dvd _
  have pm : p∈(d s).primeFactors := Nat.mem_primeFactors.mpr ⟨prime,divides,dp.ne'⟩
  rcases closed s ss p pm with pc | ps
  · exact Or.inl (Or.inr (mem_biUnion.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨prime,pc,hc⟩,
      mem_filter.mpr ⟨ss,divides⟩⟩))
  · have pn : p∉R := fun pr => noin p pr s ss divides
    have alld : d s∣1+s := standard s ss ▸ Nat.ordCompl_dvd _ _
    exact Or.inr ⟨p,mem_sdiff.mpr ⟨ps,pn⟩,⟨sr,ss,ps,divides⟩,
      child_lt (hp s ss).1 prime (hp s ss).2 (hp p ps).2 (divides.trans alld)⟩

theorem paths_intrinsic {S R : Finset ℕ} {d : ℕ → ℕ} (std : ∀ s∈S, d s∣1+s)
    (hp : ∀ s∈S,s.Prime ∧ 2<s) {w x : ℕ}
    (path : ReflTransGen (fun i j : ℕ => i∉R ∧ i∈S ∧ j∈S ∧ j∣d i) w x) :
    ReflTransGen (fun i j : ℕ => j.Prime ∧ 2<j ∧ j < i ∧ j∣1+i) w x := by
  apply path.lift id
  intro i j e
  obtain ⟨_,im,jm,edge⟩ := e
  have pi := hp i im
  have pj := hp j jm
  have divides := edge.trans (std i im)
  exact ⟨pj.1,pj.2,child_lt pi.1 pj.1 pi.2.ne' pj.2.ne' divides,divides⟩
end

section
theorem deep_index {q t : ℕ} (hq : q.Prime) (q8 : q%8=1) (hd : q∣2^(2^t)+1) :
    t+2 ≤ (q-1).factorization 2 := by
  have q2 : q≠2 := by omega
  have qbig : 2<q := by have := hq.two_le; omega
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl q8)
  have r2 : r^2=(2:ZMod q) := by simpa only [sq] using hr.symm
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at zero
  have neg : (2:ZMod q)^(2^t) = -1 := eq_neg_of_add_eq_zero_left zero
  have eqn : r^(2^(t+1)) = -1 := by rw [pow_succ',pow_mul,r2,neg]
  have minus : (-1:ZMod q) ≠ 1 := by
    intro eq
    have two : (2:ZMod q)=0 := by linear_combination -eq
    have d : q∣2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast two)
    have h := Nat.le_of_dvd (by decide : 0<2) d
    omega
  have ord : orderOf r=2^(t+2) := orderOf_eq_prime_pow (p:=2) (n:=t+1)
    (by rw [eqn]; exact minus) (by rw [pow_succ,pow_mul,eqn]; norm_num)
  have nz : r≠0 := by rintro rfl; norm_num at r2; have dd := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast r2.symm); have := Nat.le_of_dvd (by decide : 0<2) dd; omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : q-1≠0)).mp (ord ▸ ZMod.orderOf_dvd_card_sub_one nz)
end

section
open Finset
open scoped Classical

theorem exponent_weight {J : Finset ℕ} (hJ : ∀ j∈J, 2≤j) :
    J.card*(J.card+1) ≤ 2*∑j∈J,(j-1) := by
  induction J using Finset.induction_on_max with
  | empty => simp
  | insert j S large ih =>
    have ne : j∉S := fun h => (large j h).false
    have small (s) (sm : s∈S) := hJ s (mem_insert_of_mem sm)
    have sub : S⊆Ico 2 j := fun s sm => mem_Ico.mpr ⟨small s sm,large s sm⟩
    have card := card_le_card sub
    rw [Nat.card_Ico] at card
    rw [card_insert_of_notMem ne,sum_insert ne]
    have old := ih small
    have dj := hJ j (mem_insert_self ..)
    have bound : S.card+1≤j-1 := by omega
    nlinarith

theorem leaves_budget {t : ℕ} (Q : Finset ℕ) (k : ℕ→Bool→ℕ)
    (prime : ∀q∈Q,q.Prime ∧ q∣2^(2^t)+1)
    (big : ∀q∈Q,∀i,2≤k q i)
    (row : ∀q∈Q,(2^(k q false)-1)*(2^(k q true)-1) ≤ q)
    (inj : ∀q∈Q,∀r∈Q,∀i j,k q i=k r j → q=r ∧ i=j) :
    (2*Q.card)*(2*Q.card+1) ≤ 2*2^t := by
  classical
  let F := 2^(2^t)+1
  let D := Q ×ˢ (univ : Finset Bool)
  let e := fun x : ℕ × Bool => k x.1 x.2
  let J := D.image e
  have uniq : Set.InjOn e (↑D) := by
    intro x xm y ym eqn
    have same := inj x.1 (mem_product.mp xm).1 y.1 (mem_product.mp ym).1 x.2 y.2 eqn
    exact Prod.ext same.1 same.2
  have jc : J.card=2*Q.card := by
    change (D.image e).card = _
    rw [card_image_of_injOn uniq]
    simp only [D,card_product,card_univ,Fintype.card_bool,Nat.mul_comm]
  have two : ∀j∈J,2≤j := by
    intro j jm
    obtain ⟨p,pm,rfl⟩ := mem_image.mp jm
    exact big _ (mem_product.mp pm).1 _
  have tri := exponent_weight two
  have sub : Q⊆F.primeFactors := fun q qm => Nat.mem_primeFactors.mpr ⟨(prime q qm).1,(prime q qm).2,by dsimp [F]; positivity⟩
  have qcap : (∏ q∈Q,q) ≤ F := Nat.le_of_dvd (by dsimp [F]; positivity)
    ((Finset.prod_dvd_prod_of_subset _ _ id sub).trans (Nat.prod_primeFactors_dvd _))
  have more (j : ℕ) (hj : 2≤j) : 2^(j-1) ≤ (2:ℕ)^j-1 := by
    obtain ⟨v,hv⟩ : ∃v,j=v+1 := ⟨j-1,by omega⟩
    rw [hv,Nat.add_sub_cancel,pow_succ]
    have : 0<(2:ℕ)^v := by positivity
    omega
  have exp_bound : (2:ℕ)^(∑j∈J,(j-1)) ≤ F := by
    rw [show J=D.image e from rfl,sum_image uniq]
    change 2^(∑x∈Q ×ˢ (univ : Finset Bool),(k x.1 x.2-1)) ≤ F
    rw [sum_product,←Finset.prod_pow_eq_pow_sum]
    refine le_trans (Finset.prod_le_prod' (fun q qm => ?_)) qcap
    simp only [Fintype.sum_bool,pow_add]
    calc _ ≤ (2^(k q true)-1)*(2^(k q false)-1) :=
          Nat.mul_le_mul (more _ (big q qm true)) (more _ (big q qm false))
      _ ≤ q := by rw [Nat.mul_comm]; exact row q qm
  have count : (∑j∈J,(j-1)) ≤ 2^t := by
    by_contra! fail
    have hg := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2^t+1 ≤ ∑j∈J,(j-1) by omega)
    change (2:ℕ)^(∑j∈J,(j-1)) ≤ 2^(2^t)+1 at exp_bound
    rw [pow_succ] at hg
    have one := Nat.one_lt_two_pow (show 2^t≠0 by positivity)
    omega
  rw [jc] at tri
  omega
end

section
open Relation Finset

theorem chain_le {p u : ℕ} (path : ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y < x ∧ y∣1+x) p u) : u≤p := by
  induction path with
  | refl => exact le_rfl
  | tail _ h ih => exact h.2.2.1.le.trans ih

theorem intrinsic_budget {t : ℕ} (Q : Finset ℕ) (p k : ℕ→Bool→ℕ)
    (root : ∀q∈Q,q.Prime ∧ q∣2^(2^t)+1 ∧ p q false≠p q true)
    (child : ∀q∈Q,∀i,(p q i).Prime ∧ 2 < p q i ∧ p q i∣q+1 ∧ (k q i).Prime ∧
      ReflTransGen (fun x y : ℕ => y.Prime ∧ 2<y ∧ y < x ∧ y∣1+x) (p q i) (2^(k q i)-1))
    (inj : ∀q∈Q,∀r∈Q,∀i j,k q i=k r j → q=r ∧ i=j) :
    (2*Q.card)*(2*Q.card+1)≤2*2^t := by
  apply leaves_budget Q k (fun q qm => ⟨(root q qm).1,(root q qm).2.1⟩)
    (fun q qm i => (child q qm i).2.2.2.1.two_le) _ inj
  intro q qm
  have l := child q qm false
  have r := child q qm true
  have d := ((Nat.coprime_primes l.1 r.1).mpr (root q qm).2.2).mul_dvd_of_dvd_of_dvd l.2.2.1 r.2.2.1
  have le := Nat.le_of_dvd (by omega : 0<q+1) d
  have q2 : q≠2 := by
    rintro rfl
    have even : 2∣(2:ℕ)^(2^t) := dvd_pow_self _ (by positivity)
    have := (Nat.dvd_add_right even).mp (root 2 qm).2.1
    omega
  have odd := (root q qm).1.odd_of_ne_two q2
  have both := (l.1.odd_of_ne_two l.2.1.ne').mul (r.1.odd_of_ne_two r.2.1.ne')
  have strict : p q false*p q true≤q := by
    obtain ⟨x,hx⟩ := odd
    obtain ⟨y,hy⟩ := both
    omega
  exact (Nat.mul_le_mul (chain_le l.2.2.2.2) (chain_le r.2.2.2.2)).trans strict
end

section
open Finset
open scoped Classical

theorem decoded {q h : ℕ} (sq : Squarefree h) (branch : 2≤h.primeFactors.card) (qh : q+1=2*h)
    (q8 : q%8=1) (pure : ∀p∈h.primeFactors, ordCompl[2](1+p)=1) :
    ∃ e f : ℕ, e.Prime ∧ f.Prime ∧ e<f ∧ 2^e-1∈h.primeFactors ∧ 2^f-1∈h.primeFactors ∧
      (q-1).factorization 2=e+1 ∧ (q-1+2^(e+1)).factorization 2=f+1 := by
  classical
  let v := fun p : ℕ => (1+p).factorization 2
  let J := h.primeFactors.image v
  have info {p} (pm : p∈h.primeFactors) : (v p).Prime ∧ 2≤v p ∧ 2^(v p)-1=p :=
    leaf_prime (Nat.prime_of_mem_primeFactors pm) (pure p pm)
  have inj : Set.InjOn v (↑h.primeFactors) := by
    intro a am b bm e
    have ea := (info am).2.2
    have eb := (info bm).2.2
    rw [e] at ea; omega
  have card : 2≤J.card := by simpa only [J,card_image_of_injOn inj] using branch
  have non : J.Nonempty := card_pos.mp (by omega)
  let e := J.min' non
  have em : e∈J := min'_mem _ _
  have card2 := Finset.card_erase_of_mem em
  have non2 : (J.erase e).Nonempty := card_pos.mp (by omega)
  let f := (J.erase e).min' non2
  have fm : f∈J.erase e := min'_mem _ _
  have memf := (mem_erase.mp fm).2
  have ej j (jm : j∈J) : e≤j := min'_le _ _ jm
  have ef : e<f := lt_of_le_of_ne (ej f memf) (mem_erase.mp fm).1.symm
  have fj j (jm : j∈J) (ne : j≠e) : f≤j := min'_le _ _ (mem_erase.mpr ⟨ne,jm⟩)
  have val j (jm : j∈J) : j.Prime ∧ 2≤j ∧ 2^j-1∈h.primeFactors := by
    obtain ⟨p,pm,rfl⟩ := mem_image.mp jm
    exact ⟨(info pm).1,(info pm).2.1,by rw [(info pm).2.2]; exact pm⟩
  have fac : h=∏j∈J,(2^j-1) := by
    rw [show J=h.primeFactors.image v from rfl,prod_image inj]
    exact (Nat.prod_primeFactors_of_squarefree sq).symm.trans (prod_congr rfl (fun p pm => (info pm).2.2.symm))
  have bound := fun j h => (val j h).2.1
  exact ⟨e,f,(val e em).1,(val f memf).1,ef,(val e em).2.2,(val f memf).2.2,
    first_digit em ej bound fac qh q8,second_digit em memf ef fj bound fac qh q8⟩
end

section
open Finset
open scoped Classical
/-- A Fermat divisor can encode two Mersenne primes in the first two nonzero dyadic
positions of its half-successor. Bound the number of distinct first exponents
realized at one index by prime divisors with these two prescribed factors. -/
def H1 : Prop := ∃ A : ℕ, ∀ t : ℕ, 2 ≤ t → ∀ Q : Finset ℕ, ∀ e f : ℕ → ℕ,
    (∀ q∈Q, q.Prime ∧ q∣2^(2^t)+1 ∧ (e q).Prime ∧ (f q).Prime ∧ t+1 ≤ e q ∧ e q < f q ∧
      (2^(e q)-1).Prime ∧ (2^(f q)-1).Prime ∧ 2*(2^(e q)-1)*(2^(f q)-1) ∣ q+1 ∧
      (q-1).factorization 2=e q+1 ∧ (q-1+2^(e q+1)).factorization 2=f q+1) →
    Set.InjOn e (↑Q) → Q.card ≤ A

/-- Bound a packing of pairs of Mersenne primes below distinct branching
Fermat divisors. One path must go strictly beyond a non-Mersenne first child.
Every edge is odd-prime divisibility of the preceding successor. -/
def H2 : Prop := ∃ B : ℕ, ∀ t : ℕ, 2 ≤ t → ∀ Q : Finset ℕ, ∀ p k : ℕ → Bool → ℕ,
    (∀ q∈Q, q.Prime ∧ q∣2^(2^t)+1 ∧ p q false ≠ p q true ∧
      (∀ j : ℕ, p q true+1 ≠ 2^j) ∧ 2^(k q true)-1 < p q true ∧
      ∀ i : Bool, (p q i).Prime ∧ 2 < p q i ∧ p q i∣q+1 ∧ (k q i).Prime ∧
        (2^(k q i)-1).Prime ∧ Relation.ReflTransGen
          (fun x y : ℕ => y.Prime ∧ 2 < y ∧ y < x ∧ y∣1+x) (p q i) (2^(k q i)-1)) →
    (∀ q∈Q, ∀ r∈Q, ∀ i j : Bool, k q i=k r j → q=r ∧ i=j) → (2*Q.card)*(2*Q.card+1) ≤ 2*2^t → Q.card ≤ B

theorem pure_bound {t A : ℕ} {Q : Finset ℕ} (ht : 2≤t)
    (bound : ∀ t : ℕ, 2 ≤ t → ∀ Q : Finset ℕ, ∀ e f : ℕ → ℕ,
      (∀ q∈Q, q.Prime ∧ q∣2^(2^t)+1 ∧ (e q).Prime ∧ (f q).Prime ∧ t+1 ≤ e q ∧ e q < f q ∧
        (2^(e q)-1).Prime ∧ (2^(f q)-1).Prime ∧ 2*(2^(e q)-1)*(2^(f q)-1) ∣ q+1 ∧
        (q-1).factorization 2=e q+1 ∧ (q-1+2^(e q+1)).factorization 2=f q+1) →
      Set.InjOn e (↑Q) → Q.card ≤ A)
    (root : ∀ q∈Q, q.Prime ∧ q∣2^(2^t)+1 ∧ q%8=1 ∧ q+1=2*((1+q)/2) ∧
       Squarefree ((1+q)/2) ∧ 2≤((1+q)/2).primeFactors.card)
    (pure : ∀q∈Q, ∀p∈((1+q)/2).primeFactors, ordCompl[2](1+p)=1)
    (uniq : ∀ q∈Q, ∀r∈Q, ∀p∈((1+q)/2).primeFactors, p∈((1+r)/2).primeFactors → q=r) : Q.card ≤ A := by
  classical
  have existsPair (q) (qm : q∈Q) := decoded (root q qm).2.2.2.2.1 (root q qm).2.2.2.2.2
    (root q qm).2.2.2.1 (root q qm).2.2.1 (pure q qm)
  choose! e f info using existsPair
  apply bound t ht Q e f
  · intro q qm
    obtain ⟨ep,fp,lt,em,fm,equas⟩ := info q qm
    have prime := Nat.prime_of_mem_primeFactors em
    have prime' := Nat.prime_of_mem_primeFactors fm
    have hlt : 2^(e q)-1 < 2^(f q)-1 := by
      have h := Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) lt
      have pos : 0<(2:ℕ)^(e q) := by positivity
      omega
    have both := ((Nat.coprime_primes prime prime').mpr hlt.ne).mul_dvd_of_dvd_of_dvd
      (Nat.dvd_of_mem_primeFactors em) (Nat.dvd_of_mem_primeFactors fm)
    have depth := deep_index (root q qm).1 (root q qm).2.2.1 (root q qm).2.1
    rw [equas.1] at depth
    refine ⟨(root q qm).1,(root q qm).2.1,ep,fp,by omega,lt,prime,prime',?_,equas⟩
    rw [(root q qm).2.2.2.1,Nat.mul_assoc]
    exact Nat.mul_dvd_mul_left 2 both
  · intro q qm r rm eq
    have em := (info q qm).2.2.2.1
    have fm := (info r rm).2.2.2.1
    exact uniq q qm r rm _ em (eq ▸ fm)
end

section
open Finset Relation
open scoped Classical

theorem mixed_bound {c t B : ℕ} {R S : Finset ℕ} (d : ℕ→ℕ) (P : ℕ→Bool→ℕ)
    (hc : c≠0) (ht : 2≤t) (std : ∀s∈S,d s=ordCompl[2](1+s)) (hp : ∀s∈S,s.Prime ∧ 2<s)
    (root : ∀q∈R, q∈S ∧ q∣2^(2^t)+1)
    (unique : ∀p∈S,∀u∈S,∀v∈S,p∣d u → p∣d v → u=v)
    (noin : ∀q∈R,∀s∈S, ¬q∣d s)
    (closed : ∀s∈S,∀p∈(d s).primeFactors,p∣c ∨ p∈S)
    (children : ∀q∈R, P q false ≠ P q true ∧ d (P q true)≠1 ∧ ∀i, P q i∈S ∧ P q i∣d q)
    (bound : ∀ t : ℕ, 2 ≤ t → ∀ Q : Finset ℕ, ∀ p k : ℕ → Bool → ℕ,
    (∀ q∈Q, q.Prime ∧ q∣2^(2^t)+1 ∧ p q false ≠ p q true ∧
      (∀ j : ℕ, p q true+1 ≠ 2^j) ∧ 2^(k q true)-1 < p q true ∧
      ∀ i : Bool, (p q i).Prime ∧ 2 < p q i ∧ p q i∣q+1 ∧ (k q i).Prime ∧
        (2^(k q i)-1).Prime ∧ Relation.ReflTransGen
          (fun x y : ℕ => y.Prime ∧ 2 < y ∧ y < x ∧ y∣1+x) (p q i) (2^(k q i)-1)) →
    (∀ q∈Q, ∀ r∈Q, ∀ i j : Bool, k q i=k r j → q=r ∧ i=j) → (2*Q.card)*(2*Q.card+1) ≤ 2*2^t → Q.card ≤ B) :
    R.card ≤ (c.primeFactors.biUnion (fun p => S.filter (fun s => p∣d s))).card+B := by
  classical
  let E := fun u v : ℕ => u∈S ∧ v∈S ∧ v∣d u
  let rel := fun u v : ℕ => u∉R ∧ E u v
  let Bad := c.primeFactors.biUnion (fun p => S.filter (fun s => p∣d s))
  have edgeUnique {a b x : ℕ} (ha : E a x) (hb : E b x) : a=b :=
    unique x ha.2.1 a ha.1 b hb.1 ha.2.2 hb.2.2
  have standard (s) (sm : s∈S) : d s∣1+s := std s sm ▸ Nat.ordCompl_dvd _ _
  have edge (q) (qm : q∈R) (i : Bool) : E q (P q i) :=
    ⟨(root q qm).1,(children q qm).2.2 i⟩
  have obtainLeaf (q) (qm : q∈R) (i : Bool) :
      ∃ x∈S\R, ReflTransGen rel (P q i) x ∧ x≤P q i ∧ (d x=1 ∨ x∈Bad) := by
    have e := edge q qm i
    have pm : P q i∉R := fun pr => noin _ pr _ e.1 e.2.2
    exact terminal d std (fun s sm => ⟨(hp s sm).1,(hp s sm).2.ne'⟩) hc noin closed _ (mem_sdiff.mpr ⟨e.2.1,pm⟩)
  choose! L Lmem lp lle kind using obtainLeaf
  have inj {q r : ℕ} (qm : q∈R) (rm : r∈R) {i j : Bool} (same : L q i=L r j) : q=r ∧ i=j := by
    have v := intersect_descendants (E:=E) edgeUnique qm rm (edge q qm i) (edge r rm j)
      (lp q qm i) (same.symm ▸ lp r rm j)
    obtain ⟨rfl,eqn⟩ := v
    refine ⟨rfl,?_⟩
    cases i <;> cases j <;> first | rfl | exact False.elim ((children q qm).1 eqn) | exact False.elim ((children q qm).1 eqn.symm)
  let badQ := R.filter (fun q => ∃i : Bool, L q i∈Bad)
  let goodQ := R\badQ
  have bad_wit (q) (qm : q∈badQ) : ∃i : Bool, L q i∈Bad := (mem_filter.mp qm).2
  choose! idx valid using bad_wit
  have badCap : badQ.card≤Bad.card := by
    apply card_le_card_of_injOn (fun q => L q (idx q))
    · exact fun q qm => valid q qm
    · intro q qm r rm eqn
      exact (inj (mem_filter.mp qm).1 (mem_filter.mp rm).1 eqn).1
  have gm {q} (qm : q∈goodQ) := (mem_sdiff.mp qm).1
  have goodLeaf (q) (qm : q∈goodQ) (i : Bool) : d (L q i)=1 :=
    (kind q (gm qm) i).resolve_right (fun bad => (mem_sdiff.mp qm).2 (mem_filter.mpr ⟨gm qm,i,bad⟩))
  let k := fun q i => (1+L q i).factorization 2
  have leaf (q) (qm : q∈goodQ) (i : Bool) : (k q i).Prime ∧ 2^(k q i)-1=L q i := by
    have lm := (mem_sdiff.mp (Lmem q (gm qm) i)).1
    have on := goodLeaf q qm i
    have lf := leaf_prime (hp _ lm).1 (std _ lm ▸ on)
    exact ⟨lf.1,lf.2.2⟩
  have config : ∀ q∈goodQ, q.Prime ∧ q∣2^(2^t)+1 ∧ P q false ≠ P q true ∧
      (∀ j : ℕ, P q true+1 ≠ 2^j) ∧ 2^(k q true)-1 < P q true ∧
      ∀ i : Bool, (P q i).Prime ∧ 2 < P q i ∧ P q i∣q+1 ∧ (k q i).Prime ∧
        (2^(k q i)-1).Prime ∧ Relation.ReflTransGen
          (fun x y : ℕ => y.Prime ∧ 2 < y ∧ y < x ∧ y∣1+x) (P q i) (2^(k q i)-1) := by
    intro q qm
    have r := root q (gm qm)
    have ch := children q (gm qm)
    have pm := (ch.2.2 true).1
    have notpow (j : ℕ) (eqn : P q true+1=2^j) : False := by
      apply ch.2.1
      rw [std _ pm,Nat.add_comm 1,eqn]
      simpa using (Nat.ordCompl_self_pow_mul 1 j Nat.prime_two)
    have lt : L q true < P q true := lt_of_le_of_ne (lle q (gm qm) true) (fun eqn => ch.2.1 (eqn ▸ goodLeaf q qm true))
    refine ⟨(hp _ r.1).1,r.2,ch.1,notpow,(leaf q qm true).2 ▸ lt,?_⟩
    intro i
    have em := edge q (gm qm) i
    have lm := (mem_sdiff.mp (Lmem q (gm qm) i)).1
    rw [(leaf q qm i).2]
    exact ⟨(hp _ em.2.1).1,(hp _ em.2.1).2,by simpa only [Nat.add_comm 1] using em.2.2.trans (standard q r.1),
      (leaf q qm i).1,(hp _ lm).1,paths_intrinsic standard hp (lp q (gm qm) i)⟩
  have disjoint : ∀ q∈goodQ, ∀ r∈goodQ, ∀ i j : Bool, k q i=k r j → q=r ∧ i=j := by
    intro q qm r rm i j eqn
    apply inj (gm qm) (gm rm)
    rw [←(leaf q qm i).2,←(leaf r rm j).2,eqn]
  have numeric := intrinsic_budget goodQ P k
    (fun q qm => ⟨(config q qm).1,(config q qm).2.1,(config q qm).2.2.1⟩)
    (fun q qm i => by
      obtain ⟨pp,pbig,pdv,kp,_,path⟩ := (config q qm).2.2.2.2.2 i
      exact ⟨pp,pbig,pdv,kp,path⟩) disjoint
  have goodCap := bound t ht goodQ P k config disjoint numeric
  have sub : badQ⊆R := filter_subset _ _
  have card := card_sdiff_add_card_eq_card sub
  change goodQ.card+badQ.card=R.card at card
  change R.card≤Bad.card+B
  omega
end

section
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3 OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1 (half_shift discard_small)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  rintro ⟨A,pureCap⟩ ⟨B,mixedCap⟩ c hc _
  let C := ∑p∈c.primeFactors,(c.factorization p+1)
  refine ⟨3,6+C+A+B,?_⟩
  intro a S
  dsimp only
  intro ha ht _ box prime bal
  let t := a.factorization 2
  let F := 2^(2^t)+1
  let seed := 2^a+1
  let h := fun q : ℕ => (1+q)/2
  let d := fun p : ℕ => ordCompl[2](1+p)
  let R := S.filter (fun q => q∣F ∧ 1+q=2*h q ∧ Squarefree (h q) ∧
    (∀p∈(h q).primeFactors, max c 3 < p ∧ p∈S ∧ ¬p∣seed ∧ ∀r∈S, r≠q → ¬p∣d r) ∧
    2≤(h q).primeFactors.card)
  change R.card ≤ 6+C+A+B
  have rs {q} (qm : q∈R) : q∈S := (mem_filter.mp qm).1
  have root_d {q} (qm : q∈R) : q∣F := (mem_filter.mp qm).2.1
  by_cases smt : ¬2≤t
  · have t1 : t=1 := by change 1≤t at ht; omega
    have f5 : F=5 := by simp [F,t1]
    have sub : R⊆range 6 := by
      intro q qm
      have dvd := root_d qm
      rw [f5] at dvd
      exact mem_range.mpr (by have := Nat.le_of_dvd (by decide : 0<5) dvd; omega)
    have small := Finset.card_le_card sub
    rw [card_range] at small
    omega
  have large : 2≤t := by omega
  have hp (s) (sm : s∈S) : s.Prime ∧ 2<s := ⟨(prime s sm).1,(mem_Icc.mp (box sm)).1⟩
  have cop (s) (sm : s∈S) : ¬s∣c := fun hit => (prime s sm).2 (dvd_mul_of_dvd_right hit _)
  have total := odd_balance_eq (by omega : 0<a) hc (fun s sm => ⟨(hp s sm).1,(hp s sm).2.ne'⟩) bal
  let core := ordCompl[2] (∏p∈c.primeFactors, (1+p^c.factorization p))
  change seed*core*(∏p∈S,d p) = c*∏p∈S,p at total
  have divisor : seed*(∏p∈S,d p) ∣ c*∏p∈S,p := by
    rw [←total]
    exact ⟨core,by ring⟩
  have dpos (p) (_ : p∈S) : d p≠0 := (Nat.ordCompl_pos 2 (by omega : 1+p≠0)).ne'
  obtain ⟨un,none,closed⟩ := bud hc.pos.ne' (by dsimp [seed]; positivity : seed≠0) dpos
    (fun s sm => ⟨(hp s sm).1,cop s sm⟩) divisor
  have fern : F∣seed := fermat_dvd_seed (by omega)
  have half {q} (qm : q∈R) : d q=h q := (half_shift ht (hp q (rs qm)).1 (hp q (rs qm)).2.ne' (root_d qm)).2.1
  have info {q} (qm : q∈R) : q.Prime ∧ q∣F ∧ q%8=1 ∧ q+1=2*h q ∧
      Squarefree (h q) ∧ 2≤(h q).primeFactors.card := by
    obtain ⟨j,hj⟩ := Nat.pow_pow_add_primeFactors_one_lt (hp q (rs qm)).1 (hp q (rs qm)).2.ne' (root_d qm)
    obtain ⟨v,hv⟩ : ∃v, t=v+2 := ⟨t-2,by omega⟩
    change q=j*2^(t+1)+1 at hj
    rw [hv,pow_succ,pow_succ,pow_succ] at hj
    have eq : q=8*(j*2^v)+1 := by rw [hj]; ring
    obtain ⟨_,_,qh,sq,_,card⟩ := mem_filter.mp qm
    exact ⟨(hp q (rs qm)).1,root_d qm,by omega,by simpa [Nat.add_comm] using qh,sq,card⟩
  have ch {q p} (qm : q∈R) (pm : p∈(h q).primeFactors) : p∈S ∧ p∣d q :=
    ⟨((mem_filter.mp qm).2.2.2.2.1 p pm).2.1,half qm ▸ Nat.dvd_of_mem_primeFactors pm⟩
  let Clean := fun q => ∀ p∈(h q).primeFactors, d p=1
  let R₁ := R.filter Clean
  let R₂ := R.filter (fun q => ¬Clean q)
  have pureRoot : R₁.card≤A := by
    apply pure_bound large pureCap (fun q qm => info (mem_filter.mp qm).1)
      (fun q qm => (mem_filter.mp qm).2)
    intro q qm r rm p pm pn
    have first := ch (mem_filter.mp qm).1 pm
    have next := ch (mem_filter.mp rm).1 pn
    exact un p first.1 q (rs (mem_filter.mp qm).1) r (rs (mem_filter.mp rm).1) first.2 next.2
  have choice (q) (qm : q∈R₂) : ∃P : Bool→ℕ, P false≠P true ∧ d (P true)≠1 ∧ ∀i, P i∈S ∧ P i∣d q := by
    have mm := (mem_filter.mp qm).1
    have imp : ¬∀p∈(h q).primeFactors, d p=1 := (mem_filter.mp qm).2
    push Not at imp
    obtain ⟨p,pm,non⟩ := imp
    obtain ⟨v,vm,ne⟩ := Finset.exists_mem_ne (s:=(h q).primeFactors) (info mm).2.2.2.2.2 p
    refine ⟨(fun i => if i then p else v),ne,non,?_⟩
    intro i
    cases i
    · exact ch mm vm
    · exact ch mm pm
  choose! P valid using choice
  have mixedRoot := mixed_bound (R:=R₂) d P hc.pos.ne' large (fun _ _ => rfl) hp
    (fun q qm => ⟨rs (mem_filter.mp qm).1, root_d (mem_filter.mp qm).1⟩) un
    (fun q qm => none q (rs (mem_filter.mp qm).1) ((root_d (mem_filter.mp qm).1).trans fern))
    closed valid mixedCap
  have prodD : (∏p∈S,d p) ∣ c*∏p∈S,p := (dvd_mul_left _ _).trans divisor
  have small := discard_small (P:=c.primeFactors) hc.pos.ne' (fun s sm => (hp s sm).1) dpos prodD
    (fun p pm => Nat.prime_of_mem_primeFactors pm)
  change _≤C at small
  have split : R₁.card+R₂.card=R.card := card_filter_add_card_filter_not _
  omega
end

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R1_H2_R2
