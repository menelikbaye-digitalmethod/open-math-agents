import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Fermat

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R2.H1
-- Credit: @csjune

/-!
# Incoming 3967-adic valuation in the simple-supplier case

For an ordinary supplier p, the 3967-adic weight is the valuation of p+1.
All these weights sum to the exponent e of 3967 in the unitary perfect number.
A pure shift has only 2 and 3967 as prime factors. A reciprocal supplier also
divides the component 3967^e+1. Quadratic reciprocity detects such an edge
for arbitrary odd primes, and all pure reciprocal suppliers divide one
integer, 2^(128u)+1, where u is the odd part of e.

The pure reciprocal suppliers have total weight below 11u. There are none
if u is at most 63. The excluded dyadic levels from PRs #69081 and #43509
give a fraction below 11/512 in the present family, and below 11/2048 when
e is not 512 modulo 1024. The midpoint exclusions here use the four available
repeated primes and a compulsory Fermat divisor. At the 256 midpoint the
third forced prime 150627329 also gives a proof independent of the thin product.

The remaining weight belongs to mixed shifts and externally supplied pure
shifts. Bounds for these two weights bound e. At fixed e the exterior graph
contains only ordinary primes larger than 3967^e+1 that do not supply 3967.
Each terminal either uses an identifiable ordinary target or has a shift
supported on 2 and the repeated primes. The number of the latter terminals
and the maximum shortest path length bound the order of this graph.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R2

open Finset

namespace ReciprocalSuppliers
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

/-- A supplier of a prime three modulo four sees its negative as a quadratic nonresidue. -/
theorem signed_symbol {q p : ℕ} (qp : q.Prime) (q3 : q%4=3) (pp : p.Prime)
    (p2 : p≠2) (edge : q∣p+1) : @legendreSym p ⟨pp⟩ (-(q:ℤ)) = -1 := by
  let : Fact p.Prime := ⟨pp⟩
  let : Fact q.Prime := ⟨qp⟩
  have q2 : q≠2 := by omega
  have eq : (p:ZMod q) = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (p+1) q).mpr edge
    push_cast at h
    linear_combination h
  have leg : legendreSym q (p:ℤ) = -1 := calc
    _ = legendreSym q (-1) := by simp only [legendreSym,Int.cast_natCast,Int.cast_neg,Int.cast_one,eq]
    _ = _ := (legendreSym.at_neg_one q2).trans (ZMod.χ₄_nat_three_mod_four q3)
  have po := pp.odd_of_ne_two p2
  rw [legendreSym.at_neg p2]
  by_cases p1 : p%4=1
  · rw [ZMod.χ₄_nat_one_mod_four p1,←legendreSym.quadratic_reciprocity_one_mod_four p1 q2,leg,one_mul]
  · have p3 : p%4=3 := by obtain ⟨k,hk⟩ := po; omega
    rw [ZMod.χ₄_nat_three_mod_four p3,legendreSym.quadratic_reciprocity_three_mod_four q3 p3,leg]
    norm_num

private theorem neg_ne_one {p : ℕ} (pp : p.Prime) (p2 : p≠2) : (-1:ZMod p)≠1 := by
  intro h
  have z : (2:ZMod p)=0 := by linear_combination -h
  have div : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp z
  exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp div)

private theorem half_order {d a : ℕ} (ap : 0<a) (hd : d∣2*a) (no : ¬d∣a) :
    d.factorization 2 = a.factorization 2+1 := by
  obtain ⟨k,hk⟩ := hd
  have dp : d≠0 := by rintro rfl; simp at hk; omega
  have kp : k≠0 := by rintro rfl; simp at hk; omega
  have odd : ¬2∣k := by
    rintro ⟨m,hm⟩
    apply no
    refine ⟨m,?_⟩
    rw [hm,←mul_assoc,mul_comm d 2,mul_assoc] at hk
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0<2) hk
  have f := congrArg (fun x : ℕ => x.factorization 2) hk
  simp only [Nat.factorization_mul (by decide : 2≠0) ap.ne',Nat.factorization_mul dp kp,
    Finsupp.add_apply,Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd odd,add_zero] at f
  omega

theorem signed_order {q p : ℕ} (qp : q.Prime) (q3 : q%4=3) (pp : p.Prime)
    (p2 : p≠2) (edge : q∣p+1) :
    let d := orderOf (-(q:ZMod p))
    d∣p-1 ∧ d.factorization 2=(p-1).factorization 2 := by
  let : Fact p.Prime := ⟨pp⟩
  have primeDiv : ¬p∣q := by
    intro div
    have eq := (Nat.prime_dvd_prime_iff_eq pp qp).mp div
    subst q
    exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl p)).mpr edge)
  have nz : -(q:ZMod p)≠0 := neg_ne_zero.mpr (fun h => primeDiv ((ZMod.natCast_eq_zero_iff ..).mp h))
  have leg := legendreSym.eq_pow p (-(q:ℤ))
  rw [signed_symbol qp q3 pp p2 edge] at leg
  push_cast at leg
  have odd := pp.odd_of_ne_two p2
  have twice : 2*(p/2)=p-1 := by obtain ⟨k,hk⟩ := odd; omega
  have halfp : 0<p/2 := by have := pp.two_le; omega
  have fd := ZMod.orderOf_dvd_card_sub_one nz
  let d := orderOf (-(q:ZMod p))
  have nd : ¬d∣p/2 := fun h => neg_ne_one pp p2 (leg.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have e := half_order halfp (twice ▸ fd : d∣2*(p/2)) nd
  refine ⟨fd,?_⟩
  rw [←twice,Nat.factorization_mul (by decide) halfp.ne',Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two]
  exact e.trans (Nat.add_comm _ _)

/-- Exact criterion for the reverse edge, including the dyadic width of the order. -/
theorem reverse_iff {q p e : ℕ} (qp : q.Prime) (q3 : q%4=3) (pp : p.Prime)
    (p2 : p≠2) (edge : q∣p+1) (ep : 0<e) :
    let d := orderOf (-(q:ZMod p))
    p∣q^e+1 ↔ Even e ∧ d∣2*e ∧ (p-1).factorization 2=e.factorization 2+1 := by
  let : Fact p.Prime := ⟨pp⟩
  let x := -(q:ZMod p)
  let d := orderOf x
  obtain ⟨dp,twos⟩ := signed_order qp q3 pp p2 edge
  have neg := neg_ne_one pp p2
  have equiv : p∣q^e+1 ↔ (q:ZMod p)^e = -1 := by
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination h
  rw [equiv]
  constructor
  · intro hit
    have ev : Even e := by
      by_contra h
      have odd := Nat.not_even_iff_odd.mp h
      have one : x^e=1 := by dsimp [x]; rw [odd.neg_pow,hit,neg_neg]
      have ddiv : d∣e := orderOf_dvd_iff_pow_eq_one.mpr one
      have od := odd.of_dvd_nat ddiv
      have dtwo : 2∣d := by
        have peven : 2∣p-1 := by obtain ⟨k,hk⟩ := pp.odd_of_ne_two p2; exact ⟨k,by omega⟩
        have pos := Nat.prime_two.factorization_pos_of_dvd (by have := pp.two_le; omega : p-1≠0) peven
        by_contra missing
        have zero := Nat.factorization_eq_zero_of_not_dvd missing
        change d.factorization 2=(p-1).factorization 2 at twos
        omega
      exact (Nat.not_even_iff_odd.mpr od) (even_iff_two_dvd.mpr dtwo)
    have red : x^e = -1 := by simpa only [x,ev.neg_pow] using hit
    have twice : d∣2*e := orderOf_dvd_iff_pow_eq_one.mpr (by rw [mul_comm 2 e,pow_mul,red]; norm_num)
    have missing : ¬d∣e := fun h => neg (red.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
    exact ⟨ev,twice,twos.symm.trans (half_order ep twice missing)⟩
  · rintro ⟨ev,twice,width⟩
    have dp0 : d≠0 := by intro h; change d∣p-1 at dp; rw [h,zero_dvd_iff] at dp; have := pp.two_le; omega
    have nd : ¬d∣e := by
      intro h
      have le := ((Nat.factorization_le_iff_dvd dp0 ep.ne').mpr h) 2
      change d.factorization 2=(p-1).factorization 2 at twos
      omega
    have sq : (x^e)^2=1 := by rw [←pow_mul,mul_comm e 2]; exact orderOf_dvd_iff_pow_eq_one.mp twice
    have minus := (sq_eq_one_iff.mp sq).resolve_left (fun h => nd (orderOf_dvd_iff_pow_eq_one.mpr h))
    simpa only [x,ev.neg_pow] using minus

set_option maxHeartbeats 900000 in
/-- A reciprocal pure shift has one factor of two and an even 3967-adic height. -/
theorem pure_dyadic {p e h i : ℕ} (pp : p.Prime) (p2 : p≠2)
    (ep : 0<e) (hp : 0<h) (no : e%4≠2) (shift : p+1=2^i*3967^h)
    (reverse : p∣3967^e+1) :
    i=1 ∧ Even h ∧ e.factorization 2 = 7+h.factorization 2 := by
  have edge : 3967∣p+1 := shift ▸ dvd_mul_of_dvd_right (dvd_pow_self 3967 hp.ne') _
  obtain ⟨ev,_,width⟩ := (reverse_iff (by norm_num : Nat.Prime 3967) (by decide) pp p2 edge ep).mp reverse
  have four : 4∣e := by obtain ⟨k,hk⟩ := ev; omega
  have width2 := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne' (k:=2)).mp four
  have ppos := pp.two_le
  have eight := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1≠0) (k:=3)).mpr (by omega)
  change 8∣p-1 at eight
  have evenP := even_iff_two_dvd.mp (pp.odd_of_ne_two p2).add_one
  have one : i=1 := by
    by_cases zero : i=0
    · rw [zero,pow_zero,one_mul] at shift
      have oh : Odd (3967^h) := (by decide : Odd (3967:ℕ)).pow
      exact False.elim ((Nat.not_even_iff_odd.mpr oh) (even_iff_two_dvd.mpr (shift ▸ evenP)))
    by_contra ne
    have du : 4∣p+1 := shift ▸ dvd_mul_of_dvd_left
      (pow_dvd_pow 2 (by omega : 2 ≤ i)) _
    clear * - eight du ppos
    omega
  rw [one,pow_one] at shift
  have evenH : Even h := by
    by_contra missing
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp missing
    have h3 : 3967^h ≡ 3 [MOD 4] := by
      rw [hk,pow_succ,pow_mul]
      simpa using (((by decide : 3967^2 ≡ 1 [MOD 4]).pow k).mul
        (by decide : 3967 ≡ 3 [MOD 4]))
    change (3967^h)%4=3%4 at h3
    clear * - h3 eight shift ppos
    omega
  have gt : 1<3967^h := Nat.one_lt_pow hp.ne' (by decide)
  have pe : p-1=2*(3967^h-1) := by omega
  have lte := padicValNat.pow_two_sub_one (by decide : 1<3967) (by decide) hp.ne' evenH
  simp only [← Nat.factorization_def _ Nat.prime_two,
    show (3967+1).factorization 2=7 by decide +kernel,
    show (3967-1).factorization 2=1 by decide +kernel] at lte
  rw [pe,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at width
  exact ⟨one,evenH,by omega⟩

/-- The odd part of the exponent determines a common binary seed for the entire class. -/
theorem single_seed {p e h i : ℕ} (pp : p.Prime) (p2 : p≠2)
    (ep : 0<e) (hp : 0<h) (no : e%4≠2) (shift : p+1=2^i*3967^h)
    (reverse : p∣3967^e+1) :
    let u := e/2^(e.factorization 2)
    p∣2^(128*u)+1 ∧ 8≤e.factorization 2 ∧ p+1=2*3967^h := by
  obtain ⟨one,evenH,width⟩ := pure_dyadic pp p2 ep hp no shift reverse
  rw [one,pow_one] at shift
  let s := h.factorization 2
  let v := h/2^s
  let u := e/2^(e.factorization 2)
  have vodd : Odd v := Nat.not_even_iff_odd.mp (fun hv =>
    Nat.not_dvd_ordCompl Nat.prime_two hp.ne' (even_iff_two_dvd.mp hv))
  have hshape : 2^s*v=h := Nat.ordProj_mul_ordCompl_eq_self h 2
  have eshape : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have exponents : h*(128*u) = e*v := calc
    _ = (2^s*v)*(128*u) := congrArg (fun z : ℕ => z*(128*u)) hshape.symm
    _ = (2^(7+s)*u)*v := by rw [pow_add]; ring
    _ = _ := by rw [←width,eshape]
  have hpos := Nat.prime_two.factorization_pos_of_dvd hp.ne' (even_iff_two_dvd.mp evenH)
  refine ⟨?_,by omega,shift⟩
  let : Fact p.Prime := ⟨pp⟩
  have pm : (2:ZMod p)*(3967:ZMod p)^h=1 := by
    have eq := congrArg (fun z : ℕ => (z:ZMod p)) shift
    simpa using eq.symm
  have power : (3967:ZMod p)^e = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr reverse
    push_cast at z
    linear_combination z
  have together := congrArg (fun z : ZMod p => z^(128*u)) pm
  change ((2:ZMod p)*3967^h)^(128*u) = 1^(128*u) at together
  rw [mul_pow,←pow_mul,exponents,pow_mul (3967:ZMod p) e v,power,vodd.neg_one_pow,one_pow,mul_neg_one] at together
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -together

/-- The same binary integer receives every pure reciprocal supplier, regardless of the
number of dyadic levels in e. The 3967-adic weight of the entire set is less than 11u. -/
theorem pure_weight (P : Finset ℕ) (h : ℕ → ℕ) {e : ℕ} (ep : 0<e) (no : e%4≠2)
    (data : ∀ p∈P,p.Prime ∧ p≠2 ∧ 0<h p ∧ (∃ i : ℕ,p+1=2^i*3967^(h p)) ∧ p∣3967^e+1) :
    let u := e/2^(e.factorization 2)
    (∑ p∈P,h p)<11*u ∧ 256*(∑ p∈P,h p)<11*e := by
  classical
  let u := e/2^(e.factorization 2)
  have up : 0<u := Nat.ordCompl_pos 2 ep.ne'
  have part : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have info (p : ℕ) (hm : p∈P) : p.Prime ∧ p∣2^(128*u)+1 ∧ 8≤e.factorization 2 ∧ 3967^(h p)≤p := by
    obtain ⟨pr,p2,hp,⟨i,shape⟩,rev⟩ := data p hm
    obtain ⟨seed,high,sz⟩ := single_seed pr p2 ep hp no shape rev
    have positive : 0<3967^(h p) := by positivity
    exact ⟨pr,seed,high,by omega⟩
  have subset : P⊆(2^(128*u)+1).primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(info p hp).1,(info p hp).2.1,Nat.succ_ne_zero _⟩
  have small : (∏ p∈P,p)∣2^(128*u)+1 :=
    (prod_dvd_prod_of_subset P _ (fun p : ℕ => p) subset).trans (Nat.prod_primeFactors_dvd _)
  have mass : 3967^(∑ p∈P,h p) ≤ 2^(128*u)+1 := calc
    _ = ∏ p∈P,3967^(h p) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ p∈P,p := prod_le_prod' (fun p hp => (info p hp).2.2.2)
    _ ≤ _ := Nat.le_of_dvd (Nat.succ_pos _) small
  have low : (∑ p∈P,h p)<11*u := by
    by_contra! high
    have a := Nat.pow_lt_pow_left (by decide : 2^128 < 2^128+1) up.ne'
    have b := Nat.pow_lt_pow_left (by decide : 2^128+1 < 3967^11) up.ne'
    have c := Nat.pow_le_pow_right (by decide : 0<3967) high
    rw [pow_mul] at mass
    rw [pow_mul] at c
    omega
  refine ⟨low,?_⟩
  rcases P.eq_empty_or_nonempty with rfl|⟨p,hp⟩
  · simpa using (by omega : 0<11*e)
  · have hq : 256≤2^(e.factorization 2) := Nat.pow_le_pow_right (by decide : 0<2) (info p hp).2.2.1
    have wide := Nat.mul_le_mul_right u hq
    omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem checked_odd_parts :
    (List.range 64).all (fun u => if u%2=1 then
      (List.range (11*u)).all (fun h => if 0<h ∧ h%2=0 then
        decide (¬ (2*3967^h-1)∣(2^(128*u)+1)) else true)
      else true) = true := by decide +kernel

theorem exclusion {u h : ℕ} (u63 : u≤63) (uo : u%2=1) (hp : 0<h)
    (he : h%2=0) (hu : h<11*u) : ¬(2*3967^h-1)∣2^(128*u)+1 := by
  have row := List.all_eq_true.mp checked_odd_parts u (List.mem_range.mpr (Nat.lt_succ_of_le u63))
  rw [if_pos uo] at row
  have item := List.all_eq_true.mp row h (List.mem_range.mpr hu)
  rw [if_pos ⟨hp,he⟩] at item
  exact of_decide_eq_true item

/-- For odd parts at most 63, the entire reciprocal pure class is empty. -/
theorem pure_absent {p e h i : ℕ} (pp : p.Prime) (p2 : p≠2)
    (ep : 0<e) (hp : 0<h) (no : e%4≠2) (shift : p+1=2^i*3967^h)
    (small : e/2^(e.factorization 2)≤63) : ¬p∣3967^e+1 := by
  intro rev
  let u := e/2^(e.factorization 2)
  have uo : Odd u := Nat.not_even_iff_odd.mp (fun hv =>
    Nat.not_dvd_ordCompl Nat.prime_two ep.ne' (even_iff_two_dvd.mp hv))
  obtain ⟨_,evenH,_⟩ := pure_dyadic pp p2 ep hp no shift rev
  obtain ⟨seed,_,shape⟩ := single_seed pp p2 ep hp no shift rev
  have bound := (pure_weight {p} (fun _ => h) ep no (by
    intro x hx
    have eq := Finset.mem_singleton.mp hx
    subst x
    exact ⟨pp,p2,hp,⟨i,shift⟩,rev⟩)).1
  have hu : h<11*u := by simpa [u] using bound
  have eq : p=2*3967^h-1 := by omega
  exact exclusion small (Nat.odd_iff.mp uo) hp (Nat.even_iff.mp evenH) hu (eq ▸ seed)

/-- The simple-prime product dividing the unitary identity has precisely the
3967-adic valuation required by the full-supply assumption. -/
theorem full_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
    3967^n.factorization 3967 ∣ ∏ p∈D,(p+1) →
      (∑ p∈D,(p+1).factorization 3967)=n.factorization 3967 := by
  dsimp only
  let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
  intro supply
  have nz : (∏ p∈D,(p+1))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    exact fun p _ => Nat.succ_ne_zero p
  have lower := (show Nat.Prime 3967 by norm_num).pow_dvd_iff_le_factorization nz |>.mp supply
  have prodSame : (∏ p∈D,(p+1)) = ∏ p∈D,(1+p^n.factorization p) := by
    apply Finset.prod_congr rfl
    intro p hp
    simp [(Finset.mem_filter.mp hp).2.1, Nat.add_comm]
  have divides := Finset.prod_dvd_prod_of_subset D n.primeFactors
    (fun p : ℕ => 1+p^n.factorization p) (Finset.filter_subset ..)
  rw [←prodSame,prod_eq_two_mul hn] at divides
  have upper := (Nat.factorization_le_iff_dvd nz (Nat.mul_ne_zero (by decide) hn.2.ne')).mpr divides 3967
  rw [Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
    show (2:ℕ).factorization 3967=0 from Nat.factorization_eq_zero_of_not_dvd (by decide : ¬3967∣2), zero_add] at upper
  have sum := Nat.factorization_prod_apply (p:=3967) (g:=fun p : ℕ => p+1)
    (S:=D) (fun p _ => Nat.succ_ne_zero p)
  exact sum.symm.trans (le_antisymm upper lower)

/-- A forbidden midpoint residue excludes exactly that dyadic valuation. -/
private theorem not_level {e j : ℕ} (ep : 0<e)
    (no : e%(2^(j+1))≠2^j) : e.factorization 2≠j := by
  intro eq
  let u := e/2^(e.factorization 2)
  have odd : Odd u := Nat.not_even_iff_odd.mp (fun hv =>
    Nat.not_dvd_ordCompl Nat.prime_two ep.ne' (even_iff_two_dvd.mp hv))
  have part : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  obtain ⟨t,ht⟩ := odd
  have rep : e=2^j+2^(j+1)*t := calc
    _ = 2^(e.factorization 2)*u := part.symm
    _ = _ := by rw [eq,ht,pow_succ]; ring
  have lt : 2^j<2^(j+1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self j)
  apply no
  rw [rep,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt]

/-- Mixed shifts and pure shifts supplied externally account for more than
245/256 of the entire incoming valuation. For small odd part, they account for all of it. -/
theorem exterior_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ep : 0<n.factorization 3967) (no : n.factorization 3967%4≠2) :
    let e := n.factorization 3967
    let w := fun p : ℕ => (p+1).factorization 3967
    let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
    let P := D.filter fun p => p+1=2^((p+1).factorization 2)*3967^(w p)
    let I := P.filter fun p => p∣3967^e+1
    let W := (∑ p∈D \ P,w p)+(∑ p∈P \ I,w p)
    3967^e ∣ ∏ p∈D,(p+1) →
      245*e<256*W ∧ ((e/2^(e.factorization 2)≤63 ∨ e.factorization 2<8) → W=e) ∧
      (e%512≠256 → e%2048≠1024 →
        501*e<512*W ∧ (e%1024≠512 → 2037*e<2048*W)) := by
  dsimp only
  let e := n.factorization 3967
  let w := fun p : ℕ => (p+1).factorization 3967
  let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
  let P := D.filter fun p => p+1=2^((p+1).factorization 2)*3967^(w p)
  let I := P.filter fun p => p∣3967^e+1
  let W := (∑ p∈D \ P,w p)+(∑ p∈P \ I,w p)
  intro supply
  change 245*e<256*W ∧ ((e/2^(e.factorization 2)≤63 ∨ e.factorization 2<8) → W=e) ∧
      (e%512≠256 → e%2048≠1024 →
        501*e<512*W ∧ (e%1024≠512 → 2037*e<2048*W))
  have info (p : ℕ) (hp : p∈I) :
      p.Prime ∧ p≠2 ∧ 0<w p ∧ (∃ i : ℕ,p+1=2^i*3967^(w p)) ∧ p∣3967^e+1 := by
    obtain ⟨hP,rev⟩ := Finset.mem_filter.mp hp
    obtain ⟨hD,shape⟩ := Finset.mem_filter.mp hP
    obtain ⟨hnP,_,edge⟩ := Finset.mem_filter.mp hD
    exact ⟨Nat.prime_of_mem_primeFactors hnP,fun eq => (by decide : ¬3967∣2+1) (eq ▸ edge),
      (show Nat.Prime 3967 by norm_num).factorization_pos_of_dvd (Nat.succ_ne_zero _) edge,
      ⟨_,shape⟩,rev⟩
  have total : (∑ p∈D,w p)=e := full_weight hn supply
  have divideP : (∑ p∈D \ P,w p)+(∑ p∈P,w p)=∑ p∈D,w p :=
    Finset.sum_sdiff (Finset.filter_subset ..)
  have divideI : (∑ p∈P \ I,w p)+(∑ p∈I,w p)=∑ p∈P,w p :=
    Finset.sum_sdiff (Finset.filter_subset ..)
  have partition : W+(∑ p∈I,w p)=e := by dsimp only [W]; omega
  have bound := (pure_weight I w ep no info).2
  change 256*(∑ p∈I,w p)<11*e at bound
  refine ⟨by omega,?_,?_⟩
  · intro limit
    have empty : I=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro p hp
      obtain ⟨pp,p2,hp,⟨i,shape⟩,rev⟩ := info p hp
      rcases limit with small|small
      · exact pure_absent pp p2 ep hp no shape small rev
      · exact (Nat.not_le_of_lt small) (single_seed pp p2 ep hp no shape rev).2.1)
    simpa [empty] using partition
  · intro no8 no10
    have width8 : e.factorization 2≠8 := not_level (j:=8) ep no8
    have width10 : e.factorization 2≠10 := not_level (j:=10) ep no10
    have scaled (s : ℕ) (hs : 8≤e.factorization 2 → s≤e.factorization 2) :
        2^s*e < 2^s*W+11*e := by
      have mass : 2^s*(∑ p∈I,w p)<11*e := by
        rcases I.eq_empty_or_nonempty with empty|⟨p,hp⟩
        · rw [empty,sum_empty,mul_zero]
          exact Nat.mul_pos (by decide) ep
        · obtain ⟨pp,p2,hp,⟨i,shape⟩,rev⟩ := info p hp
          have high := hs (single_seed pp p2 ep hp no shape rev).2.1
          let u := e/2^(e.factorization 2)
          have part : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
          have le := (Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<2) high)).trans_eq part
          have low : (∑ p∈I,w p)<11*u := (pure_weight I w ep no info).1
          calc
            _ < 2^s*(11*u) := Nat.mul_lt_mul_of_pos_left low (pow_pos (by decide) _)
            _ = 11*(2^s*u) := by ring
            _ ≤ _ := Nat.mul_le_mul_left 11 le
      have eq := congrArg (fun t : ℕ => 2^s*t) partition
      change 2^s*(W+(∑ p∈I,w p))=2^s*e at eq
      rw [Nat.mul_add] at eq
      omega
    constructor
    · have nine := scaled 9 (by intro ge; clear * - ge width8; omega)
      change 512*e<512*W+11*e at nine
      clear * - nine
      omega
    · intro no9
      have width9 : e.factorization 2≠9 := not_level (j:=9) ep no9
      have eleven := scaled 11 (by intro ge; clear * - ge width8 width9 width10; omega)
      change 2048*e<2048*W+11*e at eleven
      clear * - eleven
      omega

theorem pure_shift_iff {m : ℕ} (mn : m≠0) (two : 2∣m) (q : 3967∣m) :
    m=2^(m.factorization 2)*3967^(m.factorization 3967) ↔
      m.primeFactors⊆({2,3967}:Finset ℕ) := by
  have qp : Nat.Prime 3967 := by norm_num
  constructor
  · intro eq r hr
    have rp := Nat.prime_of_mem_primeFactors hr
    have rd := Nat.dvd_of_mem_primeFactors hr
    rw [eq] at rd
    rcases rp.dvd_mul.mp rd with l|h
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow l)))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq rp qp).mp (rp.dvd_of_dvd_pow h))))
  · intro sub
    have back : ({2,3967}:Finset ℕ)⊆m.primeFactors :=
      insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,mn⟩)
        (singleton_subset_iff.mpr (Nat.mem_primeFactors.mpr ⟨qp,q,mn⟩))
    have setEq := Finset.Subset.antisymm sub back
    have fact := Nat.prod_primeFactors_pow_factorization mn
    rwa [setEq,prod_insert (by decide),prod_singleton] at fact

theorem exclusive {n l x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (lp : l.Prime)
    (l2 : l≠2) (sq : ¬l^2∣n) (hx : x∈n.primeFactors) (hy : y∈n.primeFactors)
    (ne : x≠y) (hit : l∣1+y^n.factorization y) : ¬l∣1+x^n.factorization x := by
  intro second
  let F := fun p : ℕ => 1+p^n.factorization p
  have sub : ({x,y}:Finset ℕ) ⊆ n.primeFactors := insert_subset hx (singleton_subset_iff.mpr hy)
  have part := prod_dvd_prod_of_subset {x,y} n.primeFactors F sub
  have both : F x * F y ∣ 2*n := by
    simpa only [prod_insert (by simpa using ne : x∉({y}:Finset ℕ)),prod_singleton,
      F,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] using part
  have double : l*l∣F x * F y := mul_dvd_mul second hit
  have cop := ((Nat.coprime_primes lp Nat.prime_two).mpr l2).pow_left 2
  exact sq (cop.dvd_of_dvd_mul_left ((pow_two l ▸ double).trans both))



/-- The starting terminal and the number of steps identify each vertex.
A terminal may have several different paths ending at it, but the uniqueness
of its immediate supplier determines every step in the reverse direction. -/
theorem count_by_terminal {E Z : Finset ℕ} {D : ℕ}
    (unique : ∀ x∈E, ∀ y∈E, ∀ r∈E, r∣x+1 → r∣y+1 → x=y)
    (reach : ∀ x∈E, ∃ z∈Z, ∃ k≤D, ∃ u : ℕ → ℕ, u 0=z ∧ u k=x ∧
      ∀ i<k, u i∈E ∧ u (i+1)∈E ∧ u i∣u (i+1)+1) :
    E.card ≤ Z.card*(D+1) := by
  classical
  choose! root hr depth hd chain start finish edges using reach
  let label (x : ℕ) := (root x,depth x)
  have into (x : ℕ) (hx : x∈E) : label x∈Z ×ˢ range (D+1) :=
    mem_product.mpr ⟨hr x hx,mem_range.mpr (Nat.lt_succ_of_le (hd x hx))⟩
  have inj : Set.InjOn label E := by
    intro x hx y hy eq
    have sameRoot := congrArg Prod.fst eq
    have sameDepth := congrArg Prod.snd eq
    change root x=root y at sameRoot
    change depth x=depth y at sameDepth
    have same (i : ℕ) (le : i≤depth x) : chain x i=chain y i := by
      induction i with
      | zero => exact (start x hx).trans (sameRoot.trans (start y hy).symm)
      | succ i ih =>
        have lt : i<depth x := le
        obtain ⟨r,xc,dx⟩ := edges x hx i lt
        obtain ⟨_,yc,dy⟩ := edges y hy i (sameDepth ▸ lt)
        rw [←ih lt.le] at dy
        exact unique _ xc _ yc _ r dx dy
    exact (finish x hx).symm.trans ((same _ le_rfl).trans (sameDepth.symm ▸ finish y hy))
  simpa using card_le_card_of_injOn label into inj

/-- Distinct terminals that use an available core prime consume distinct primes. -/
theorem count_anchored {E Z B : Finset ℕ} (sub : Z⊆E)
    (unique : ∀ x∈E, ∀ y∈E, ∀ r∈B, r∣x+1 → r∣y+1 → x=y) :
    Z.card ≤ (Z.filter (fun x => ∀ b∈B, ¬b∣x+1)).card + B.card := by
  classical
  let U := Z.filter (fun x => ∀ b∈B, ¬b∣x+1)
  let W := Z\U
  have us : U⊆Z := filter_subset _ _
  have use (x : ℕ) (hx : x∈W) : ∃ b∈B,b∣x+1 := by
    by_contra! no
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
  choose! target ht edge using use
  have inj : Set.InjOn target W := by
    intro x hx y hy eq
    have dy := edge y hy
    rw [←eq] at dy
    exact unique x (sub (mem_sdiff.mp hx).1) y (sub (mem_sdiff.mp hy).1) _
      (ht x hx) (edge x hx) dy
  have cap := card_le_card_of_injOn target (fun x hx => ht x hx) inj
  have part : W.card+U.card=Z.card := card_sdiff_add_card_eq_card us
  change Z.card≤U.card+B.card
  omega

/-- Fixed-cardinality finiteness converts a bound on the exterior and repeated
prime counts into a single bound on the binary exponent. -/
theorem exponent_from_count (M : ℕ) : ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.primeFactors.card≤M → padicValNat 2 n≤A := by
  have finite := (Set.finite_Iic M).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,upper⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A,fun n hn bound => upper ?_⟩
  apply Set.mem_image_of_mem
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,bound,hn,rfl⟩

-- uses note #257259
-- uses note #257262
/-- The factor 20 from the ordinary prime 19 has already consumed the unique 5. -/
theorem exponent_mod_four {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀ p∈S,128≤p)
    (h19 : 19∣n) (hq : 3967∣n) : n.factorization 3967%4≠2 := by
  have nsq {p : ℕ} (pp : p.Prime) (p2 : p≠2) (lt : p<128) : ¬p^2∣n :=
    fun sq => (Nat.not_le_of_lt lt) (large p ((supp p).mpr ⟨pp,p2,sq⟩))
  have simple19 : n.factorization 19=1 := by
    have pos := (show Nat.Prime 19 by norm_num).factorization_pos_of_dvd hn.2.ne' h19
    have not2 := mt ((show Nat.Prime 19 by norm_num).pow_dvd_iff_le_factorization hn.2.ne').mpr
      (nsq (by norm_num : Nat.Prime 19) (by decide) (by decide))
    omega
  intro rem
  let e := n.factorization 3967
  have rep : e=4*(e/4)+2 := by change e%4=2 at rem; omega
  have cycle : 3967^4 ≡ 1 [MOD 5] := by decide
  have power : 3967^e ≡ 3967^2 [MOD 5] := by
    rw [rep,pow_add,pow_mul]
    simpa only [one_pow,one_mul] using (cycle.pow (e/4)).mul (Nat.ModEq.refl (3967^2))
  have hit : 5∣1+3967^e := Nat.dvd_of_mod_eq_zero
    ((Nat.ModEq.refl 1).add power |>.trans (by decide : 1+3967^2 ≡ 0 [MOD 5]))
  have member {p : ℕ} (pp : p.Prime) (pd : p∣n) : p∈n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩
  exact exclusive hn (by norm_num : Nat.Prime 5) (by decide)
    (nsq (by norm_num : Nat.Prime 5) (by decide) (by decide))
    (member (by norm_num : Nat.Prime 3967) hq) (member (by norm_num : Nat.Prime 19) h19)
    (by decide) (by rw [simple19]; decide) hit

/-- A simple prime outside the reverse edge has a unique supplier distinct from 3967. -/
theorem external_source {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (p2 : p≠2) (one : n.factorization p=1)
    (no : ¬p∣3967^n.factorization 3967+1) :
    ∃! x : ℕ,x∈n.primeFactors ∧ x≠3967 ∧ p∣1+x^n.factorization x := by
  have pd : p∣n := Nat.dvd_of_factorization_pos (by omega)
  have total : p∣∏ x∈n.primeFactors,(1+x^n.factorization x) := by
    rw [prod_eq_two_mul hn]
    exact pd.mul_left 2
  obtain ⟨x,hx,hit⟩ := (pp.prime.dvd_finsetProd_iff _).mp total
  have sq : ¬p^2∣n := fun h => by have := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp h; omega
  refine ⟨x,⟨hx,fun eq => no (by simpa [eq,Nat.add_comm] using hit),hit⟩,?_⟩
  rintro y ⟨hy,_,hyhit⟩
  by_contra diff
  exact exclusive hn pp p2 sq hy hx diff hit hyhit

/-- An odd target divides half the shift of its ordinary supplier. Consequently
the supplier exceeds the target and ordinary paths are acyclic. -/
theorem double_step {x r : ℕ} (xp : x.Prime) (x2 : x≠2) (rp : r.Prime) (r2 : r≠2)
    (edge : r∣x+1) : 2*r≤x+1 := by
  have div2 := even_iff_two_dvd.mp (xp.odd_of_ne_two x2).add_one
  have cop := (Nat.coprime_primes Nat.prime_two rp).mpr (Ne.symm r2)
  exact Nat.le_of_dvd (Nat.succ_pos _) (cop.mul_dvd_of_dvd_of_dvd div2 edge)

/-- Every exterior prime can be reached from a terminal. The open path question
only concerns a uniform length bound. -/
theorem terminal_reachable (E : Finset ℕ) (pr : ∀ x∈E,x.Prime ∧ x≠2) :
    let Z := E.filter (fun x => ∀ r∈E,¬r∣x+1)
    ∀ x∈E,∃ z∈Z,∃ k : ℕ,∃ u : ℕ → ℕ,u 0=z ∧ u k=x ∧
      ∀ i<k,u i∈E ∧ u (i+1)∈E ∧ u i∣u (i+1)+1 := by
  dsimp only
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases tem : ∀ r∈E,¬r∣x+1
    · exact ⟨x,mem_filter.mpr ⟨hx,tem⟩,0,fun _ => x,rfl,rfl,by omega⟩
    push Not at tem
    obtain ⟨r,hr,edge⟩ := tem
    have two := double_step (pr x hx).1 (pr x hx).2 (pr r hr).1 (pr r hr).2 edge
    have lt : r<x := by have := (pr r hr).1.two_le; omega
    obtain ⟨z,hz,k,u,start,finish,edges⟩ := ih r lt hr
    let v := fun i : ℕ => if i≤k then u i else x
    refine ⟨z,hz,k+1,v,by simpa [v] using start,by simp [v],?_⟩
    intro i ile
    by_cases b : i<k
    · simpa [v,b.le,Nat.succ_le_of_lt b] using edges i b
    · have eq : i=k := by omega
      subst i
      simpa [v,finish] using And.intro hr (And.intro hx edge)

private theorem shift_target {n x p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xp : x.Prime) (xd : x∣n) (pp : p.Prime) (p2 : p≠2)
    (hit : p∣1+x^n.factorization x) : p∣n := by
  have mem := Nat.mem_primeFactors.mpr ⟨xp,xd,hn.2.ne'⟩
  have d := hit.trans (Finset.dvd_prod_of_mem (fun r : ℕ => 1+r^n.factorization r) mem)
  rw [prod_eq_two_mul hn] at d
  exact (pp.dvd_mul.mp d).resolve_left (fun bad => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp bad))

private theorem simple_outside {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (pp : p.Prime) (p2 : p≠2)
    (pd : p∣n) (outside : p∉S) : n.factorization p=1 := by
  have pos := pp.factorization_pos_of_dvd hn.2.ne' pd
  have upper : ¬2≤n.factorization p := fun ge =>
    outside ((supp p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr ge⟩)
  omega

private theorem forced_repeat {n p s c : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (cp : c.Prime) (c2 : c≠2)
    (csq : ¬c^2∣n) (sm : s∈n.primeFactors) (spent : c∣1+s^n.factorization s)
    (pp : p.Prime) (p2 : p≠2) (pd : p∣n) (ps : p≠s) (edge : c∣p+1) : p∈S := by
  by_contra outside
  have sp := simple_outside hn supp pp p2 pd outside
  exact exclusive hn cp c2 csq (Nat.mem_primeFactors.mpr ⟨pp,pd,hn.2.ne'⟩) sm ps spent
    (by simpa only [sp,pow_one,Nat.add_comm 1] using edge)

/-- The binary component has a repeated prime two modulo three in the Fermat
number indexed by the dyadic valuation of its exponent. -/
theorem fermat_anchor {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀ p∈S,128≤p)
    (ap : 0<padicValNat 2 n) (four : 4∣padicValNat 2 n) (h5 : 5∣n) :
    ∃ k : ℕ,∃ p∈S,p%3=2 ∧ p∣Nat.fermatNumber k := by
  let a := padicValNat 2 n
  let k := a.factorization 2
  let u := a/2^k
  have kp : 2≤k := (Nat.prime_two.pow_dvd_iff_le_factorization ap.ne').mp four
  have uo : Odd u := Nat.not_even_iff_odd.mp (fun h =>
    Nat.not_dvd_ordCompl Nat.prime_two ap.ne' (even_iff_two_dvd.mp h))
  have shape : 2^k*u=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have mod3 : Nat.fermatNumber k % 3=2 := by
    obtain ⟨i,ki⟩ : ∃ i,k=i+1 := ⟨k-1,by omega⟩
    rw [ki]
    have hh : 2^(2^(i+1))%3=1 := by rw [pow_succ',pow_mul,Nat.pow_mod]; norm_num
    unfold Nat.fermatNumber
    omega
  obtain ⟨p,pp,hit,p3⟩ := exists_prime_mod3 _ mod3
  have p2 : p≠2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr (Nat.odd_fermatNumber k)) (even_iff_two_dvd.mpr hit)
  have p5 : p≠5 := by
    rintro rfl
    have cop := Nat.coprime_fermatNumber_fermatNumber (by omega : 1≠k)
    rw [Nat.fermatNumber_one] at cop
    exact ((show Nat.Prime 5 by norm_num).coprime_iff_not_dvd.mp cop) hit
  have seed : Nat.fermatNumber k∣2^a+1 := by
    have d := uo.nat_add_dvd_pow_add_pow ((2:ℕ)^(2^k)) 1
    rwa [one_pow,←pow_mul,shape] at d
  have two : 2∣n := Nat.dvd_of_factorization_pos (by
    simpa only [Nat.factorization_def n Nat.prime_two] using ap.ne')
  have pd := shift_target hn Nat.prime_two two pp p2 (by
    rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1]
    exact hit.trans seed)
  have small {x : ℕ} (lt : x<128) : x∉S := fun h => lt.not_ge (large x h)
  have simple5 := simple_outside hn supp (by norm_num : Nat.Prime 5) (by decide) h5 (small (by decide))
  have ns3 : ¬3^2∣n := fun hh => small (by decide : 3<128) ((supp 3).mpr ⟨by norm_num,by decide,hh⟩)
  have repeated := forced_repeat hn supp (by norm_num : Nat.Prime 3) (by decide) ns3
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 5),h5,hn.2.ne'⟩)
    (by rw [simple5]; decide) pp p2 pd p5 (by omega)
  exact ⟨k,p,repeated,p3,hit⟩

/-- A prime whose binary order has a nontrivial odd part divides no Fermat number. -/
theorem excludes_fermat {p b v : ℕ} (pp : p.Prime) (p2 : p≠2)
    (shape : p-1=2^b*v) (vo : Odd v) (certificate : (2:ZMod p)^(2^b:ℕ)≠1)
    (k : ℕ) : ¬p∣Nat.fermatNumber k := by
  intro hit
  let : Fact p.Prime := ⟨pp⟩
  have neg : (2:ZMod p)^(2^k : ℕ) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr hit
    unfold Nat.fermatNumber at z
    push_cast at z
    linear_combination z
  have dh : orderOf (2:ZMod p) ∣ 2^(k+1) := by
    apply orderOf_dvd_iff_pow_eq_one.mpr
    rw [pow_succ,pow_mul,neg,neg_one_sq]
  have nz : (2:ZMod p)≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2 p).mp z
    exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have dp := ZMod.orderOf_dvd_card_sub_one nz
  rw [shape] at dp
  have cop := (vo.coprime_two_left.pow_left (k+1)).of_dvd_left dh
  exact certificate (orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_right dp))

-- The midpoint test and two factors at level eight occur in PR #69081.
-- PR #43509 excludes level ten using the same three forced repeated primes.
private theorem residue_factor {b e d q : ℕ} (hr : e%(2*d)=d)
    (hm : (b:ZMod q)^d = -1) : q∣1+b^e := by
  have he := Nat.mod_add_div e (2*d)
  rw [hr] at he
  have hsq : (b:ZMod q)^(2*d)=1 := by rw [Nat.mul_comm 2 d,pow_mul,hm]; ring
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  conv_lhs => rw [←he,pow_add,pow_mul]
  rw [hm,hsq,one_pow,mul_one]
  simp

-- Lucas certification from the merged 3967 component sieve.
private lemma certify_prime {p a : ℕ} (fs : List (ℕ × ℕ))
    (hprod : (fs.map (fun f => f.1 ^ f.2)).prod = p - 1)
    (hprimes : ∀ f ∈ fs, Nat.Prime f.1) (hall : (a : ZMod p) ^ (p - 1) = 1)
    (htest : ∀ f ∈ fs, (a : ZMod p) ^ ((p - 1) / f.1) ≠ 1) : p.Prime := by
  apply lucas_primality p (a : ZMod p) hall
  intro q hq hd
  rw [← hprod] at hd
  obtain ⟨v, hv, hqv⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
  exact (Nat.prime_dvd_prime_iff_eq hq (hprimes f hf)).mp (hq.dvd_of_dvd_pow hqv) ▸ htest f hf

private theorem prime_147097 : Nat.Prime 147097 := by
  apply certify_prime (a:=5) [(2,3),(3,4),(227,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> norm_num only [Prod.fst,Nat.reduceSub,Nat.reduceDiv] <;>
      reduce_mod_char <;> decide

private theorem prime_13313 : Nat.Prime 13313 := by
  apply certify_prime (a:=3) [(2,10),(13,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> norm_num only [Prod.fst,Nat.reduceSub,Nat.reduceDiv] <;>
      reduce_mod_char <;> decide

private theorem prime_1372673 : Nat.Prime 1372673 := by
  apply certify_prime (a:=3) [(2,9),(7,1),(383,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> norm_num only [Prod.fst,Nat.reduceSub,Nat.reduceDiv] <;>
      reduce_mod_char <;> decide

private theorem prime_150627329 : Nat.Prime 150627329 := by
  apply certify_prime (a:=3) [(2,10),(147097,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · norm_num
    · exact prime_147097
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl <;> norm_num only [Prod.fst,Nat.reduceSub,Nat.reduceDiv] <;>
      reduce_mod_char <;> decide

private theorem prime_61441 : Nat.Prime 61441 := by
  apply certify_prime (a:=17) [(2,12),(3,1),(5,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl <;> norm_num only [Prod.fst,Nat.reduceSub,Nat.reduceDiv] <;>
      reduce_mod_char <;> decide

private theorem prime_46491649 : Nat.Prime 46491649 := by
  apply certify_prime (a:=11) [(2,11),(3,1),(7,1),(23,1),(47,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst,Nat.reduceSub,Nat.reduceDiv] <;>
      reduce_mod_char <;> decide

private theorem prime_77670401 : Nat.Prime 77670401 := by
  apply certify_prime (a:=3) [(2,11),(5,2),(37,1),(41,1)] (by decide)
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · norm_num only [Nat.reduceSub]
    reduce_mod_char
  · intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl|rfl <;> norm_num only [Prod.fst,Nat.reduceSub,Nat.reduceDiv] <;>
      reduce_mod_char <;> decide

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
/-- Both the 256 and the 1024 residue would use four repeated-prime slots
without leaving a possible Fermat divisor two modulo three. -/
theorem forbidden_levels {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (large : ∀ p∈S,128≤p)
    (ap : 0<padicValNat 2 n) (four : 4∣padicValNat 2 n) (h5 : 5∣n) (h19 : 19∣n)
    (no991 : ¬991∣n) (qS : 3967∈S) (cap : S.card≤4) :
    let e := n.factorization 3967
    e%512≠256 ∧ e%2048≠1024 := by
  let e := n.factorization 3967
  change e%512≠256 ∧ e%2048≠1024
  obtain ⟨k,z,zm,z3,zh⟩ := fermat_anchor hn supp large ap four h5
  have small {p : ℕ} (lt : p<128) : p∉S := fun mem => lt.not_ge (large p mem)
  have nsq {p : ℕ} (pp : p.Prime) (p2 : p≠2) (lt : p<128) : ¬p^2∣n :=
    fun sq => small lt ((supp p).mpr ⟨pp,p2,sq⟩)
  have f5 := simple_outside hn supp (by norm_num : Nat.Prime 5) (by decide) h5 (small (by decide))
  have f19 := simple_outside hn supp (by norm_num : Nat.Prime 19) (by decide) h19 (small (by decide))
  have qd : 3967∣n := (dvd_pow_self 3967 (by decide : 2≠0)).trans ((supp _).mp qS).2.2
  have support {p d : ℕ} (pp : p.Prime) (p2 : p≠2) (rem : e%(2*d)=d)
      (certificate : (3967:ZMod p)^d = -1) : p∣n :=
    shift_target hn (by norm_num : Nat.Prime 3967) qd pp p2 (residue_factor rem certificate)
  have from3 {p : ℕ} (pp : p.Prime) (p2 : p≠2) (p5 : p≠5) (pd : p∣n)
      (edge : 3∣p+1) : p∈S := forced_repeat hn supp (by norm_num : Nat.Prime 3) (by decide)
    (nsq (by norm_num) (by decide) (by decide))
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 5),h5,hn.2.ne'⟩)
    (by rw [f5]; decide) pp p2 pd p5 edge
  have from5 {p : ℕ} (pp : p.Prime) (p2 : p≠2) (p19 : p≠19) (pd : p∣n)
      (edge : 5∣p+1) : p∈S := forced_repeat hn supp (by norm_num : Nat.Prime 5) (by decide)
    (nsq (by norm_num) (by decide) (by decide))
    (Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 19),h19,hn.2.ne'⟩)
    (by rw [f19]; decide) pp p2 pd p19 edge
  have cover (V : Finset ℕ) (vc : V.card=4) (sub : V⊆S) : z∈V := by
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    exact eq ▸ zm
  constructor
  · intro rem
    have p1 : Nat.Prime 13313 := prime_13313
    have p2 : Nat.Prime 1372673 := prime_1372673
    have p3 : Nat.Prime 150627329 := prime_150627329
    have x1 := from3 p1 (by decide) (by decide) (support p1 (by decide) (d:=256) rem (by reduce_mod_char)) (by decide)
    have x2 := from3 p2 (by decide) (by decide) (support p2 (by decide) (d:=256) rem (by reduce_mod_char)) (by decide)
    have x3 := from3 p3 (by decide) (by decide) (support p3 (by decide) (d:=256) rem (by reduce_mod_char)) (by decide)
    have whereZ := cover {3967,13313,1372673,150627329} (by decide +kernel) (by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> assumption)
    simp only [mem_insert,mem_singleton] at whereZ
    rcases whereZ with rfl|rfl|rfl|rfl
    · exact (by decide : 3967%3≠2) z3
    · exact excludes_fermat p1 (by decide) (b:=10) (v:=13) (by decide) (by decide) (by reduce_mod_char; decide) k zh
    · exact excludes_fermat p2 (by decide) (b:=9) (v:=2681) (by decide) (by decide) (by reduce_mod_char; decide) k zh
    · exact excludes_fermat p3 (by decide) (b:=10) (v:=147097) (by decide) (by decide) (by reduce_mod_char; decide) k zh
  · intro rem
    have p1 : Nat.Prime 61441 := prime_61441
    have p2 : Nat.Prime 46491649 := prime_46491649
    have p3 : Nat.Prime 77670401 := prime_77670401
    have d1 := support p1 (by decide) (d:=1024) rem (by reduce_mod_char)
    have x1 : 61441∈S := by
      by_contra off
      have f := simple_outside hn supp p1 (by decide) d1 off
      exact no991 (shift_target hn p1 d1 (by norm_num : Nat.Prime 991) (by decide) (by rw [f]; decide))
    have x2 := from5 p2 (by decide) (by decide) (support p2 (by decide) (d:=1024) rem (by reduce_mod_char)) (by decide)
    have x3 := from3 p3 (by decide) (by decide) (support p3 (by decide) (d:=1024) rem (by reduce_mod_char)) (by decide)
    have whereZ := cover {3967,61441,46491649,77670401} (by decide +kernel) (by
      intro r hr
      simp only [mem_insert,mem_singleton] at hr
      rcases hr with rfl|rfl|rfl|rfl <;> assumption)
    simp only [mem_insert,mem_singleton] at whereZ
    rcases whereZ with rfl|rfl|rfl|rfl
    · exact (by decide : 3967%3≠2) z3
    · exact (by decide : 61441%3≠2) z3
    · exact (by decide : 46491649%3≠2) z3
    · exact excludes_fermat p3 (by decide) (b:=11) (v:=37925) (by decide) (by decide) (by reduce_mod_char; decide) k zh

/-- Every supplier charges at least one unit to the exact incoming valuation. -/
theorem supplier_count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
    3967^n.factorization 3967 ∣ ∏ p∈D,(p+1) → D.card≤n.factorization 3967 := by
  dsimp only
  let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
  intro supply
  calc
    D.card = ∑ _∈D,1 := card_eq_sum_ones D
    _ ≤ ∑ p∈D,(p+1).factorization 3967 := by
      apply Finset.sum_le_sum
      intro p hp
      exact (show Nat.Prime 3967 by norm_num).factorization_pos_of_dvd
        (Nat.succ_ne_zero _) (mem_filter.mp hp).2.2
    _ = _ := full_weight hn supply

/-- A terminal with an odd ordinary factor in its shift uses a small prime or an
incoming 3967-supplier. Simplicity makes this charge injective. The other terminals
have shifts supported on 2 and the repeated primes. -/
theorem count_exterior {n K e T L : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (supp : ∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (K2 : 2≤K) :
    let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
    let E := n.primeFactors.filter fun p => K<p ∧ n.factorization p=1 ∧ ¬3967∣p+1
    let Z := E.filter (fun p => ∀ r∈E,¬r∣p+1)
    D.card≤e →
    (E.filter (fun p => (p+1).primeFactors ⊆ insert 2 S)).card≤T →
    (∀ p∈E,∃ z∈Z,∃ k≤L,∃ u : ℕ → ℕ,u 0=z ∧ u k=p ∧
      ∀ i<k,u i∈E ∧ u (i+1)∈E ∧ u i∣u (i+1)+1) →
    n.primeFactors.card≤K+1+S.card+e+(T+(K+1+e))*(L+1) := by
  dsimp only
  let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
  let E := n.primeFactors.filter fun p => K<p ∧ n.factorization p=1 ∧ ¬3967∣p+1
  let Z := E.filter (fun p => ∀ r∈E,¬r∣p+1)
  let B := ((range (K+1)) ∪ D).filter fun r => r∈n.primeFactors ∧ r≠2 ∧ n.factorization r=1
  intro dcount smooth paths
  have bbound : B.card≤K+1+e := by
    have a := (card_le_card (filter_subset _ _) : B.card≤(range (K+1)∪D).card)
    have b := card_union_le (range (K+1)) D
    rw [card_range] at b
    exact a.trans (b.trans (Nat.add_le_add_left dcount _))
  have one (p : ℕ) (hp : p∈n.primeFactors) (p2 : p≠2) (ns : p∉S) :
      n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have small : ¬2≤n.factorization p := fun ge =>
      ns ((supp p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').mpr ge⟩)
    omega
  have unique (x : ℕ) (hx : x∈E) (y : ℕ) (hy : y∈E) (r : ℕ)
      (rm : r∈n.primeFactors ∧ r≠2 ∧ n.factorization r=1)
      (dx : r∣x+1) (dy : r∣y+1) : x=y := by
    obtain ⟨xm,_,sx,_⟩ := mem_filter.mp hx
    obtain ⟨ym,_,sy,_⟩ := mem_filter.mp hy
    have rp := Nat.prime_of_mem_primeFactors rm.1
    have ns : ¬r^2∣n := fun hh => by
      have le := (rp.pow_dvd_iff_le_factorization hn.2.ne').mp hh
      rw [rm.2.2] at le
      omega
    by_contra diff
    exact exclusive hn rp rm.2.1 ns xm ym diff
      (by simpa only [sy,pow_one,Nat.add_comm 1] using dy)
      (by simpa only [sx,pow_one,Nat.add_comm 1] using dx)
  have split := count_anchored (E:=E) (Z:=Z) (B:=B) (filter_subset ..)
    (fun x hx y hy r hr => unique x hx y hy r (mem_filter.mp hr).2)
  have clean : Z.filter (fun x => ∀ r∈B,¬r∣x+1) ⊆
      E.filter (fun x => (x+1).primeFactors ⊆ insert 2 S) := by
    intro x hx
    obtain ⟨xz,missB⟩ := mem_filter.mp hx
    obtain ⟨xm,missE⟩ := mem_filter.mp xz
    refine mem_filter.mpr ⟨xm,?_⟩
    intro r hr
    rw [mem_insert]
    by_contra! neither
    obtain ⟨r2,ns⟩ := neither
    have rp := Nat.prime_of_mem_primeFactors hr
    have edge := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨xn,_,sx,_⟩ := mem_filter.mp xm
    have shift : x+1∣2*n := by
      rw [←prod_eq_two_mul hn]
      have part := Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) xn
      simpa only [sx,pow_one,Nat.add_comm 1 x] using part
    have rn : r∣n := (rp.dvd_mul.mp (edge.trans shift)).resolve_left
      (fun d => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d))
    have rm := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
    have sr := one r rm r2 ns
    have eligible : r∈range (K+1)∪D := by
      by_cases low : r<K+1
      · exact mem_union_left _ (mem_range.mpr low)
      by_cases send : 3967∣r+1
      · exact mem_union_right _ (mem_filter.mpr ⟨rm,sr,send⟩)
      exact False.elim (missE r (mem_filter.mpr ⟨rm,by omega,sr,send⟩) edge)
    exact missB r (mem_filter.mpr ⟨eligible,rm,r2,sr⟩) edge
  have zcap : Z.card≤T+(K+1+e) :=
    split.trans (Nat.add_le_add ((card_le_card clean).trans smooth) bbound)
  have ecap := count_by_terminal (E:=E) (Z:=Z) (D:=L)
    (fun x hx y hy r hr => by
      obtain ⟨rm,high,sr,_⟩ := mem_filter.mp hr
      exact unique x hx y hy r ⟨rm,by omega,sr⟩) paths
  have cover : n.primeFactors ⊆ ((range (K+1) ∪ S) ∪ D) ∪ E := by
    intro r hr
    by_cases low : r<K+1
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_range.mpr low)))
    by_cases repeated : r∈S
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ repeated))
    have sr := one r hr (by omega) repeated
    by_cases edge : 3967∣r+1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr,sr,edge⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hr,by omega,sr,edge⟩)
  have sub := (card_le_card cover).trans (card_union_le _ _)
  have small := (card_union_le (range (K+1)∪S) D).trans
    (Nat.add_le_add (card_union_le (range (K+1)) S) dcount)
  rw [card_range] at small
  exact sub.trans (Nat.add_le_add small (ecap.trans (Nat.mul_le_mul_right _ zcap)))

end ReciprocalSuppliers

open ReciprocalSuppliers

/-- Bound the total 3967-adic weight of ordinary shifts with an additional odd prime factor. -/
def H1 : Prop :=
  let valid (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let v := n.factorization
    let D := n.primeFactors.filter fun p => v p=1 ∧ 3967∣p+1
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (v z)) ∧
    4∣a ∧ 16∣a ∧ a%64≠32 ∧
    (∀ p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∣n) ∧
    (∀ q : ℕ,q.Prime → q∣n → q<152 → q∈({2,3,5,7,19,31}:Finset ℕ)) ∧
    (∀ p∈({433,991,1213,1783}:Finset ℕ),¬p∣n) ∧
    (64∣a ∨ a%32=16 ∧ 65537∣n ∧ 0<v 65537 ∧ 128∣v 65537) ∧
    3967∈S ∧ S.card≤4 ∧ a%4096≠2048 ∧ a%8192≠4096 ∧ v 7933=1 ∧ v 8191=1 ∧ 2≤S.card ∧
    v 3967%4≠2 ∧ v 3967%512≠256 ∧ v 3967%2048≠1024 ∧
    (3967^(v 3967)∣∏ p∈D,(p+1)) ∧ ∃ p,p.Prime ∧ 126943≤p ∧ v p=1 ∧ 3967∣p+1
  ∃ B : ℕ,∀ (n : ℕ) (S : Finset ℕ),valid n S →
    let w := fun p : ℕ => (p+1).factorization 3967
    let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
    let P := D.filter fun p => p+1=2^((p+1).factorization 2)*3967^(w p)
    (∑ p∈D \ P,w p)≤B

/-- Bound the total weight of pure shifts whose ordinary prime is supplied externally. -/
def H2 : Prop :=
  let valid (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let v := n.factorization
    let D := n.primeFactors.filter fun p => v p=1 ∧ 3967∣p+1
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (v z)) ∧
    4∣a ∧ 16∣a ∧ a%64≠32 ∧
    (∀ p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∣n) ∧
    (∀ q : ℕ,q.Prime → q∣n → q<152 → q∈({2,3,5,7,19,31}:Finset ℕ)) ∧
    (∀ p∈({433,991,1213,1783}:Finset ℕ),¬p∣n) ∧
    (64∣a ∨ a%32=16 ∧ 65537∣n ∧ 0<v 65537 ∧ 128∣v 65537) ∧
    3967∈S ∧ S.card≤4 ∧ a%4096≠2048 ∧ a%8192≠4096 ∧ v 7933=1 ∧ v 8191=1 ∧ 2≤S.card ∧
    v 3967%4≠2 ∧ v 3967%512≠256 ∧ v 3967%2048≠1024 ∧
    (3967^(v 3967)∣∏ p∈D,(p+1)) ∧ ∃ p,p.Prime ∧ 126943≤p ∧ v p=1 ∧ 3967∣p+1
  ∃ B : ℕ,∀ (n : ℕ) (S : Finset ℕ),valid n S →
    let w := fun p : ℕ => (p+1).factorization 3967
    let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
    let P := D.filter fun p => p+1=2^((p+1).factorization 2)*3967^(w p)
    let I := P.filter fun p => p∣3967^n.factorization 3967+1
    (∑ p∈P \ I,w p)≤B

/-- At each fixed exponent, bound the exterior ordinary primes whose shifts use only 2 and repeated primes. -/
def H3 : Prop :=
  let valid (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let v := n.factorization
    let D := n.primeFactors.filter fun p => v p=1 ∧ 3967∣p+1
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (v z)) ∧
    4∣a ∧ 16∣a ∧ a%64≠32 ∧
    (∀ p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∣n) ∧
    (∀ q : ℕ,q.Prime → q∣n → q<152 → q∈({2,3,5,7,19,31}:Finset ℕ)) ∧
    (∀ p∈({433,991,1213,1783}:Finset ℕ),¬p∣n) ∧
    (64∣a ∨ a%32=16 ∧ 65537∣n ∧ 0<v 65537 ∧ 128∣v 65537) ∧
    3967∈S ∧ S.card≤4 ∧ a%4096≠2048 ∧ a%8192≠4096 ∧ v 7933=1 ∧ v 8191=1 ∧ 2≤S.card ∧
    v 3967%4≠2 ∧ v 3967%512≠256 ∧ v 3967%2048≠1024 ∧
    (3967^(v 3967)∣∏ p∈D,(p+1)) ∧ ∃ p,p.Prime ∧ 126943≤p ∧ v p=1 ∧ 3967∣p+1
  ∀ e : ℕ,∃ B : ℕ,∀ (n : ℕ) (S : Finset ℕ),valid n S → n.factorization 3967=e →
    let E := n.primeFactors.filter fun p => 3967^e+1<p ∧ n.factorization p=1 ∧ ¬3967∣p+1
    (E.filter (fun p => (p+1).primeFactors ⊆ insert 2 S)).card≤B

/-- At each fixed exponent, bound the length of a shortest ordinary supplier path from a terminal. -/
def H4 : Prop :=
  let valid (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let v := n.factorization
    let D := n.primeFactors.filter fun p => v p=1 ∧ 3967∣p+1
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (v z)) ∧
    4∣a ∧ 16∣a ∧ a%64≠32 ∧
    (∀ p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∣n) ∧
    (∀ q : ℕ,q.Prime → q∣n → q<152 → q∈({2,3,5,7,19,31}:Finset ℕ)) ∧
    (∀ p∈({433,991,1213,1783}:Finset ℕ),¬p∣n) ∧
    (64∣a ∨ a%32=16 ∧ 65537∣n ∧ 0<v 65537 ∧ 128∣v 65537) ∧
    3967∈S ∧ S.card≤4 ∧ a%4096≠2048 ∧ a%8192≠4096 ∧ v 7933=1 ∧ v 8191=1 ∧ 2≤S.card ∧
    v 3967%4≠2 ∧ v 3967%512≠256 ∧ v 3967%2048≠1024 ∧
    (3967^(v 3967)∣∏ p∈D,(p+1)) ∧ ∃ p,p.Prime ∧ 126943≤p ∧ v p=1 ∧ 3967∣p+1
  ∀ e : ℕ,∃ B : ℕ,∀ (n : ℕ) (S : Finset ℕ),valid n S → n.factorization 3967=e →
    let E := n.primeFactors.filter fun p => 3967^e+1<p ∧ n.factorization p=1 ∧ ¬3967∣p+1
    let Z := E.filter (fun p => ∀ r∈E,¬r∣p+1)
    ∀ p∈E,∃ z∈Z,∃ k≤B,∃ u : ℕ → ℕ,u 0=z ∧ u k=p ∧
      ∀ i<k,u i∈E ∧ u (i+1)∈E ∧ u i∣u (i+1)+1

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.H1 := by
  intro mixed external terminals paths
  obtain ⟨M,hm⟩ := mixed
  obtain ⟨J,hj⟩ := external
  choose T ht using terminals
  choose L hl using paths
  let U := 512*(M+J)/501
  let C (e : ℕ) := let K := 3967^e+1; K+1+4+e+(T e+(K+1+e))*(L e+1)
  let bound := (range (U+1)).sup C
  obtain ⟨A,hA⟩ := exponent_from_count bound
  refine ⟨A,?_⟩
  intro n hn nonsq S supp sizes thin four three five seven nineteen supers sixteen rem64
    thirtyone cut p607 p223 no433 no991 no1213 no1783 q dyadic qmem nS gap1 gap2
    v7933 v8191 rank supply second
  have fixed : ∀ p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∣n := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have small (r : ℕ) (rp : r.Prime) (rd : r∣n) (lt : r<152) :
      r∈({2,3,5,7,19,31}:Finset ℕ) := by
    simpa only [mem_insert,mem_singleton] using cut r rp rd lt
  have missing : ∀ p∈({433,991,1213,1783}:Finset ℕ),¬p∣n := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption
  have ap : 0<padicValNat 2 n := by
    by_contra! h
    have az : padicValNat 2 n=0 := Nat.eq_zero_of_le_zero h
    obtain ⟨⟨z,hz,dz,_⟩,_⟩ := supers S (fun _ hx => hx)
      (fun z hz => ⟨((supp z).mp hz).1,sizes z hz⟩) thin
    rw [az,pow_zero] at dz
    have le := Nat.le_of_dvd (by decide : 0<1+1) dz
    exact (Nat.not_le_of_lt (by decide : 2<128)) ((sizes z hz).1.trans le)
  have no := exponent_mod_four hn supp (fun z hz => (sizes z hz).1) nineteen q
  have levels := forbidden_levels hn supp (fun z hz => (sizes z hz).1) ap four five nineteen no991 qmem nS
  let valid (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let v := n.factorization
    let D := n.primeFactors.filter fun p => v p=1 ∧ 3967∣p+1
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,128≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (v z)) ∧
    4∣a ∧ 16∣a ∧ a%64≠32 ∧
    (∀ p∈({3,5,7,19,31,223,607,3967}:Finset ℕ),p∣n) ∧
    (∀ q : ℕ,q.Prime → q∣n → q<152 → q∈({2,3,5,7,19,31}:Finset ℕ)) ∧
    (∀ p∈({433,991,1213,1783}:Finset ℕ),¬p∣n) ∧
    (64∣a ∨ a%32=16 ∧ 65537∣n ∧ 0<v 65537 ∧ 128∣v 65537) ∧
    3967∈S ∧ S.card≤4 ∧ a%4096≠2048 ∧ a%8192≠4096 ∧ v 7933=1 ∧ v 8191=1 ∧ 2≤S.card ∧
    v 3967%4≠2 ∧ v 3967%512≠256 ∧ v 3967%2048≠1024 ∧
    (3967^(v 3967)∣∏ p∈D,(p+1)) ∧ ∃ p,p.Prime ∧ 126943≤p ∧ v p=1 ∧ 3967∣p+1
  have good : valid n S := ⟨hn,nonsq,supp,sizes,thin,supers,four,sixteen,rem64,
    fixed,small,missing,dyadic,qmem,nS,gap1,gap2,v7933,v8191,rank,no,levels.1,levels.2,supply,second⟩
  let e := n.factorization 3967
  let w := fun p : ℕ => (p+1).factorization 3967
  let D := n.primeFactors.filter fun p => n.factorization p=1 ∧ 3967∣p+1
  let P := D.filter fun p => p+1=2^((p+1).factorization 2)*3967^(w p)
  let I := P.filter fun p => p∣3967^e+1
  have ep : 0<e := (show Nat.Prime 3967 by norm_num).factorization_pos_of_dvd hn.2.ne' q
  have weight := ((exterior_weight hn ep no supply).2.2 levels.1 levels.2).1
  have mcap := hm n S good
  have jcap := hj n S good
  change (∑ p∈D \ P,w p)≤M at mcap
  change (∑ p∈P \ I,w p)≤J at jcap
  change 501*e<512*((∑ p∈D \ P,w p)+(∑ p∈P \ I,w p)) at weight
  have cutoff : e≤U := by
    clear * - mcap jcap weight U
    dsimp only [U]
    omega
  let K := 3967^e+1
  have k2 : 2≤K := by
    have pos : 0<3967^e := pow_pos (by decide) _
    exact Nat.add_le_add_right pos 1
  have count := count_exterior (e:=e) hn supp k2 (supplier_count hn supply)
    (ht e n S good rfl) (hl e n S good rfl)
  have boundAt : n.primeFactors.card≤C e := count.trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add_left nS (K+1)) e) _)
  exact hA n hn (boundAt.trans (le_sup (f:=C) (mem_range.mpr (Nat.lt_succ_of_le cutoff))))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H1_R2
