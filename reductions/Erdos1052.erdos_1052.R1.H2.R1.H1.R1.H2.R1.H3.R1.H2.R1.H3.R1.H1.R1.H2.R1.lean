import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
Theorem-only helper prelude for the prime-power-height child of merged #57679.
Primary credit: @keithtyser's #57679 supplies the physical balance, prime-pair
residues, and FivePrimePower layer factors/witnesses. Its layer proofs credit
Kilian (823091b487), Progren/adammcarter, and Denyven (4c31c75d32).

The selected predecessor-product, squarefree source, proper-layer and induction
arguments are extracted from the separately checked research modules listed in
OfficialHeightPrelude.source-map.json. The wider mixed-index research also
credits @witeg4 and @aroth01 (#45127); no sibling reduction is imported here.
This prelude proves necessary totient divisibility and a prime/composite
alternative. It does not assert a uniform height bound.
-/

namespace MixedFiveLayers
open Finset

theorem source_squarefree {P : Finset ℕ} {a e : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) : Squarefree (2^a+1) := by
  obtain ⟨_,_,_,_,sq,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
    hP (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.hK5 e) E
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp h
  have hd := (dvd_mul_right p p).trans h
  have htwo : p ≠ 2 := by
    rintro rfl
    have he := dvd_pow_self 2 ha.pos.ne'
    exact (by decide : ¬2 ∣ 1) ((Nat.dvd_add_right he).mp hd)
  have hfive : p ≠ 5 := by
    rintro rfl
    have he := OddFiveCompanion.pow_two_odd_mod_five ha
    have hz := Nat.mod_eq_zero_of_dvd hd
    omega
  exact sq p hp htwo (by simpa using hfive) h

theorem layer_ne_three {d p : ℕ} (hd : 1 < d) (hord : orderOf (2:ZMod p)=2*d) : p ≠ 3 := by
  rintro rfl
  have h : orderOf (2:ZMod 3)=2 := orderOf_eq_prime (by decide) (by decide)
  omega

end MixedFiveLayers

namespace MixedFiveTotient
open Finset

/-- Distinct odd primes in the modulus can pay for a product of exact orders. -/
theorem orders_dvd_totient {n : ℕ} (U : Finset ℕ) (hU : U ⊆ n.primeFactors)
    (hodd : ∀ p ∈ U, p ≠ 2) :
    (∏ p ∈ U, orderOf (2 : ZMod p)) ∣ n.totient := by
  have atPrime (p : ℕ) (hp : p ∈ U) : orderOf (2 : ZMod p) ∣ p - 1 := by
    have hprime := Nat.prime_of_mem_primeFactors (hU hp)
    let _ : Fact (p.Prime) := ⟨hprime⟩
    apply ZMod.orderOf_dvd_card_sub_one
    change ((2 : ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hodd p hp ((Nat.prime_dvd_prime_iff_eq hprime Nat.prime_two).mp h)
  rw [Nat.totient_eq_div_primeFactors_mul n]
  exact (prod_dvd_prod_of_dvd _ _ atPrime).trans
    ((prod_dvd_prod_of_subset U n.primeFactors (fun p => p - 1) hU).trans
      (dvd_mul_left _ _))

/-- Any finite selection of different prime factors supplies all of its predecessor factors. -/
theorem predecessor_product_dvd_totient {m : ℕ} {S : Finset ℕ}
    (hin : S ⊆ m.primeFactors) : (∏ p ∈ S, (p-1)) ∣ m.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  exact (prod_dvd_prod_of_subset _ _ (fun p => p-1) hin).trans (dvd_mul_left _ _)

/-- The first layer and the factor three give a fixed factor 96 as well as two copies of q. -/
theorem first_layer_charge {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1)
    (h14 : padicValNat 2 n % 14 ≠ 7) (hq : q.Prime) (hqa : q ∣ padicValNat 2 n) :
    96*q^2 ∣ (2^q+1).totient := by
  have h6 := hd q hqa
  have qo := ha.of_dvd_nat hqa
  obtain ⟨p,r,hp,hr,hpr,hpN,hrN,p19,pBig,r8,_,op,orr⟩ :=
    OddFiveCompanion.prime_pair hn hs ha hd h14 hq h6 hqa
  have ordD (s : ℕ) (hsp : s.Prime) (hne : s ≠ 2)
      (o : orderOf (2 : ZMod s) = 2*q) : q ∣ s-1 := by
    let _ : Fact (s.Prime) := ⟨hsp⟩
    have nonz : (2 : ZMod s) ≠ 0 := by
      change ((2 : ℕ) : ZMod s) ≠ 0
      rw [Ne,ZMod.natCast_eq_zero_iff]
      exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hsp Nat.prime_two).mp h)
    have h := ZMod.orderOf_dvd_card_sub_one nonz
    rw [o] at h
    exact (dvd_mul_left q 2).trans h
  have q6 : q.Coprime 6 := by
    rw [hq.coprime_iff_not_dvd]
    intro dq
    have le := Nat.le_of_dvd (by decide : 0 < 6) dq
    have lo := hq.one_lt
    omega
  have q8 : q.Coprime 8 := by
    change q.Coprime (2^3)
    exact (hq.coprime_iff_not_dvd.mpr (fun h =>
      qo.not_two_dvd_nat (by have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h; simp [this]))).pow_right 3
  have pp : 6*q ∣ p-1 := q6.symm.mul_dvd_of_dvd_of_dvd (by omega) (ordD p hp (by omega) op)
  have rr : 8*q ∣ r-1 := q8.symm.mul_dvd_of_dvd_of_dvd (by omega) (ordD r hr (by omega) orr)
  have d3 : 3 ∣ 2^q+1 := by simpa using qo.nat_add_dvd_pow_add_pow 2 1
  have S : ({3,p,r} : Finset ℕ) ⊆ (2^q+1).primeFactors := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨by decide,d3,by positivity⟩
    · exact Nat.mem_primeFactors.mpr ⟨hp,hpN,by positivity⟩
    · exact Nat.mem_primeFactors.mpr ⟨hr,hrN,by positivity⟩
  have p3 : 3 ≠ p := by omega
  have r3 : 3 ≠ r := by omega
  have U := predecessor_product_dvd_totient S
  simp only [mem_insert,mem_singleton,not_or,p3,r3,hpr,not_false_eq_true,and_self,
    prod_insert,prod_singleton] at U
  have joint := (Nat.mul_dvd_mul (dvd_refl 2) (Nat.mul_dvd_mul pp rr)).trans U
  have eq : 2 * (6*q * (8*q)) = 96*q^2 := by ring
  rwa [eq] at joint

end MixedFiveTotient

namespace MixedFiveProperLayer
open Finset MixedFiveLayers
open scoped Classical

/-- Squarefreeness is essential: 9 is a counterexample if it is omitted. -/
theorem four_dvd_totient {v : ℕ} (hs : Squarefree v) (hv : 1 < v)
    (hmod : v % 4 = 1) : 4 ∣ v.totient := by
  classical
  have oddprime (p : ℕ) (hp : p ∈ v.primeFactors) : 2 < p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have dv := Nat.dvd_of_mem_primeFactors hp
    have ne : p ≠ 2 := by rintro rfl; omega
    have := pr.two_le
    omega
  by_cases hc : 1 < v.primeFactors.card
  · obtain ⟨p,hp,r,hr,hne⟩ := one_lt_card.mp hc
    have pp := Nat.prime_of_mem_primeFactors hp
    have rp := Nat.prime_of_mem_primeFactors hr
    have cp := (Nat.coprime_primes pp rp).mpr hne
    have dv := cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hr)
    have twop := (even_iff_two_dvd.mp (Nat.totient_even (oddprime p hp)))
    have twor := (even_iff_two_dvd.mp (Nat.totient_even (oddprime r hr)))
    have four : 4 ∣ (p*r).totient := by
      rw [Nat.totient_mul cp]
      exact mul_dvd_mul twop twor
    exact four.trans (Nat.totient_dvd_of_dvd dv)
  · have card : v.primeFactors.card = 0 ∨ v.primeFactors.card = 1 := by omega
    rcases card with hc | hc
    · have empty := card_eq_zero.mp hc
      have := Nat.prod_primeFactors_of_squarefree hs
      simp only [empty,prod_empty] at this
      omega
    · obtain ⟨p,hp⟩ := card_eq_one.mp hc
      have pm : p ∈ v.primeFactors := by rw [hp]; simp
      have pp := Nat.prime_of_mem_primeFactors pm
      have eq : v = p := by simpa only [hp,prod_singleton] using
        (Nat.prod_primeFactors_of_squarefree hs).symm
      subst v
      rw [Nat.totient_prime pp]
      omega

/-- Normalized proper-layer factorization and its two-adic totient gain. -/
theorem proper_layer_data {P : Finset ℕ} {a e q j : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a+1)*(1+5^e)*∏ p ∈ P,(p+1) = 2^(a+1)*5^e*∏ p ∈ P,p)
    (ha : Odd a) (hq : q.Prime) (h6 : q % 6 = 1) (hj : 1 ≤ j)
    (hqa : q^(j+1) ∣ a) :
    let X := 2^(q^j)+1
    let Y := 2^(q^(j+1))+1
    let L := Y/X
    X.Coprime L ∧ Y = X*L ∧ Squarefree L ∧ 1 < L ∧ L % 4 = 1 ∧
      4*q^(j+1) ∣ L.totient ∧ (q % 4 = 3 → 8*q^(j+1) ∣ L.totient) := by
  classical
  dsimp only
  have qo : Odd q := Nat.odd_iff.mpr (by omega)
  obtain ⟨C,hC,heq,all⟩ := FivePrimePower.layer_factors hq qo (by omega) j
  have quotient : (2^(q^(j+1))+1)/(2^(q^j)+1) = C := by
    rw [heq,Nat.mul_div_cancel_left _ (by positivity)]
  rw [quotient]
  have dyad := OddFiveEndpoint.pow_add_one_dvd_of_dvd ha hqa
  have sqY := (source_squarefree hP E ha).squarefree_of_dvd dyad
  have sqProd : Squarefree ((2^(q^j)+1)*C) := heq ▸ sqY
  have sqC := sqProd.of_mul_right
  have cop := Nat.coprime_of_squarefree_mul sqProd
  have qbig : 2 ≤ q^j := hq.two_le.trans (Nat.le_self_pow (by omega) _)
  have qnext : 2 ≤ q^(j+1) := hq.two_le.trans (Nat.le_self_pow (by omega) _)
  have xm : (2^(q^j)+1)%4 = 1 := by
    have : 4 ∣ 2^(q^j) := Nat.pow_dvd_pow 2 qbig
    omega
  have ym : (2^(q^(j+1))+1)%4 = 1 := by
    have : 4 ∣ 2^(q^(j+1)) := Nat.pow_dvd_pow 2 qnext
    omega
  have cm : C%4 = 1 := by
    rw [heq,Nat.mul_mod,xm] at ym
    simpa using ym
  have four := four_dvd_totient sqC hC cm
  obtain ⟨r,rp,rC,rseed,ro,rmod⟩ := FivePrimePower.layer_witness ha hq h6 j hqa
  rw [quotient] at rC
  have r2 : r ≠ 2 := by
    intro hr
    subst r
    have : 2 ∣ C := rC
    omega
  have orderDvd : 2*q^(j+1) ∣ C.totient := by
    have mem : ({r} : Finset ℕ) ⊆ C.primeFactors := by
      intro p hp
      have pe : p = r := mem_singleton.mp hp
      subst p
      exact Nat.mem_primeFactors.mpr ⟨rp,rC,by omega⟩
    simpa only [prod_singleton,ro] using
      MixedFiveTotient.orders_dvd_totient {r} mem (by intro p hp; simpa only [mem_singleton.mp hp] using r2)
  have qDvd : q^(j+1) ∣ C.totient := (dvd_mul_left _ _).trans orderDvd
  have cop4 : Nat.Coprime 4 (q^(j+1)) := by
    simpa only [show (2:ℕ)^2=4 by decide] using
      ((qo.pow (n := j+1)).coprime_two_left.pow_left 2)
  refine ⟨cop,heq,sqC,hC,cm,cop4.mul_dvd_of_dvd_of_dvd four qDvd,?_⟩
  intro q3
  have residues := rmod q3
  have rLocal := (all r rp rC).1
  have rne3 : r ≠ 3 := layer_ne_three (by
    have := Nat.one_lt_pow (by omega : j+1 ≠ 0) hq.one_lt
    exact this) ro
  have r8 : r % 8 = 1 := by
    rcases OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one rp (qo.pow (n:=j+1)) rLocal with h1 | h3
    · exact h1
    · have r120 := (OddFiveEndpoint.endpoint_residue hP E ha hqa rp rLocal rne3 h3).2
      omega
  have eight : 8 ∣ C.totient := by
    have er : 8 ∣ r-1 := by have := rp.two_le; omega
    have td := Nat.totient_dvd_of_dvd rC
    rw [Nat.totient_prime rp] at td
    exact er.trans td
  have cop8 : Nat.Coprime 8 (q^(j+1)) := by
    simpa only [show (2:ℕ)^3=8 by decide] using
      ((qo.pow (n := j+1)).coprime_two_left.pow_left 3)
  exact cop8.mul_dvd_of_dvd_of_dvd eight qDvd

/-- Physical form; no bound on a or e is introduced. -/
theorem physical_proper_layer {n q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) (hq : q.Prime) (h6 : q % 6 = 1)
    (hj : 1 ≤ j) (hqa : q^(j+1) ∣ padicValNat 2 n) :
    let X := 2^(q^j)+1
    let Y := 2^(q^(j+1))+1
    let L := Y/X
    X.Coprime L ∧ Y = X*L ∧ Squarefree L ∧ 1 < L ∧ L % 4 = 1 ∧
      4*q^(j+1) ∣ L.totient ∧ (q % 4 = 3 → 8*q^(j+1) ∣ L.totient) := by
  obtain ⟨hP,_,E⟩ := OddFiveStructure.odd_balance hn hs
  exact proper_layer_data hP E ha hq h6 hj hqa

end MixedFiveProperLayer

namespace MixedFiveTotient

theorem power_tower_growth {n q t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (ha : Odd (padicValNat 2 n)) (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1)
    (h14 : padicValNat 2 n % 14 ≠ 7) (hq : q.Prime) (hpow : q^(t+1) ∣ padicValNat 2 n) :
    let v := if q % 4 = 3 then 8 else 4
    96 * v^t * q^((t+2).choose 2 + 1) ∣ (2^(q^(t+1))+1).totient := by
  let v : ℕ := if q % 4 = 3 then 8 else 4
  change 96 * v^t * q^((t+2).choose 2 + 1) ∣ (2^(q^(t+1))+1).totient
  induction t with
  | zero =>
    have hq' : q ∣ padicValNat 2 n := by simpa using hpow
    simpa using first_layer_charge hn hs ha hd h14 hq hq'
  | succ t ih =>
    let X := 2^(q^(t+1))+1
    let Y := 2^(q^(t+2))+1
    let L := Y/X
    have dq := (dvd_pow_self q (show t+1+1 ≠ 0 by omega)).trans hpow
    have prev := ih ((pow_dvd_pow q (by omega : t+1 ≤ t+1+1)).trans hpow)
    obtain ⟨cp,src,_,_,_,four,eight⟩ := MixedFiveProperLayer.physical_proper_layer
      hn hs ha hq (hd q dq) (by omega : 1 ≤ t+1) hpow
    have level : v*q^(t+2) ∣ L.totient := by
      by_cases h3 : q % 4 = 3
      · simpa only [v,if_pos h3] using eight h3
      · simpa only [v,if_neg h3] using four
    have split : Y.totient = X.totient * L.totient := by
      change Y = X*L at src
      change X.Coprime L at cp
      calc
        Y.totient = (X*L).totient := congrArg Nat.totient src
        _ = _ := Nat.totient_mul cp
    have choose : (t+3).choose 2 = (t+2).choose 2+(t+2) := by
      rw [Nat.choose_succ_succ]
      simp [Nat.add_comm]
    have exp : (t+3).choose 2+1 = ((t+2).choose 2+1)+(t+2) := by omega
    change 96*v^(t+1)*q^((t+3).choose 2+1) ∣ Y.totient
    rw [split,exp,pow_add,pow_succ v]
    convert Nat.mul_dvd_mul prev level using 1
    ring

end MixedFiveTotient

namespace MixedFiveTotient
open Finset MixedFiveLayers

/-- An odd quotient (x^q+1)/(x+1) has predecessor exactly x times an odd
number whenever x is positive even and q≥2. -/
theorem quotient_predecessor {x q C : ℕ} (hx : 0 < x) (he : Even x)
    (hq : 2 ≤ q) (hc : 1 < C) (hodd : Odd C) (h : x^q+1 = (x+1)*C) :
    ∃ u, Odd u ∧ C-1 = x*u := by
  have hq' : q = (q-1)+1 := by omega
  have eq : x*x^(q-1)+1 = x*C+C := by
    calc
      x*x^(q-1)+1 = x^((q-1)+1)+1 := by rw [pow_succ']
      _ = x^q+1 := by rw [← hq']
      _ = x*C+C := by rw [h,add_mul,one_mul]
  have le : C ≤ x^(q-1) := by
    by_contra! hh
    have hh' := Nat.mul_lt_mul_of_pos_left hh hx
    omega
  refine ⟨x^(q-1)-C,?_,?_⟩
  · have even := he.pow_of_ne_zero (show q-1 ≠ 0 by omega)
    obtain ⟨t,ht⟩ := even
    obtain ⟨s,hs⟩ := hodd
    exact Nat.odd_iff.mpr (by omega)
  · rw [Nat.mul_sub]
    omega

/-- A specified prime divisor of a composite squarefree integer has a different
prime alongside it. -/
theorem second_prime {C r : ℕ} (sq : Squarefree C) (_hc : 1 < C)
    (notPrime : ¬ C.Prime) (hr : r.Prime) (hrC : r ∣ C) :
    ∃ s, s.Prime ∧ s ∣ C ∧ r ≠ s := by
  obtain ⟨u,eq⟩ := hrC
  have hu : 1 < u := by
    by_contra! h
    interval_cases u <;> simp_all
  obtain ⟨s,hs,hsu⟩ := Nat.exists_prime_and_dvd hu.ne'
  refine ⟨s,hs,hsu.trans (eq ▸ dvd_mul_left u r),?_⟩
  rintro rfl
  have cp := Nat.coprime_of_squarefree_mul (eq ▸ sq)
  exact (hr.coprime_iff_not_dvd.mp cp) hsu

/-- Local information for the highest prime-power level of a physical dyadic source.
The quotient of successive sources is squarefree and coprime to the previous source. -/
theorem physical_top_data {n q j : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (_he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (_h14 : padicValNat 2 n % 14 ≠ 7)
    (hq : q.Prime) (hpow : q^(j+1) ∣ padicValNat 2 n) :
    let x := 2^(q^j)
    let Y := 2^(q^(j+1))+1
    let C := Y/(x+1)
    1 < C ∧ Y=(x+1)*C ∧ (x+1).Coprime C ∧ Squarefree C ∧
      (∃ u, Odd u ∧ C-1=x*u) ∧
      ∀ r, r.Prime → r∣C → orderOf (2 : ZMod r) = 2*q^(j+1) := by
  let x := 2^(q^j)
  let Y := 2^(q^(j+1))+1
  have qd := (dvd_pow_self q (show j+1 ≠ 0 by omega)).trans hpow
  have qo := ha.of_dvd_nat qd
  have q6 := hd q qd
  obtain ⟨C,hC,eq,all⟩ := FivePrimePower.layer_factors hq qo (by omega) j
  have factor : Y=(x+1)*C := eq
  have quotient : Y/(x+1)=C := by
    change (2^(q^(j+1))+1)/(2^(q^j)+1)=C
    rw [eq,Nat.mul_div_cancel_left _ (by positivity)]
  have divY : Y ∣ 2^(padicValNat 2 n)+1 := by
    obtain ⟨t,ht⟩ := hpow
    have oddprod : Odd (q^(j+1)*t) := ht ▸ ha
    have ot := (Nat.odd_mul.mp oddprod).2
    rw [ht,pow_mul]
    simpa [Y] using ot.nat_add_dvd_pow_add_pow (2^(q^(j+1))) 1
  obtain ⟨hP,_,bal⟩ := OddFiveStructure.odd_balance hn hs
  have sy := (source_squarefree hP bal ha).squarefree_of_dvd divY
  have dec : Squarefree ((x+1)*C) := eq ▸ sy
  obtain ⟨cp,_,sc⟩ := Nat.squarefree_mul_iff.mp dec
  have hx : Even x := (even_two : Even (2:ℕ)).pow_of_ne_zero (pow_ne_zero _ hq.ne_zero)
  have hy : Odd Y := Nat.odd_iff.mpr (by
    have hy' : Even (2^(q^(j+1))) := (even_two : Even (2:ℕ)).pow_of_ne_zero (pow_ne_zero _ hq.ne_zero)
    obtain ⟨y,hy⟩ := hy'
    dsimp only [Y]
    omega)
  have oc := (Nat.odd_mul.mp (factor ▸ hy)).2
  have heq : x^q+1=(x+1)*C := by simpa only [x,pow_succ q j,pow_mul] using eq
  change 1 < Y/(x+1) ∧ Y=(x+1)*(Y/(x+1)) ∧ (x+1).Coprime (Y/(x+1)) ∧
    Squarefree (Y/(x+1)) ∧ (∃ u, Odd u ∧ Y/(x+1)-1=x*u) ∧ _
  rw [quotient]
  exact ⟨hC,eq,cp,sc,quotient_predecessor (by dsimp [x]; positivity) hx hq.two_le hC oc heq,
    fun r hr hrC => (all r hr hrC).2⟩

end MixedFiveTotient

namespace MixedFiveTotient
open Finset

/-- The two exact orders at one composite level give the square of that order
as a divisor of the local totient. -/
theorem pair_order_charge {C r s v : ℕ} (hC : 0 < C) (oddC : Odd C)
    (hr : r.Prime) (hs : s.Prime) (hrC : r ∣ C) (hsC : s ∣ C) (hrs : r ≠ s)
    (orr : orderOf (2 : ZMod r) = v) (ors : orderOf (2 : ZMod s) = v) :
    v^2 ∣ C.totient := by
  have S : ({r,s} : Finset ℕ) ⊆ C.primeFactors := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact Nat.mem_primeFactors.mpr ⟨hr,hrC,hC.ne'⟩
    · obtain rfl := mem_singleton.mp h
      exact Nat.mem_primeFactors.mpr ⟨hs,hsC,hC.ne'⟩
  have t := orders_dvd_totient {r,s} S (fun p h he => oddC.not_two_dvd_nat
    (he ▸ Nat.dvd_of_mem_primeFactors (S h)))
  simpa [hrs,orr,ors,pow_two] using t

theorem proper_top_alternatives {n q j r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 5)
    (he : 6 ≤ n.factorization 5) (ha : Odd (padicValNat 2 n))
    (hd : ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) (h14 : padicValNat 2 n % 14 ≠ 7)
    (hq : q.Prime) (hj : 0 < j) (hpow : q^(j+1) ∣ padicValNat 2 n)
    (hr : r.Prime) (hrC : r ∣ (2^(q^(j+1))+1)/(2^(q^j)+1)) :
    let x := 2^(q^j)
    let Y := 2^(q^(j+1))+1
    let C := Y/(x+1)
    (C.Prime → (∃ u, Odd u ∧ C-1=x*u) ∧ x ∣ Y.totient) ∧
    (¬ C.Prime → ∃ s, s.Prime ∧ s ∣ C ∧ s ≠ r ∧ orderOf (2 : ZMod s) = 2*q^(j+1) ∧
      (2*q^(j+1))^2 ∣ C.totient ∧
      (96 * (if q % 4 = 3 then 8 else 4)^(j-1) * q^((j+1).choose 2+1)) * (2*q^(j+1))^2 ∣ Y.totient) := by
  let x := 2^(q^j)
  let Y := 2^(q^(j+1))+1
  let C := Y/(x+1)
  obtain ⟨hc,eq,cp,sq,pre,orders⟩ := physical_top_data hn hs he ha hd h14 hq hpow
  change 1 < C at hc
  change Y = (x+1)*C at eq
  change (x+1).Coprime C at cp
  change Squarefree C at sq
  change ∃ u, Odd u ∧ C-1=x*u at pre
  change ∀ r, r.Prime → r ∣ C → orderOf (2 : ZMod r) = 2*q^(j+1) at orders
  change r ∣ C at hrC
  constructor
  · intro prime
    refine ⟨pre,?_⟩
    obtain ⟨u,_,pred⟩ := pre
    have dd : x ∣ C.totient := by rw [Nat.totient_prime prime]; exact ⟨u,pred⟩
    have dCY : C ∣ Y := by rw [eq]; exact dvd_mul_left _ _
    exact dd.trans (Nat.totient_dvd_of_dvd dCY)
  · intro comp
    obtain ⟨s,hsp,hsC,hrs⟩ := second_prime sq hc comp hr hrC
    have evenY : Even (2^(q^(j+1))) :=
      (even_two : Even (2 : ℕ)).pow_of_ne_zero (pow_ne_zero _ hq.ne_zero)
    have oddY : Odd Y := by
      obtain ⟨i,hi⟩ := evenY
      apply Nat.odd_iff.mpr
      dsimp only [Y]
      omega
    have oc := (Nat.odd_mul.mp (eq ▸ oddY)).2
    have last := pair_order_charge (by omega : 0 < C) oc hr hsp hrC hsC hrs
      (orders r hr hrC) (orders s hsp hsC)
    refine ⟨s,hsp,hsC,hrs.symm,orders s hsp hsC,last,?_⟩
    have hprev : q^j ∣ padicValNat 2 n := (pow_dvd_pow q (by omega : j ≤ j+1)).trans hpow
    have first := power_tower_growth (t := j-1) hn hs ha hd h14 hq
      (by simpa only [Nat.sub_add_cancel hj] using hprev)
    have exponents : j-1+2 = j+1 := by omega
    simp only [Nat.sub_add_cancel hj,exponents] at first
    change (96 * (if q % 4 = 3 then 8 else 4)^(j-1) * q^((j+1).choose 2+1)) * (2*q^(j+1))^2 ∣ Y.totient
    rw [eq,Nat.totient_mul cp]
    exact Nat.mul_dvd_mul first last

end MixedFiveTotient

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1

/-- A prime top cofactor supplies an exact, exponentially large power of two in its predecessor. -/
def H1 : Prop := ∃ F : ℕ → ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let e := n.factorization 5;
    Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < e → Even e → (∀ i, 3 ≤ i → i ≤ 283 → i ≠ 4 → e % (2 * i) ≠ i) →
    (∀ i, i ∣ a → i % 6 = 1) → a % 14 ≠ 7 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ e → p % 3 = 1) →
    1024 ∣ e → e % 4096 ≠ 2048 → e % 16384 ≠ 8192 → e % 65536 ≠ 32768 →
    Odd a → 1200 < a → 79 ∣ n → 127 ∣ n → 199 ∣ n → 499 ∣ n →
    ∀ q j r : ℕ, let x := 2 ^ (q ^ j); let Y := 2 ^ (q ^ (j+1)) + 1;
    let C := Y / (x+1); let v := if q % 4 = 3 then 8 else 4;
    q.Prime → 1200 < q → q % 6 = 1 → 1 ≤ j → q ^ (j+1) ∣ a →
    r.Prime → r ∣ C → orderOf (2 : ZMod r) = 2 * q ^ (j+1) →
    (q % 4 = 3 → r % 8 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) →
    96 * v ^ j * q ^ ((j+2).choose 2 + 1) ∣ Y.totient →
    C.Prime → (∃ u, Odd u ∧ C-1 = x*u) → x ∣ Y.totient → q ^ (j+1) ≤ F q

/-- A composite top cofactor supplies two different primes of the same order. -/
def H2 : Prop := ∃ F : ℕ → ℕ, ∀ n : ℕ, let a := padicValNat 2 n; let e := n.factorization 5;
    Erdos1052.IsUnitaryPerfect n → (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) →
    283 < e → Even e → (∀ i, 3 ≤ i → i ≤ 283 → i ≠ 4 → e % (2 * i) ≠ i) →
    (∀ i, i ∣ a → i % 6 = 1) → a % 14 ≠ 7 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ e → p % 3 = 1) →
    1024 ∣ e → e % 4096 ≠ 2048 → e % 16384 ≠ 8192 → e % 65536 ≠ 32768 →
    Odd a → 1200 < a → 79 ∣ n → 127 ∣ n → 199 ∣ n → 499 ∣ n →
    ∀ q j r : ℕ, let x := 2 ^ (q ^ j); let Y := 2 ^ (q ^ (j+1)) + 1;
    let C := Y / (x+1); let v := if q % 4 = 3 then 8 else 4;
    q.Prime → 1200 < q → q % 6 = 1 → 1 ≤ j → q ^ (j+1) ∣ a →
    r.Prime → r ∣ C → orderOf (2 : ZMod r) = 2 * q ^ (j+1) →
    (q % 4 = 3 → r % 8 = 1 ∧ (r % 5 = 2 ∨ r % 5 = 3)) →
    96 * v ^ j * q ^ ((j+2).choose 2 + 1) ∣ Y.totient →
    ¬ C.Prime → ∀ s : ℕ, s.Prime → s ∣ C → s ≠ r →
    orderOf (2 : ZMod s) = 2 * q ^ (j+1) → (2 * q ^ (j+1)) ^ 2 ∣ C.totient →
    (96 * v ^ (j-1) * q ^ ((j+1).choose 2 + 1)) * (2 * q ^ (j+1)) ^ 2 ∣ Y.totient →
    q ^ (j+1) ≤ F q

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H2 := by
  rintro ⟨F,prime_bound⟩ ⟨G,composite_bound⟩
  refine ⟨fun q => max (F q) (G q), ?_⟩
  intro n hn hs he hev sieve hd h14 h5 h1024 h4096 h16384 h65536
    ha aLarge n79 n127 n199 n499 q k r hq qLarge h6 hk hpow hr hrC ord res
  cases k with
  | zero => omega
  | succ j =>
    have hj : 1 ≤ j := by omega
    have hrQ : r ∣ (2^(q^(j+1))+1)/(2^(q^j)+1) := by simpa using hrC
    have growth := MixedFiveTotient.power_tower_growth hn hs ha hd h14 hq hpow
    obtain ⟨prime,composite⟩ :=
      MixedFiveTotient.proper_top_alternatives hn hs (by omega) ha hd h14 hq hj hpow hr hrQ
    by_cases hp : ((2^(q^(j+1))+1)/(2^(q^j)+1)).Prime
    · obtain ⟨pred,dyadic⟩ := prime hp
      exact (prime_bound n hn hs he hev sieve hd h14 h5 h1024 h4096 h16384 h65536
        ha aLarge n79 n127 n199 n499 q j r hq qLarge h6 hj hpow hr hrQ ord res
        growth hp pred dyadic).trans (le_max_left _ _)
    · obtain ⟨s,hsp,hsC,hsr,os,last,total⟩ := composite hp
      exact (composite_bound n hn hs he hev sieve hd h14 h5 h1024 h4096 h16384 h65536
        ha aLarge n79 n127 n199 n499 q j r hq qLarge h6 hj hpow hr hrQ ord res
        growth hp s hsp hsC hsr os last total).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
