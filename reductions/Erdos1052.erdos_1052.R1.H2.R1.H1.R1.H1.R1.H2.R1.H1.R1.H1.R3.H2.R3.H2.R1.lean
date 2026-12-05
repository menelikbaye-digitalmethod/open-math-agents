import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Constrain the seed by an odd number of roots nineteen modulo twenty-four and a separate ternary-paying successor. -/

/- Every odd seed root is one or three modulo eight. -/
namespace OddPrimeEight
theorem classes {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 3<r) (dvd : r∣2^a+1) :
    r%8=1 ∨ r%8=3 := by
  letI : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,hk⟩:=odd
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  have power : (2:ZMod r)^a = -1 := eq_neg_of_add_eq_zero_left zero
  apply (ZMod.exists_sq_eq_neg_two_iff (p:=r) (by omega)).mp
  refine ⟨(2:ZMod r)^(k+1),?_⟩
  rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ,power]
  ring

theorem shift {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 3<r) (dvd : r∣2^a+1) :
    (r+1)%8=2 ∨ (r+1)%8=4 := by
  have h:=classes odd rp rl dvd
  omega

theorem alternating {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 3<r) (dvd : r∣2^a+1)
    (rs : r%3=2) : r%24=11 ∨ r%24=17 := by
  have rh:=classes odd rp rl dvd
  have eq8 := Nat.mod_mod_of_dvd r (by decide : 8∣24)
  have eq3 := Nat.mod_mod_of_dvd r (by decide : 3∣24)
  have h : ∀ x : Fin 24, (x.val%8=1 ∨ x.val%8=3) → x.val%3=2 → x.val=11 ∨ x.val=17 := by decide
  exact h ⟨r%24,Nat.mod_lt _ (by decide)⟩ (eq8 ▸ rh) (eq3.trans rs)

end OddPrimeEight

/- In the prime-seed case with no ternary-paying root, a root has an immediate successor that pays. -/
namespace OddPrimeSuccessor
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (three_dvd_two_pow_add_one exists_prime_mod3)

theorem forced {p : ℕ} (po : Odd p) (big : 3≤p) (res : p%6=1)
    (good : ∀r : ℕ, r.Prime → 3<r → r∣2^p+1 → r%3=1) :
    ∃r s : ℕ, r.Prime ∧ 3<r ∧ r∣2^p+1 ∧ r%24=19 ∧
      s.Prime ∧ 3<s ∧ s∣(r+1)/4 ∧ s%3=2 := by
  obtain ⟨m,hm⟩:=three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
  have period : 2^p%9=2 := by
    conv_lhs => rw [←Nat.mod_add_div p 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6),res]
    norm_num
  have rem : (2^p+1)%9=3 := by rw [Nat.add_mod,period]
  have mr : m%3=1 := by omega
  have dv8 : 8∣2^p := pow_dvd_pow 2 big
  have m8 : m%8=3 := by omega
  have root : ∃r : ℕ, r.Prime ∧ 3<r ∧ r∣2^p+1 ∧ r%8=3 := by
    by_contra! no
    have one (L : List ℕ) (h : ∀ q∈L, q%8=1) : L.prod%8=1 := by
      induction L with
      | nil => decide
      | cons x xs ih =>
        rw [List.prod_cons,Nat.mul_mod,h x (by simp),ih (fun q hq => h q (by simp [hq]))]
    have h:=one m.primeFactorsList (fun q hq => by
      obtain ⟨pr,d⟩:=(Nat.mem_primeFactorsList (by omega : m≠0)).mp hq
      have ds : q∣2^p+1 := hm ▸ dvd_mul_of_dvd_right d 3
      have l : 3<q := by
        have := pr.two_le
        by_contra! small
        rcases (show q=2 ∨ q=3 by omega) with rfl|rfl <;> omega
      exact (OddPrimeEight.classes po pr l ds).resolve_right (no q pr l ds))
    rw [Nat.prod_primeFactorsList (by omega : m≠0)] at h
    omega
  obtain ⟨r,rp,rl,rd,r8⟩:=root
  have r3:=good r rp rl rd
  have eq8:=Nat.mod_mod_of_dvd r (by decide : 8∣24)
  have eq3:=Nat.mod_mod_of_dvd r (by decide : 3∣24)
  have table : ∀ x : Fin 24, x.val%8=3 → x.val%3=1 → x.val=19 := by decide
  have r24:=table ⟨r%24,Nat.mod_lt _ (by decide)⟩ (eq8.trans r8) (eq3.trans r3)
  change r%24=19 at r24
  have qr : (r+1)/4%3=2 := by omega
  obtain ⟨s,sp,sd,s3⟩:=exists_prime_mod3 _ qr
  have sl : 3<s := by
    have := sp.two_le
    by_contra! h
    have e : s=2 := by omega
    subst s
    omega
  exact ⟨r,s,rp,rl,rd,r24,sp,sl,sd,s3⟩

end OddPrimeSuccessor

namespace ElevenRootParity
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (three_dvd_two_pow_add_one)

theorem count {p : ℕ} (po : Odd p) (big : 3≤p) (p6 : p%6=1)
    (simple : ∀r : ℕ,r.Prime → 3<r → ¬r*r∣2^p+1)
    (good : ∀r : ℕ,r.Prime → 3<r → r∣2^p+1 → r%3=1) :
    Odd (((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card) := by
  classical
  obtain ⟨m,hm⟩ := three_dvd_two_pow_add_one (Nat.odd_iff.mp po)
  have period : 2^p%9=2 := by
    conv_lhs => rw [←Nat.mod_add_div p 6,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod (2^6),p6]
    norm_num
  have rem : (2^p+1)%9=3 := by rw [Nat.add_mod,period]
  have dv8 : 8∣2^p := pow_dvd_pow 2 big
  have m8 : m%8=3 := by omega
  have mn : m≠0 := by omega
  have large (r : ℕ) (rp : r.Prime) (d : r∣m) : 3<r := by
    have := rp.two_le
    by_contra! h
    have e : r=2 ∨ r=3 := by omega
    rcases e with rfl|rfl <;> omega
  have mt : m∣2^p+1 := hm ▸ dvd_mul_left m 3
  have sf : Squarefree m := Nat.squarefree_iff_prime_squarefree.mpr (by
    intro r rp h
    have div : r∣m := (dvd_mul_right r r).trans h
    exact simple r rp (large r rp div) (h.trans mt))
  have roots : m.primeFactors=(2^p+1).primeFactors.filter (3<·) := by
    ext r
    constructor
    · intro hr
      obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp hr
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rd.trans mt,by positivity⟩,large r rp rd⟩
    · intro hr
      obtain ⟨rf,rl⟩:=Finset.mem_filter.mp hr
      obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp rf
      rw [hm] at rd
      rcases rp.dvd_mul.mp rd with d|d
      · have := Nat.le_of_dvd (by decide : 0<3) d; omega
      · exact Nat.mem_primeFactors.mpr ⟨rp,d,mn⟩
  have item (r : ℕ) (hr : r∈m.primeFactors) :
      (r : ZMod 8)=(if r%24=19 then 3 else 1) := by
    obtain ⟨rp,rd,_⟩:=Nat.mem_primeFactors.mp hr
    have rl:=large r rp rd
    have cls:=OddPrimeEight.classes po rp rl (rd.trans mt)
    have r3:=good r rp rl (rd.trans mt)
    by_cases h : r%24=19
    · rw [if_pos h]
      exact (ZMod.natCast_eq_natCast_iff r 3 8).mpr (by change r%8=3%8; omega)
    · rw [if_neg h]
      exact (ZMod.natCast_eq_natCast_iff r 1 8).mpr (by change r%8=1%8; omega)
  have prod := Finset.prod_congr rfl item
  rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree sf] at prod
  simp only [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const] at prod
  have element : (m : ZMod 8)=3 := (ZMod.natCast_eq_natCast_iff m 3 8).mpr m8
  rw [element,roots,Finset.filter_filter] at prod
  by_contra no
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp no
  rw [hk,pow_add,←sq] at prod
  have one : ((3:ZMod 8)^k)^2=1 := by rw [pow_right_comm,show (3:ZMod 8)^2=1 by decide,one_pow]
  exact (by decide : (3:ZMod 8)≠1) (prod.trans one)

end ElevenRootParity

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1

/-- Each root nineteen modulo twenty-four needs a different ternary-paying successor. -/
def H1 : Prop :=
  ∀m : ℕ, ∀P : Finset ℕ, Odd m → (∀q∈P,q.Prime ∧ q≠2 ∧ q≠3) →
    (2^m+1)*8192*(∏q∈P,(q+1))=2^(m+1)*6561*(∏q∈P,q) →
    let count := ((2^m+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card
    count≤(P.filter (fun s => 3∣s+1)).card ∧ count≤7 ∧ (3∣m → count≤6)

/-- Bound the residual branch with one, three, five, or seven such roots. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ p : ℕ, 401≤p → p.Prime → p%6=1 →
    let roots := (2^p+1).primeFactors.filter (3<·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun q => (q+1).primeFactors.filter (3<·)))^[p+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11∈Q →
    (2^p+1)*8192*(∏q∈Q,(q+1))=2^(p+1)*6561*(∏q∈Q,q) →
    3≤roots.card → (∀r∈roots, 2*p∣r-1 ∧ r%3=1) →
    let count:=((2^p+1).primeFactors.filter (fun r => 3<r ∧ r%24=19)).card
    (count=1 ∨ count=3 ∨ count=5 ∨ count=7) →
    (∃r∈roots, ∃s∈Q, r%24=19 ∧ s%3=2 ∧ ¬s∣2^p+1 ∧ s∣(r+1)/4) → p≤B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3.H2 := by
  rintro upper ⟨B,rest⟩
  refine ⟨B,?_⟩
  intro p big pp p6 roots Q dis eleven E nr good
  have po:=pp.odd_of_ne_two (by omega)
  have qs (q : ℕ) (h : q∈Q) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.primes_in_support p q h
  have pr (q : ℕ) (h : q∈Q) : q.Prime ∧ q≠2 ∧ q≠3 :=
    ⟨(qs q h).1,by have := (qs q h).2;omega,by have := (qs q h).2;omega⟩
  obtain ⟨closed,seed,_,_,square,_,_,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts (fun q h => ⟨(pr q h).1,(pr q h).2.1⟩)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=8) Nat.prime_three) E
  have member (r : ℕ) (rp : r.Prime) (rl : 3<r) (rd : r∣2^p+1) : r∈roots :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rd,by positivity⟩,rl⟩
  have tern (r : ℕ) (rp : r.Prime) (rl : 3<r) (rd : r∣2^p+1) := (good r (member r rp rl rd)).2
  have odd := ElevenRootParity.count po (by omega) p6
    (fun r rp rl => square r rp (by omega) (by simp;omega)) tern
  have lim := (upper p Q po pr E).2.1
  obtain ⟨r,s,rp,rl,rd,r19,sp,sl,sd,s3⟩ := OddPrimeSuccessor.forced po (by omega) p6 tern
  have qr := seed r rp (by omega) (by simp;omega) rd
  have div : s∣r+1 := sd.trans (Nat.div_dvd_of_dvd (by omega : 4∣r+1))
  have sm := closed s sp (by omega) (by simp;omega) r qr div
  apply rest p big pp p6 dis eleven E nr good
  · obtain ⟨k,hk⟩:=odd
    omega
  · exact ⟨r,member r rp rl rd,s,sm,r19,s3,fun h => by have := tern s sp sl h; omega,sd⟩


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R3_H2_R1
