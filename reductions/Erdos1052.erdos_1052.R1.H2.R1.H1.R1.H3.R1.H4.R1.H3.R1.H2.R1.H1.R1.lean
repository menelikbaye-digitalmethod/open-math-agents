import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1

import Mathlib.Algebra.BigOperators.ModEq


/-!
Let a be the exponent of two in a unitary perfect number satisfying the parent hypotheses and
write a=16·65537^j·w with w coprime to 65537. Every 65537 layer forces a
different repeated prime with odd valuations from two components. Each prime
power dividing w appears as the exact order of -65536 on a prime dividing
the binary component. Separating simple and repeated carriers then bounds w
by a factorial. A rational estimate using Graham's method forces two further
repeated primes below 146802881 when the repeated kernel has at most 900
members. Then each power 65537^i dividing a forces at least i+3 members.

Mathematical sources include S. W. Graham on unitary perfect numbers, Adam
Carter on the Graham product estimates, Cata Posta on the Fermat-source
reduction, and Karl Zsigmondy on primitive divisors.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1

namespace BinarySourceOrders

theorem power_sum_large {y k : ℕ} (hy : 4≤y) (hk : 3≤k) :
    k*(y+1)<y^k+1 := by
  induction k,hk using Nat.le_induction with
  | base =>
    have sq : 4*y ≤ y*y := Nat.mul_le_mul_right _ hy
    have cu : 4*(y*y) ≤ (y*y)*y := by
      simpa only [Nat.mul_comm 4 (y*y)] using Nat.mul_le_mul_left (y*y) hy
    rw [pow_succ,pow_two]
    nlinarith
  | succ k low ih =>
    have sy : y^2≤y^k := Nat.pow_le_pow_right (by omega) (by omega)
    have sq : 4*y ≤ y*y := Nat.mul_le_mul_right _ hy
    have two : 2*y^k ≤ y^k*y := by
      simpa only [Nat.mul_comm 2 (y^k)] using Nat.mul_le_mul_left (y^k) (by omega : 2≤y)
    rw [pow_succ]
    rw [pow_two] at sy
    nlinarith

private theorem old_valuation {p y k t : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (old : p∣y+1) (odd : Odd k) (split : y^k+1=(y+1)*t) (ht : t≠0) :
    padicValNat p t = padicValNat p k := by
  let : Fact p.Prime := ⟨hp⟩
  have unit : ¬p∣y := fun h => hp.not_dvd_one ((Nat.dvd_add_right h).mp old)
  have val := padicValNat.pow_add_pow (x:=y) (y:=1) (hp.odd_of_ne_two hp2) old unit odd
  rw [one_pow,split,padicValNat.mul (Nat.succ_ne_zero y) ht] at val
  exact Nat.add_left_cancel val

private theorem fresh_divisor {y q : ℕ} (hy : 4≤y) (even : Even y)
    (hq : q.Prime) (oq : Odd q) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣y^q+1 ∧ ¬r∣y+1 := by
  let : Fact q.Prime := ⟨hq⟩
  have q2 : q≠2 := by rintro rfl; exact (by decide : ¬ Odd 2) oq
  have hd : y+1∣y^q+1 := by simpa only [one_pow] using oq.nat_add_dvd_pow_add_pow y 1
  obtain ⟨t,ht⟩ := hd
  have grow := power_sum_large hy (show 3≤q by have := hq.two_le; omega)
  have big : q<t := by
    rw [ht,Nat.mul_comm (y+1)] at grow
    exact Nat.lt_of_mul_lt_mul_right grow
  have tp : 1<t := hq.one_lt.trans big
  have anynew : ∃ r : ℕ, r.Prime ∧ r∣t ∧ r≠q := by
    by_cases dq : q∣t
    · have dy : q∣y^q+1 := ht ▸ dvd_mul_of_dvd_right dq _
      have prev : q∣y+1 := by
        apply (ZMod.natCast_eq_zero_iff _ q).mp
        have zero := (ZMod.natCast_eq_zero_iff _ q).mpr dy
        simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card] using zero
      have one := old_valuation hq q2 prev oq ht (by omega)
      rw [padicValNat_self] at one
      obtain ⟨s,hs⟩ := dq
      have sp : 1<s := by
        by_contra! low
        have le := Nat.mul_le_mul_left q low
        omega
      obtain ⟨r,rp,dr⟩ := Nat.exists_prime_and_dvd (by omega : s≠1)
      refine ⟨r,rp,hs ▸ dvd_mul_of_dvd_right dr _,?_⟩
      rintro rfl
      have d2 : r^2∣t := by rw [hs,pow_two]; exact Nat.mul_dvd_mul_left r dr
      have := (padicValNat_dvd_iff_le (by omega : t≠0)).mp d2
      omega
    · obtain ⟨r,rp,dr⟩ := Nat.exists_prime_and_dvd (by omega : t≠1)
      exact ⟨r,rp,dr,fun e => dq (e ▸ dr)⟩
  obtain ⟨r,hr,div,rq⟩ := anynew
  have hits : r∣y^q+1 := ht ▸ dvd_mul_of_dvd_right div _
  have odd : Odd (y^q+1) := (even.pow_of_ne_zero hq.ne_zero).add_one
  have r2 : r≠2 := fun e => (Nat.not_even_iff_odd.mpr odd)
    (even_iff_two_dvd.mpr (e ▸ hits))
  refine ⟨r,hr,r2,hits,?_⟩
  intro prev
  let : Fact r.Prime := ⟨hr⟩
  have neq := (dvd_iff_padicValNat_ne_zero (by omega : t≠0)).mp div
  have old := old_valuation hr r2 prev oq ht (by omega)
  have qr : r∣q := (dvd_iff_padicValNat_ne_zero hq.ne_zero).mpr (old ▸ neq)
  exact rq ((Nat.prime_dvd_prime_iff_eq hr hq).mp qr)

theorem prime_power_order {x q i : ℕ} (hx : 4≤x) (even : Even x)
    (hq : q.Prime) (oq : Odd q) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣x^(q^(i+1))+1 ∧
      orderOf (-(x : ZMod r))=q^(i+1) := by
  let : Fact q.Prime := ⟨hq⟩
  have qi : q^i≠0 := pow_ne_zero _ hq.ne_zero
  have bound : 4≤x^(q^i) := hx.trans (Nat.le_self_pow qi x)
  obtain ⟨r,hr,r2,hit,old⟩ := fresh_divisor bound (even.pow_of_ne_zero qi) hq oq
  rw [←pow_mul,←pow_succ] at hit
  have test (d : ℕ) (hd : Odd d) : (-(x : ZMod r))^d = 1 ↔ r∣x^d+1 := by
    rw [hd.neg_pow,← ZMod.natCast_eq_zero_iff]
    push_cast
    constructor <;> intro h <;> linear_combination -h
  exact ⟨r,hr,r2,hit,orderOf_eq_prime_pow
    (fun h => old ((test _ oq.pow).mp h)) ((test _ oq.pow).mpr hit)⟩

/-- The order witness persists as a divisor after any odd multiple of its index. -/
theorem realize_on_source {q i m : ℕ} (hq : q.Prime) (hm : Odd m)
    (div : q^(i+1)∣m) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣2^(16*m)+1 ∧
      orderOf (-(65536 : ZMod r))=q^(i+1) := by
  obtain ⟨k,hk⟩ := div
  have odd := Nat.odd_mul.mp (hk ▸ hm)
  have oq : Odd q := odd.1.of_dvd_nat (dvd_pow_self q (Nat.succ_ne_zero i))
  obtain ⟨r,hr,r2,old,ord⟩ := prime_power_order (x:=65536) (by decide) (by decide) hq oq (i:=i)
  have further : ((65536:ℕ)^(q^(i+1))+1)∣(65536^(q^(i+1)))^k+1 := by
    simpa only [one_pow] using odd.2.nat_add_dvd_pow_add_pow ((65536:ℕ)^(q^(i+1))) 1
  refine ⟨r,hr,r2,?_,ord⟩
  rw [← pow_mul,← hk] at further
  simpa only [pow_mul,show (2:ℕ)^16=65536 by decide] using old.trans further

/-- A uniform upper bound on each prime-power order forces the whole
cofactor to divide one factorial. -/
theorem cofactor_dvd_factorial {w M : ℕ} (hw : w≠0)
    (bound : ∀ q : ℕ, q.Prime → q∣w → q^w.factorization q ≤ M) : w∣M.factorial := by
  apply (Nat.factorization_prime_le_iff_dvd hw (Nat.factorial_ne_zero M)).mp
  intro q hq
  by_cases div : q∣w
  · exact (hq.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero M)).mp
      (Nat.dvd_factorial (pow_pos hq.pos _) (bound q hq div))
  · rw [Nat.factorization_eq_zero_of_not_dvd div]
    exact Nat.zero_le _

end BinarySourceOrders

namespace RankedBinaryPrimes

open Finset

/-- A negative sign in the nontrivial character modulo three has an odd-valuation witness. -/
private theorem signed_prime {m : ℕ} (hm : m % 3 = 2) :
    ∃ q ∈ m.primeFactors, q % 3 = 2 ∧ Odd (padicValNat q m) := by
  by_contra! hall
  have hm0 : m ≠ 0 := by omega
  have hmod : m ≡ 1 [MOD 3] := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hm0]
    apply Nat.ModEq.prod_one
    intro q hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hprime := Nat.prime_of_mem_primeFactors hq
    have hq3 : q % 3 ≠ 0 := by
      intro h
      have hz := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans hqd)
      omega
    by_cases hq1 : q % 3 = 1
    · simpa only [one_pow] using (show q ≡ 1 [MOD 3] from hq1).pow (m.factorization q)
    · have hq2 : q % 3 = 2 := by omega
      have hne : ¬ Odd (padicValNat q m) := hall q hq hq2
      obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hne
      have hsq : q^2 ≡ 1 [MOD 3] := by
        show q^2 % 3 = 1
        rw [Nat.pow_mod,hq2]
      rw [Nat.factorization_def m hprime,hk,← two_mul,pow_mul]
      simpa only [one_pow] using hsq.pow k
  change m % 3 = 1 at hmod
  omega

/-- LTE expresses the valuation increment from replacing one odd exponent by its multiple. -/
private theorem lift_sum {r u k : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hk : Odd k)
    (h : r ∣ u+1) :
    padicValNat r (u^k+1) = padicValNat r (u+1) + padicValNat r k := by
  let : Fact r.Prime := ⟨hr⟩
  have hru : ¬r ∣ u := fun hru => hr.not_dvd_one ((Nat.dvd_add_iff_right hru).mpr h)
  simpa only [one_pow] using padicValNat.pow_add_pow (x := u) (y := 1) (hr.odd_of_ne_two hr2) h hru hk

private theorem zero_val {q m : ℕ} (hq : q.Prime) (hm : m ≠ 0) (h : ¬q ∣ m) :
    padicValNat q m = 0 := by
  let : Fact q.Prime := ⟨hq⟩
  by_contra hn
  exact h ((dvd_iff_padicValNat_ne_zero hm).mpr hn)

/-- Each transition produces a prime that occurs oddly for the first time. -/
theorem odd_stage {p x : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hp3 : p%3 = 2) (hx3 : x%3 = 1) (hx : p ∣ x+1) (i : ℕ) :
    ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≠ p ∧ q%3=2 ∧
      ¬q ∣ x^(p^i)+1 ∧ Odd (padicValNat q (x^(p^(i+1))+1)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hodd := hp.odd_of_ne_two hp2
  let u := x^(p^i)
  have hu : u%3=1 := by
    dsimp [u]
    rw [Nat.pow_mod, hx3, one_pow]
    decide
  have hpu : p ∣ u+1 := by
    exact hx.trans (by simpa [u] using Odd.nat_add_dvd_pow_add_pow x 1 (hodd.pow (n := i)))
  obtain ⟨d,hd⟩ : u+1 ∣ u^p+1 := by simpa using Odd.nat_add_dvd_pow_add_pow u 1 hodd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have hdOdd := Erdos1052AnySeedAmplification.quotient_odd_of_odd_power hodd hd
  have hdp : padicValNat p d = 1 := by
    have h := lift_sum hp hp2 hodd hpu
    rw [hd,padicValNat.mul (Nat.succ_ne_zero _) hd0,padicValNat_self] at h
    exact Nat.add_left_cancel h
  have hd3 : d%3 = 1 := by
    have h := congrArg (fun n : ℕ => n%3) hd
    have h1 : (u+1)%3=2 := by rw [Nat.add_mod,hu]
    have h2 : (u^p+1)%3=2 := by rw [Nat.add_mod,Nat.pow_mod,hu,one_pow]; decide
    change (u^p+1)%3 = ((u+1)*d)%3 at h
    rw [h2,Nat.mul_mod,h1] at h
    omega
  have hpd : p ∣ d := (dvd_iff_padicValNat_ne_zero hd0).mpr (by omega)
  obtain ⟨m,hm⟩ := hpd
  have hm0 : m ≠ 0 := by rintro rfl; simp_all
  have hm3 : m%3=2 := by rw [hm,Nat.mul_mod,hp3] at hd3; omega
  obtain ⟨q,hqm,hq3,hqOdd⟩ := signed_prime hm3
  have hq := Nat.prime_of_mem_primeFactors hqm
  let : Fact q.Prime := ⟨hq⟩
  have hqmd := Nat.dvd_of_mem_primeFactors hqm
  have hqd : q ∣ d := hm ▸ dvd_mul_of_dvd_right hqmd p
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hdOdd) (even_iff_two_dvd.mpr hqd)
  have hqp : q ≠ p := by
    rintro rfl
    rw [hm,padicValNat.mul hq.ne_zero hm0,padicValNat_self] at hdp
    have hpos := (dvd_iff_padicValNat_ne_zero hm0).mp hqmd
    omega
  have hpq := zero_val hq hp.ne_zero (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
  have hqdv : padicValNat q d = padicValNat q m := by
    rw [hm,padicValNat.mul hp.ne_zero hm0,hpq,zero_add]
  have hqnew : ¬q ∣ u+1 := by
    intro hold
    have h := lift_sum hq hq2 hodd hold
    rw [hd,padicValNat.mul (Nat.succ_ne_zero _) hd0,hpq] at h
    exact (dvd_iff_padicValNat_ne_zero hd0).mp hqd (Nat.add_left_cancel h)
  have hqv : padicValNat q (u^p+1)=padicValNat q m := by
    rw [hd,padicValNat.mul (Nat.succ_ne_zero _) hd0,zero_val hq (Nat.succ_ne_zero _) hqnew,
      zero_add,hqdv]
  refine ⟨q,hq,hq2,hqp,hq3,hqnew,?_⟩
  rw [pow_succ p i,pow_mul]
  exact hqv.symm ▸ hqOdd


private theorem odd_value_dvd {q m : ℕ} (hq : q.Prime) (hm : m≠0) (h : Odd (padicValNat q m)) :
    q ∣ m := by
  let : Fact q.Prime := ⟨hq⟩
  exact (dvd_iff_padicValNat_ne_zero hm).mpr h.pos.ne'

/-- The new prime has multiplicative order equal to the power indexing its first layer. -/
private theorem layer_order {x p q i : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hNew : q ∣ x^(p^(i+1))+1) (hOld : ¬q ∣ x^(p^i)+1) :
    orderOf (-(x : ZMod q)) = p^(i+1) := by
  let : Fact p.Prime := ⟨hp⟩
  have level (t : ℕ) : q ∣ x^(p^t)+1 ↔ (-(x : ZMod q))^(p^t)=1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, Nat.cast_pow,
      ((hp.odd_of_ne_two hp2).pow).neg_pow]
    constructor <;> intro h <;> linear_combination -h
  exact orderOf_eq_prime_pow (fun e => hOld ((level i).mpr e)) ((level (i+1)).mp hNew)

/-- A separate primitive odd-valuation prime at every exponent level, persisting to the top. -/
theorem ranked_odd_cohort {x p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p%3=2)
    (hx3 : x%3=1) (hx : p∣x+1) (j : ℕ) :
    ∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ t, (f t).Prime ∧ f t ≠ 2 ∧ f t ≠ p ∧
      f t%3=2 ∧ Odd (padicValNat (f t) (x^(p^j)+1)) ∧
      orderOf (-(x : ZMod (f t))) = p^((t:ℕ)+1) := by
  have layer (t : Fin j) : ∃ q, q.Prime ∧ q≠2 ∧ q≠p ∧ q%3=2 ∧
      Odd (padicValNat q (x^(p^j)+1)) ∧ orderOf (-(x : ZMod q)) = p^((t:ℕ)+1) := by
    obtain ⟨q,hq,hq2,hqp,hq3,hOld,hOdd⟩ := odd_stage hp hp2 hp3 hx3 hx t.val
    have hD := odd_value_dvd hq (Nat.succ_ne_zero _) hOdd
    have hOrder := layer_order hp hp2 hD hOld
    let k := j-(t.val+1)
    have hGap : ¬ q ∣ p^k := fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h))
    have hExp : p^j=p^(t.val+1)*p^k := by
      rw [← pow_add]
      congr 1
      dsimp [k]
      omega
    have hval := lift_sum hq hq2 ((hp.odd_of_ne_two hp2).pow (n := k)) hD
    rw [zero_val hq (pow_ne_zero k hp.ne_zero) hGap,add_zero] at hval
    refine ⟨q,hq,hq2,hqp,hq3,?_,hOrder⟩
    rw [hExp,pow_mul,hval]
    exact hOdd
  choose f hf using layer
  refine ⟨f,?_,hf⟩
  intro i t hit
  have hEq := congrArg (fun z : ℕ => orderOf (-(x : ZMod z))) hit
  change orderOf (-(x : ZMod (f i))) = orderOf (-(x : ZMod (f t))) at hEq
  rw [(hf i).2.2.2.2.2,(hf t).2.2.2.2.2] at hEq
  exact Fin.ext (Nat.succ.inj (Nat.pow_right_injective hp.two_le hEq))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos fact2_eq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1
  (dvd_n_of_dvd_two_pow_add_one mem_S_of_mod3_two)

/-- An odd contribution from the binary component to an even total valuation needs an odd donor. -/
theorem external_odd_source {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z≠2) (hEven : n.factorization z % 2=0)
    (hBinary : Odd (padicValNat z (2^padicValNat 2 n + 1))) :
    ∃ q∈n.primeFactors, q≠2 ∧ q≠z ∧ Odd (padicValNat z (1+q^(n.factorization q))) := by
  let f (b : ℕ) := (1+b^(n.factorization b)).factorization z
  have h2 : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hf2 : Odd (f 2) := by
    simpa only [f,Nat.factorization_def _ hz,fact2_eq,add_comm 1] using hBinary
  have hProduct : (∑ b∈n.primeFactors,f b) = n.factorization z := by
    dsimp only [f]
    rw [← Nat.factorization_prod_apply (g := fun i => 1+i^n.factorization i) (fun i _ => by positivity),
      prod_eq_two_mul hn,Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply]
    have h2z := Nat.factorization_eq_zero_of_not_dvd (fun h => hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp h))
    rw [h2z,zero_add]
  have hOddRest : Odd (∑ b∈n.primeFactors.erase 2,f b) := by
    have h := Nat.even_iff.mpr hEven
    rw [← hProduct, ← Finset.add_sum_erase _ f h2] at h
    exact (Nat.even_add'.mp h).mp hf2
  obtain ⟨q,hq,hOdd⟩ : ∃ q∈n.primeFactors.erase 2, Odd (f q) := by
    by_contra! hNone
    exact (Nat.not_even_iff_odd.mpr hOddRest)
      (Finset.even_sum f (fun b hb => Nat.not_odd_iff_even.mp (hNone b hb)))
  obtain ⟨hq2,hqf⟩ := mem_erase.mp hq
  have hVal : Odd (padicValNat z (1+q^n.factorization q)) := by
    simpa only [f,Nat.factorization_def _ hz] using hOdd
  refine ⟨q,hqf,hq2,?_,hVal⟩
  rintro rfl
  have hzpow : q∣q^(n.factorization q) := dvd_pow_self _ (by have := fact_pos hqf; omega)
  have hc := odd_value_dvd hz (by positivity : 1+q^n.factorization q≠0) hVal
  exact hz.not_dvd_one ((Nat.dvd_add_iff_left hzpow).mpr hc)

/-- A power of two that reaches minus one gives a power-of-two divisor of the field order. -/
private theorem two_order_dvd {q k : ℕ} (hq : q.Prime) (hq2 : q≠2)
    (b : ZMod q) (h : b^(2^k) = -1) : 2^(k+1) ∣ q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2<q) := ⟨by have := hq.two_le; omega⟩
  have hNon : b≠0 := by
    intro hb
    rw [hb,zero_pow (pow_ne_zero _ (by decide : (2:ℕ)≠0))] at h
    exact (show (1 : ZMod q) ≠ 0 from one_ne_zero) (by simpa using congrArg Neg.neg h.symm)
  have hNot : b^(2^k)≠1 := h ▸ ZMod.neg_one_ne_one
  have hFull : b^(2^(k+1))=1 := by rw [pow_succ (2:ℕ) k,pow_mul,h]; norm_num
  have ho := orderOf_eq_prime_pow hNot hFull
  exact ho ▸ ZMod.orderOf_dvd_card_sub_one hNon

/-- The supplement to quadratic reciprocity supplies the extra factor two in the Fermat congruence. -/
private theorem sixtyfour_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q≠2) (ha : 16∣a)
    (hd : q ∣ 2^a+1) : 64∣q-1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨w,rfl⟩ := ha
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hBase : (2 : ZMod q)^(16*w)=-1 := eq_neg_of_add_eq_zero_left h0
  have h16 : ((2 : ZMod q)^w)^(2^4)=-1 := by
    convert hBase using 1
    rw [← pow_mul]
    congr 1
    ring
  have h32 : 32∣q-1 := two_order_dvd hq hq2 _ h16
  have h8 : q%8=1 := by have := hq.one_lt; omega
  obtain ⟨b,hb⟩ := (ZMod.exists_sq_eq_two_iff hq2).mpr (Or.inl h8)
  have hb32 : (b^w)^(2^5)=-1 := by
    rw [hb,← sq,pow_mul] at hBase
    simpa only [← pow_mul,show (2:ℕ)^5=32 by decide,
      show 2*16*w=w*32 by ring] using hBase
  exact two_order_dvd hq hq2 _ hb32

private theorem even_cert {x m e k r u : ℕ} (he : k=e+e) (h : x^e ≡ r [MOD m]) (hn : r*r ≡ u [MOD m]) :
    x^k ≡ u [MOD m] := by
  rw [he,pow_add]
  exact (h.mul h).trans hn

private theorem odd_cert {x m e k r u : ℕ} (he : k=e+e+1) (h : x^e ≡ r [MOD m]) (hn : r*r*x ≡ u [MOD m]) :
    x^k ≡ u [MOD m] := by
  rw [he,pow_succ,pow_add]
  exact ((h.mul h).mul_right x).trans hn

private theorem cert11 : (65536:ℕ)^720907 ≡ 1 [MOD 46138049] := by
  have v1 : (65536:ℕ)^1 ≡ 65536 [MOD 46138049] := by decide
  have v2 : (65536:ℕ)^2 ≡ 4128739 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=1) (k:=2) (r:=65536) (u:=4128739) (by decide) v1 (by decide)
  have v3 : (65536:ℕ)^5 ≡ 26904653 [MOD 46138049] := odd_cert (x:=65536) (m:=46138049) (e:=2) (k:=5) (r:=4128739) (u:=26904653) (by decide) v2 (by decide)
  have v4 : (65536:ℕ)^11 ≡ 17164292 [MOD 46138049] := odd_cert (x:=65536) (m:=46138049) (e:=5) (k:=11) (r:=26904653) (u:=17164292) (by decide) v3 (by decide)
  have v5 : (65536:ℕ)^22 ≡ 22803479 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=11) (k:=22) (r:=17164292) (u:=22803479) (by decide) v4 (by decide)
  have v6 : (65536:ℕ)^44 ≡ 3939186 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=22) (k:=44) (r:=22803479) (u:=3939186) (by decide) v5 (by decide)
  have v7 : (65536:ℕ)^88 ≡ 37702916 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=44) (k:=88) (r:=3939186) (u:=37702916) (by decide) v6 (by decide)
  have v8 : (65536:ℕ)^176 ≡ 45566731 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=88) (k:=176) (r:=37702916) (u:=45566731) (by decide) v7 (by decide)
  have v9 : (65536:ℕ)^352 ≡ 23698498 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=176) (k:=352) (r:=45566731) (u:=23698498) (by decide) v8 (by decide)
  have v10 : (65536:ℕ)^704 ≡ 37925927 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=352) (k:=704) (r:=23698498) (u:=37925927) (by decide) v9 (by decide)
  have v11 : (65536:ℕ)^1408 ≡ 22694711 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=704) (k:=1408) (r:=37925927) (u:=22694711) (by decide) v10 (by decide)
  have v12 : (65536:ℕ)^2816 ≡ 23945006 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=1408) (k:=2816) (r:=22694711) (u:=23945006) (by decide) v11 (by decide)
  have v13 : (65536:ℕ)^5632 ≡ 10160911 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=2816) (k:=5632) (r:=23945006) (u:=10160911) (by decide) v12 (by decide)
  have v14 : (65536:ℕ)^11264 ≡ 31203592 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=5632) (k:=11264) (r:=10160911) (u:=31203592) (by decide) v13 (by decide)
  have v15 : (65536:ℕ)^22528 ≡ 33139793 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=11264) (k:=22528) (r:=31203592) (u:=33139793) (by decide) v14 (by decide)
  have v16 : (65536:ℕ)^45056 ≡ 30300623 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=22528) (k:=45056) (r:=33139793) (u:=30300623) (by decide) v15 (by decide)
  have v17 : (65536:ℕ)^90113 ≡ 45417142 [MOD 46138049] := odd_cert (x:=65536) (m:=46138049) (e:=45056) (k:=90113) (r:=30300623) (u:=45417142) (by decide) v16 (by decide)
  have v18 : (65536:ℕ)^180226 ≡ 7918713 [MOD 46138049] := even_cert (x:=65536) (m:=46138049) (e:=90113) (k:=180226) (r:=45417142) (u:=7918713) (by decide) v17 (by decide)
  have v19 : (65536:ℕ)^360453 ≡ 34423310 [MOD 46138049] := odd_cert (x:=65536) (m:=46138049) (e:=180226) (k:=360453) (r:=7918713) (u:=34423310) (by decide) v18 (by decide)
  have v20 : (65536:ℕ)^720907 ≡ 1 [MOD 46138049] := odd_cert (x:=65536) (m:=46138049) (e:=360453) (k:=720907) (r:=34423310) (u:=1) (by decide) v19 (by decide)
  exact v20

private theorem cert17 : (65536:ℕ)^1114129 ≡ 1 [MOD 71304257] := by
  have v1 : (65536:ℕ)^1 ≡ 65536 [MOD 71304257] := by decide
  have v2 : (65536:ℕ)^2 ≡ 16711876 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=1) (k:=2) (r:=65536) (u:=16711876) (by decide) v1 (by decide)
  have v3 : (65536:ℕ)^4 ≡ 3885552 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=2) (k:=4) (r:=16711876) (u:=3885552) (by decide) v2 (by decide)
  have v4 : (65536:ℕ)^8 ≡ 50097323 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=4) (k:=8) (r:=3885552) (u:=50097323) (by decide) v3 (by decide)
  have v5 : (65536:ℕ)^17 ≡ 34496115 [MOD 71304257] := odd_cert (x:=65536) (m:=71304257) (e:=8) (k:=17) (r:=50097323) (u:=34496115) (by decide) v4 (by decide)
  have v6 : (65536:ℕ)^34 ≡ 36305681 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=17) (k:=34) (r:=34496115) (u:=36305681) (by decide) v5 (by decide)
  have v7 : (65536:ℕ)^68 ≡ 544762 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=34) (k:=68) (r:=36305681) (u:=544762) (by decide) v6 (by decide)
  have v8 : (65536:ℕ)^136 ≡ 68623267 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=68) (k:=136) (r:=544762) (u:=68623267) (by decide) v7 (by decide)
  have v9 : (65536:ℕ)^272 ≡ 24361729 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=136) (k:=272) (r:=68623267) (u:=24361729) (by decide) v8 (by decide)
  have v10 : (65536:ℕ)^544 ≡ 58459898 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=272) (k:=544) (r:=24361729) (u:=58459898) (by decide) v9 (by decide)
  have v11 : (65536:ℕ)^1088 ≡ 43048897 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=544) (k:=1088) (r:=58459898) (u:=43048897) (by decide) v10 (by decide)
  have v12 : (65536:ℕ)^2176 ≡ 53499143 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=1088) (k:=2176) (r:=43048897) (u:=53499143) (by decide) v11 (by decide)
  have v13 : (65536:ℕ)^4352 ≡ 6630917 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=2176) (k:=4352) (r:=53499143) (u:=6630917) (by decide) v12 (by decide)
  have v14 : (65536:ℕ)^8704 ≡ 3224409 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=4352) (k:=8704) (r:=6630917) (u:=3224409) (by decide) v13 (by decide)
  have v15 : (65536:ℕ)^17408 ≡ 10990368 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=8704) (k:=17408) (r:=3224409) (u:=10990368) (by decide) v14 (by decide)
  have v16 : (65536:ℕ)^34816 ≡ 60894050 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=17408) (k:=34816) (r:=10990368) (u:=60894050) (by decide) v15 (by decide)
  have v17 : (65536:ℕ)^69633 ≡ 62407611 [MOD 71304257] := odd_cert (x:=65536) (m:=71304257) (e:=34816) (k:=69633) (r:=60894050) (u:=62407611) (by decide) v16 (by decide)
  have v18 : (65536:ℕ)^139266 ≡ 17826064 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=69633) (k:=139266) (r:=62407611) (u:=17826064) (by decide) v17 (by decide)
  have v19 : (65536:ℕ)^278532 ≡ 66847741 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=139266) (k:=278532) (r:=17826064) (u:=66847741) (by decide) v18 (by decide)
  have v20 : (65536:ℕ)^557064 ≡ 17547532 [MOD 71304257] := even_cert (x:=65536) (m:=71304257) (e:=278532) (k:=557064) (r:=66847741) (u:=17547532) (by decide) v19 (by decide)
  have v21 : (65536:ℕ)^1114129 ≡ 1 [MOD 71304257] := odd_cert (x:=65536) (m:=71304257) (e:=557064) (k:=1114129) (r:=17547532) (u:=1) (by decide) v20 (by decide)
  exact v21

private theorem exclude_odd_order {q a d : ℕ} (hq : q.Prime) (hq2 : q≠2) (ha : 16∣a)
    (ho : Odd d) (hcert : (65536:ℕ)^d ≡ 1 [MOD q]) (hd : q∣2^a+1) : False := by
  let : Fact q.Prime := ⟨hq⟩
  let : Fact (2<q) := ⟨by have := hq.two_le; omega⟩
  obtain ⟨w,rfl⟩ := ha
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hn : ((2:ZMod q)^16)^w = -1 := by
    rw [←pow_mul]
    exact eq_neg_of_add_eq_zero_left hz
  have hc := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hcert
  push_cast at hc
  have h16 : ((2:ZMod q)^16)^d = 1 := by
    rw [show (2 : ZMod q)^16 = 65536 by norm_num]
    exact hc
  have heq : ((2:ZMod q)^16)^(w*d) = 1 := by
    rw [Nat.mul_comm,pow_mul,h16,one_pow]
  rw [pow_mul,hn,ho.neg_one_pow] at heq
  exact ZMod.neg_one_ne_one heq

private theorem proper_prime_factor {q d : ℕ} (hq : q.Prime) (hd : d∣q) (h1 : 1<d) (hlt : d<q) :
    False := by
  rcases (Nat.dvd_prime hq).mp hd with h|h <;> omega

private theorem small_progression (t : ℕ) (ht : t<11)
    (hq : (4194368*(2+3*t)+1).Prime) : t=3 ∨ t=5 := by
  interval_cases t
  · exact (proper_prime_factor (d:=7) hq (by decide) (by decide) (by decide)).elim
  · exact (proper_prime_factor (d:=11) hq (by decide) (by decide) (by decide)).elim
  · exact (proper_prime_factor (d:=5) hq (by decide) (by decide) (by decide)).elim
  · decide
  · exact (proper_prime_factor (d:=19) hq (by decide) (by decide) (by decide)).elim
  · decide
  · exact (proper_prime_factor (d:=3643) hq (by decide) (by decide) (by decide)).elim
  · exact (proper_prime_factor (d:=5) hq (by decide) (by decide) (by decide)).elim
  · exact (proper_prime_factor (d:=89) hq (by decide) (by decide) (by decide)).elim
  · exact (proper_prime_factor (d:=23) hq (by decide) (by decide) (by decide)).elim
  · exact (proper_prime_factor (d:=17) hq (by decide) (by decide) (by decide)).elim

private theorem signed_index {a k : ℕ} (ha : a%3=2) (hk : (a*k+1)%3=2) :
    ∃ t, k=2+3*t := by
  rw [Nat.add_mod,Nat.mul_mod,ha] at hk
  exact ⟨k/3,by omega⟩

private theorem index_bound {a n t b : ℕ} (h : n=a*(2+3*t)+1)
    (hBound : n<a*(2+3*b)+1) : t<b := by
  by_contra! hb
  have h' := Nat.mul_le_mul_left a (show 2+3*b≤2+3*t by omega)
  omega

private theorem candidate_pair {q : ℕ} (hq : q.Prime) (hq3 : q%3=2)
    (hStride : 64*65537∣q-1) (hBound : q < 146802881) : q=46138049 ∨ q=71304257 := by
  obtain ⟨k,hk⟩ := hStride
  have qEq : q=4194368*k+1 := ((Nat.sub_add_cancel hq.one_le).symm).trans (congrArg (· + 1) hk)
  obtain ⟨t,rt⟩ := signed_index (show 4194368%3=2 by decide) (qEq ▸ hq3)
  rw [rt] at qEq
  have ht := index_bound (b:=11) qEq hBound
  rcases small_progression t ht (qEq ▸ hq) with rfl|rfl
  · exact Or.inl qEq
  · exact Or.inr qEq

/-- No smaller prime in the necessary congruence classes can divide the binary sum. -/
theorem large_binary_recipient {q a : ℕ} (hq : q.Prime) (hq3 : q%3=2)
    (hStride : 64*65537∣q-1) (ha : 16∣a) (hd : q∣2^a+1) : 146802881≤q := by
  refine le_of_not_gt fun hBound => ?_
  rcases candidate_pair hq hq3 hStride hBound with hv|hv
  · exact exclude_odd_order (q:=46138049) (d:=720907) (hv ▸ hq)
      (by decide) ha ⟨360453,rfl⟩ cert11 (hv ▸ hd)
  · exact exclude_odd_order (q:=71304257) (d:=1114129) (hv ▸ hq)
      (by decide) ha ⟨557064,rfl⟩ cert17 (hv ▸ hd)

/-- Every power of 65537 dividing the binary exponent forces a cohort of repeated odd primes,
each supplied with odd multiplicity from both the binary component and an external odd component. -/
theorem binary_odd_cohort_ranked {n j : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2 ∣ n)
    (hEven : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=0)
    (ha : padicValNat 2 n % 32 = 16) (hj : 65537^j∣padicValNat 2 n) :
    ∃ f : Fin j → ℕ, Function.Injective f ∧ ∀ t,
      f t∈S ∧ f t≠65537 ∧ f t%3=2 ∧ 146802881 ≤ f t ∧ 64*65537^((t:ℕ)+1)∣f t-1 ∧
      Odd (padicValNat (f t) (2^padicValNat 2 n+1)) ∧
      ∃ q∈n.primeFactors, q≠2 ∧ q≠f t ∧ Odd (padicValNat (f t) (1+q^(n.factorization q))) := by
  let p : ℕ := 65537
  have haRep : ∃ k, Odd k ∧ padicValNat 2 n = 16*k := by
    exact ⟨(padicValNat 2 n)/16,Nat.odd_iff.mpr (by omega),by omega⟩
  obtain ⟨w,hw,hExp⟩ := Erdos1052FermatFourSource.odd_cofactor_of_seed_exponent
    ((by decide : Nat.Coprime 65537 16).pow_left j) haRep hj
  let x := (2^16 : ℕ)^w
  have hx3 : x%3=1 := by
    dsimp only [x]
    rw [Nat.pow_mod,show (2:ℕ)^16%3=1 by decide,one_pow]
    decide
  have hSeed : p ∣ x+1 := by
    rw [show p=(2:ℕ)^16+1 by decide]
    simpa only [x,one_pow] using Odd.nat_add_dvd_pow_add_pow (2^16 : ℕ) 1 hw
  have hPow : x^(p^j) = 2^(padicValNat 2 n) := by
    rw [hExp]
    dsimp only [x,p]
    rw [← pow_mul,← pow_mul]
    congr 1
    ring
  obtain ⟨f,hInj,hU⟩ := ranked_odd_cohort Erdos1052FermatFour.fermat_four_prime
    (by decide) (by decide) hx3 hSeed j
  refine ⟨f,hInj,?_⟩
  intro t
  obtain ⟨hz,hz2,hzp,hz3,hv,hOrder⟩ := hU t
  have hd := odd_value_dvd hz (Nat.succ_ne_zero _) hv
  let : Fact (f t).Prime := ⟨hz⟩
  have hnz : -(x : ZMod (f t)) ≠ 0 := by
    intro hx0
    rw [hx0,orderOf_zero] at hOrder
    exact (pow_ne_zero _ (by decide : (65537:ℕ)≠0)) hOrder.symm
  have hDiv : 65537^(t.val+1) ∣ f t-1 := hOrder ▸ ZMod.orderOf_dvd_card_sub_one hnz
  rw [hPow] at hv hd
  have hdn := dvd_n_of_dvd_two_pow_add_one hn hz hz2 (by simpa only [add_comm 1] using hd)
  have h64 := sixtyfour_dvd hz hz2 (show 16∣padicValNat 2 n from by omega) hd
  have hStride := ((by decide : Nat.Coprime 64 65537).pow_right (t.val+1)).mul_dvd_of_dvd_of_dvd h64 hDiv
  have smallStride : 64*65537∣f t-1 := (Nat.mul_dvd_mul_left 64 (dvd_pow_self 65537 (Nat.succ_ne_zero t.val))).trans hStride
  have hMin := large_binary_recipient hz hz3 smallStride (show 16∣padicValNat 2 n from by omega) hd
  have hZF := Nat.mem_primeFactors.mpr ⟨hz,hdn,hn.2.ne'⟩
  exact ⟨mem_S_of_mod3_two hn.2.ne' hS hEven hz hz2 hz3 hdn,hzp,hz3,hMin,hStride,hv,
    external_odd_source hn hz hz2 (hEven _ hZF hz3) hv⟩

end RankedBinaryPrimes

namespace GrahamProductBound
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen one_add_le_B mersenne_bound kernel_balance two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (nleaf_bound)

private theorem missing_three {m K K' : ℕ} {S P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (no3 : 3 ∉ P)
    (M : ℚ) (positive : 0 ≤ M)
    (hL : ∀ A : Finset ℕ, (∀p∈A, p.Prime ∧ p≠2 ∧ (p+1)/2^((p+1).factorization 2)≠1 ∧
      (∀c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈S)) →
      (∏p∈A, ((p:ℚ)+1)/((p:ℚ)-1)) ≤ M)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S) (hK0 : 0 < K)
    (E : (2^m+1)*K'*(∏ p ∈ P, (p+1))=2^(m+1)*K*(∏ p ∈ P,p))
    (hm : 10 ≤ m) :
    (2:ℚ) ≤ (1679360/1160649) * (((K':ℚ)/K) * M) := by
  classical
  let B (p : ℕ) : ℚ := if p=3 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have normal (p : ℕ) (hp : p∈P) : B p=((p:ℚ)+1)/((p:ℚ)-1) := by
    have hne : p≠3 := fun eq => no3 (eq ▸ hp)
    simp only [B,if_neg hne]
  have weights (p : ℕ) (hp : p∈P) :
      1+1/(p:ℚ) ≤ B p ∧ B p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    rw [normal p hp]
    exact ⟨one_add_le_B (hP p hp).1.two_le,le_refl _⟩
  obtain ⟨L,sub,leaf,pressure⟩ := master_gen hP hK hK0 E B weights
    (fun _ _ c hc _ _ bad => False.elim (bad (normal c hc)))
  let mixed (p : ℕ) := (p+1)/2^((p+1).factorization 2) ≠ 1
  have pos (p : ℕ) (hp : p∈L) : 0 < B p :=
    (by positivity : (0:ℚ) < 1+1/(p:ℚ)).trans_le (weights p (sub hp)).1
  have mixedBound : (L.filter mixed).prod B ≤ M := by
    refine (prod_le_prod (fun p hp => (pos p (mem_filter.mp hp).1).le)
      (fun p hp => (weights p (sub (mem_filter.mp hp).1)).2)).trans ?_
    exact hL _ (fun p hp => by
      obtain ⟨hl,nontriv⟩ := mem_filter.mp hp
      exact ⟨(hP p (sub hl)).1,(hP p (sub hl)).2,nontriv,leaf p hl⟩)
  have pureBound : (L.filter fun p => ¬mixed p).prod B ≤
      (8/6)*(32/30)*(128/126)*(2048/2047) := by
    have raw := mersenne_bound B (L.filter fun p => ¬mixed p)
      (fun p hp => (hP p (sub (mem_filter.mp hp).1)).1) (fun p hp => by
        have hval : (p+1)/2^((p+1).factorization 2)=1 := not_not.mp (mem_filter.mp hp).2
        have eq := Nat.ordProj_mul_ordCompl_eq_self (p+1) 2
        rw [hval,mul_one] at eq
        exact ⟨_,eq.symm⟩) (fun p hp =>
          ⟨pos p (mem_filter.mp hp).1,(weights p (sub (mem_filter.mp hp).1)).2⟩)
      (by norm_num [B])
    exact raw.trans (by norm_num [B])
  have both := mul_le_mul mixedBound pureBound
    (prod_nonneg (fun p hp => (pos p (mem_filter.mp hp).1).le)) positive
  rw [prod_filter_mul_prod_filter_not] at both
  have wp := one_div_le_one_div_of_le (by norm_num : (0:ℚ) < 2^10)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hm)
  have binary : 1+1/(2:ℚ)^m ≤ 1025/1024 := by norm_num at wp ⊢; linarith
  have kn : 0 ≤ (K':ℚ)/K := by positivity
  have estimate := mul_le_mul (mul_le_mul_of_nonneg_right binary kn) both
    (prod_nonneg fun p hp => (pos p hp).le) (mul_nonneg (by norm_num) kn)
  exact pressure.trans (estimate.trans (le_of_eq (by ring)))

/-- Without the Mersenne leaf 3, Graham's inequality forces a much larger
exceptional-prime product. The factor from the unitary abundancy uses the square
of each repeated prime. -/
theorem transfer {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (no3 : ¬3∣n)
    (ha : 10 ≤ padicValNat 2 n) (M : ℚ) (positive : 0≤M)
    (hL : ∀ A : Finset ℕ, (∀p∈A, p.Prime ∧ p≠2 ∧ (p+1)/2^((p+1).factorization 2)≠1 ∧
      (∀c : ℕ, c.Prime → c≠2 → c∣p+1 → c∈S)) →
      (∏p∈A, ((p:ℚ)+1)/((p:ℚ)-1)) ≤ M) :
    (2:ℚ) ≤ (1679360/1160649) * ((∏ z∈S,(1+1/(z:ℚ)^2))*M) := by
  classical
  let P := (n.primeFactors.erase 2).filter (fun z => z∉S)
  let K := ∏ z ∈ S, z^(n.factorization z)
  let K' := ∏ z ∈ S, (1+z^(n.factorization z))
  have de (z : ℕ) (hz : z∈S) : 2 ≤ n.factorization z :=
    ((hS z).1 hz).1.pow_dvd_iff_le_factorization h.2.ne' |>.mp ((hS z).1 hz).2.2
  have sub (z : ℕ) (hz : z∈S) : z∈n.primeFactors.erase 2 := by
    obtain ⟨prime,non2,square⟩ := (hS z).1 hz
    exact mem_erase.mpr ⟨non2,Nat.mem_primeFactors.mpr
      ⟨prime,(dvd_pow_self z (by decide : (2:ℕ)≠0)).trans square,h.2.ne'⟩⟩
  have exactS : (n.primeFactors.erase 2).filter (fun z => z∈S)=S := by
    ext z
    exact ⟨fun hz => (mem_filter.mp hz).2,fun hz => mem_filter.mpr ⟨sub z hz,hz⟩⟩
  have E := kernel_balance (N:=S) h (two_dvd_of_isUnitaryPerfect h) (fun z hz nz out => by
    have prime := Nat.prime_of_mem_primeFactors hz
    have pos := prime.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors hz)
    have notTwo : ¬2 ≤ n.factorization z := fun he => out ((hS z).2
      ⟨prime,nz,(prime.pow_dvd_iff_le_factorization h.2.ne').2 he⟩)
    omega)
  rw [exactS] at E
  have bound := missing_three (S:=S) (P:=P) (K:=K) (K':=K')
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1),
      ne_of_mem_erase (mem_filter.mp hp).1⟩)
    (fun hp => no3 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp hp).1)))
    M positive hL (fun c hc dv => by
      obtain ⟨z,hz,dz⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp dv
      obtain rfl := (Nat.prime_dvd_prime_iff_eq hc ((hS z).1 hz).1).mp (hc.dvd_of_dvd_pow dz)
      exact hz) (prod_pos fun z hz => pow_pos ((hS z).1 hz).1.pos _) E
    (by rwa [Nat.factorization_def n Nat.prime_two])
  have ratio : (K':ℚ)/K ≤ ∏ z∈S, (1+1/(z:ℚ)^2) := by
    dsimp only [K,K']
    push_cast
    rw [← prod_div_distrib]
    apply prod_le_prod (fun _ _ => by positivity)
    intro z hz
    have zpos : (0:ℚ) < z := by exact_mod_cast ((hS z).1 hz).1.pos
    have zbase : (1:ℚ) ≤ z := by exact_mod_cast ((hS z).1 hz).1.one_lt.le
    rw [add_div,div_self (pow_ne_zero _ zpos.ne'),add_comm]
    exact add_le_add_right (one_div_le_one_div_of_le (pow_pos zpos _)
      (pow_le_pow_right₀ zbase (de z hz))) _
  exact bound.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right ratio positive) (by norm_num))

end GrahamProductBound

/- A bound for leaves whose odd part contains a prime from a distinguished set. -/
namespace MixedPrimeFactors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (fiber_bound geom_bound smooth_bound)

theorem big_leaves {r : ℕ} (hr : 4≤r) (N L : Finset ℕ)
    (hN : ∀ s∈N, s.Prime ∧ N.card+4≤ s)
    (shape : ∀p∈L, ∃k j v : ℕ, 1≤k ∧ 0<v ∧ v≠1 ∧
      (∀s : ℕ, s.Prime → s∣v → s∈N) ∧ p+1=2^k*(v*r^j)) :
    (∏p∈L, ((p:ℚ)+1)/((p:ℚ)-1)) ≤
      ∏s∈N, (s:ℚ)/((s:ℚ)-3-(N.card:ℚ)) := by
  classical
  choose! k j v cert using shape
  let u (p : ℕ) := v p*r^(j p)
  let T := L.image u
  have four {w : ℕ} (hw : 0<w) (nw : w≠1) (pr : ∀s : ℕ, s.Prime → s∣w → s∈N) : 4≤w :=
    (show 4≤Nat.minFac w by have := (hN _ (pr _ (Nat.minFac_prime nw) (Nat.minFac_dvd w))).2; omega).trans
      (Nat.minFac_le hw)
  have uge (p : ℕ) (hp : p∈L) : 4≤u p := by
    obtain ⟨_,hv,hn,ps,_⟩ := cert p hp
    exact (four hv hn ps).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have fresh (w : ℕ) (hw : w∈T) :
      ∃b e : ℕ, 0<b ∧ b≠1 ∧ (∀s : ℕ, s.Prime → s∣b → s∈N) ∧ w=b*r^e := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
    obtain ⟨_,hv,hn,ps,_⟩ := cert p hp
    exact ⟨_,_,hv,hn,ps,rfl⟩
  choose! b e base using fresh
  let V := T.image b
  have vgood (v₀ : ℕ) (hv : v₀∈V) :
      v₀≠0 ∧ v₀≠1 ∧ (∀s : ℕ, s.Prime → s∣v₀ → s∈N) := by
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact ⟨(base w hw).1.ne',(base w hw).2.1,(base w hw).2.2.1⟩
  have fiber (v₀ : ℕ) (hv : v₀∈V) :
      (∏w∈T.filter (fun w => b w=v₀), (w:ℚ)/((w:ℚ)-2)) ≤ (v₀:ℚ)/((v₀:ℚ)-3) := by
    let D := T.filter (fun w => b w=v₀)
    have deq (w : ℕ) (hw : w∈D) : w=v₀*r^(e w) := by
      obtain ⟨ht,hb⟩ := mem_filter.mp hw
      simpa only [←hb] using (base w ht).2.2.2
    have dg (w : ℕ) (hw : w∈D) : (w:ℚ)=(v₀:ℚ)*(r:ℚ)^(e w) := by
      exact_mod_cast deq w hw
    have inj : Set.InjOn e D := by
      intro m hm n hn he
      exact (deq m hm).trans ((congrArg (fun x : ℕ => v₀*r^x) he).trans (deq n hn).symm)
    have vg := vgood v₀ hv
    have F := geom_bound (z:=r) (c:=2) (v:=v₀) (by omega) _ (D.image e) 0 rfl
      (by simpa using four (Nat.pos_of_ne_zero vg.1) vg.2.1 vg.2.2) (fun _ _ => Nat.zero_le _)
    rw [prod_image inj] at F
    change D.prod _ ≤ _
    calc
      _ = ∏w∈D, ((v₀:ℚ)*(r:ℚ)^(e w))/((v₀:ℚ)*(r:ℚ)^(e w)-2) := by
        exact prod_congr rfl fun w hw => by rw [dg w hw]
      _ ≤ _ := by
        simpa only [Nat.cast_ofNat,pow_zero,mul_one,show (2:ℚ)+1=3 by norm_num] using F
  have head (w : ℕ) (hw : w∈T) :
      (∏p∈L.filter (fun p => u p=w), ((p:ℚ)+1)/((p:ℚ)-1)) ≤ (w:ℚ)/((w:ℚ)-2) := by
    obtain ⟨p,hp,hu⟩ := mem_image.mp hw
    apply fiber_bound (by have := uge p hp; omega)
    intro t ht
    obtain ⟨htL,he⟩ := mem_filter.mp ht
    exact ⟨k t,(cert t htL).1,he ▸ (cert t htL).2.2.2.2⟩
  rw [← prod_fiberwise_of_maps_to (t:=T) (g:=u) (fun p hp => mem_image_of_mem _ hp)]
  refine (prod_le_prod (fun w _ => prod_nonneg fun p hp => ?_) head).trans ?_
  · have ps := (cert p (mem_filter.mp hp).1).2.2.2.2
    have hu := uge p (mem_filter.mp hp).1
    have ub : u p ≤ 2^(k p)*(u p) := Nat.le_mul_of_pos_left _ (by positivity)
    change p+1=2^(k p)*(u p) at ps
    have pq : (2:ℚ) ≤ p := by exact_mod_cast (show 2≤p by omega)
    exact div_nonneg (by positivity) (by linarith)
  · rw [← prod_fiberwise_of_maps_to (t:=V) (g:=b) (fun w hw => mem_image_of_mem _ hw)]
    refine (prod_le_prod (fun v₀ _ => prod_nonneg fun w hw => ?_) fiber).trans ?_
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp hw).1
      have low : (4:ℚ) ≤ u p := by exact_mod_cast uge p hp
      exact div_nonneg (by positivity) (by linarith)
    · exact_mod_cast smooth_bound N 3 (fun s hs => ⟨(hN s hs).1,by have := (hN s hs).2; omega⟩) V vgood

theorem combined {r : ℕ} (hr : 4≤r) (rp : r.Prime) (N L : Finset ℕ)
    (hN : ∀ s∈N, s.Prime ∧ N.card+4≤ s)
    (leaf : ∀p∈L, p.Prime ∧ p≠2 ∧ (p+1)/2^((p+1).factorization 2)≠1 ∧
      (∀s : ℕ, s.Prime → s≠2 → s∣p+1 → s∈insert r N))
    (D : ℚ) (positive : 0≤D)
    (pure_bound : ∀Q : Finset ℕ, (∀p∈Q, p.Prime) →
      (∀p∈Q, ∃k j:ℕ, 1≤k ∧ 1≤j ∧ p+1=2^k*r^j) →
      (∏p∈Q, ((p:ℚ)+1)/((p:ℚ)-1)) ≤ D) :
    (∏p∈L, ((p:ℚ)+1)/((p:ℚ)-1)) ≤
      D * (∏s∈N, (s:ℚ)/((s:ℚ)-3-(N.card:ℚ))) := by
  classical
  let k (p:ℕ) := (p+1).factorization 2
  let u (p:ℕ) := (p+1)/2^(k p)
  let j (p:ℕ) := (u p).factorization r
  let v (p:ℕ) := (u p)/r^(j p)
  have expand (p : ℕ) : p+1=2^(k p)*(v p*r^(j p)) := by
    rw [mul_comm (v p), Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]
  have xpos (p : ℕ) : 0<u p := Nat.ordCompl_pos 2 (Nat.succ_ne_zero p)
  have ypos (p : ℕ) : 0<v p := Nat.ordCompl_pos r (xpos p).ne'
  have kpos (p : ℕ) (hp : p∈L) : 1≤k p := by
    obtain ⟨prime,odd,_⟩ := leaf p hp
    obtain ⟨i,hi⟩ := prime.odd_of_ne_two odd
    exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) ⟨i+1,by omega⟩
  have supply (p : ℕ) (hp : p∈L) (s : ℕ) (sp : s.Prime) (hd : s∣v p) : s∈N := by
    have du := hd.trans (Nat.ordCompl_dvd (u p) r)
    have s2 : s≠2 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero p) du
    have sr : s≠r := by
      rintro rfl
      exact Nat.not_dvd_ordCompl rp (xpos p).ne' hd
    exact (mem_insert.mp ((leaf p hp).2.2.2 _ sp s2 (du.trans (Nat.ordCompl_dvd (p+1) 2)))).resolve_left sr
  let weight (p:ℕ) := ((p:ℚ)+1)/((p:ℚ)-1)
  have lp := pure_bound (L.filter fun p => v p=1)
    (fun p hp => (leaf p (mem_filter.mp hp).1).1) (fun p hp => by
      obtain ⟨hl,hv⟩ := mem_filter.mp hp
      have eq := expand p
      rw [hv,one_mul] at eq
      have jp : 1≤j p := by
        by_contra! ng
        have je : j p=0 := by omega
        have el := Nat.ordProj_mul_ordCompl_eq_self (u p) r
        change r^(j p)*v p=u p at el
        rw [je,pow_zero,hv,mul_one] at el
        exact (leaf p hl).2.2.1 el.symm
      exact ⟨k p,j p,kpos p hl,jp,eq⟩)
  have lb := big_leaves hr N (L.filter fun p => ¬v p=1) hN (fun p hp => by
    obtain ⟨hl,diff⟩ := mem_filter.mp hp
    exact ⟨k p,j p,v p,kpos p hl,ypos p,diff,supply p hl,expand p⟩)
  change L.prod weight ≤ _
  rw [← prod_filter_mul_prod_filter_not L (fun p => v p=1) weight]
  apply mul_le_mul lp lb _ positive
  apply prod_nonneg
  intro p hp
  have pp := (leaf p (mem_filter.mp hp).1).1.two_le
  have pp' : (2:ℚ) ≤ p := by exact_mod_cast pp
  exact div_nonneg (by positivity) (by linarith)

end MixedPrimeFactors

/- Prime leaf estimates after removing composite candidates from the first exponent row. -/
namespace PurePrimeFactors
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound fiber_bound B_nonneg)

private theorem rectangle {r : ℕ} (hr : 4≤r) (d : ℕ) (A Q : Finset ℕ)
    (hA : ∀ p∈A, 2≤p) (hp : ∀ p∈Q, p.Prime)
    (hf : ∀ p∈Q, ∃ k j : ℕ, 1≤k ∧ 1≤j ∧ p+1=2^k*r^j)
    (finite : ∀ p k : ℕ, p.Prime → 1≤k → k≤d → p+1=2^k*r → p∈A) :
    ∏ p∈Q,(((p : ℚ)+1)/((p : ℚ)-1)) ≤ (∏ p∈A,(((p : ℚ)+1)/((p : ℚ)-1)))*(((2^d*r : ℕ):ℚ)/(((2^d*r : ℕ):ℚ)-2))*
      ((r : ℚ)^2/((r : ℚ)^2-3)) := by
  classical
  let W (p : ℕ) : ℚ := ((p : ℚ)+1)/((p : ℚ)-1)
  choose! K J sk using hf
  let row := Q.filter (fun p => J p=1)
  let high := Q.filter (fun p => ¬J p=1)
  let core := row.filter (fun p => K p≤d)
  let tail := row.filter (fun p => ¬K p≤d)
  have iscr (p : ℕ) (hm : p∈row) : p+1=2^(K p)*r := by
    obtain ⟨inside,one⟩ := mem_filter.mp hm
    simpa [one] using (sk p inside).2.2
  have core_in : core⊆A := by
    intro p hm
    obtain ⟨first,small⟩ := mem_filter.mp hm
    have inside := (mem_filter.mp first).1
    exact finite p (K p) (hp p inside) (sk p inside).1 small (iscr p first)
  have weightQ (F : Finset ℕ) (inc : F⊆Q) : 0≤∏p∈F,W p :=
    Finset.prod_nonneg (fun p h => B_nonneg (hp p (inc h)).one_lt.le)
  have weightA : 0≤∏p∈A,W p :=
    Finset.prod_nonneg (fun p h => B_nonneg (by have := hA p h;omega))
  have qhigh : high⊆Q := filter_subset _ _
  have qtail : tail⊆Q := (filter_subset _ _).trans (filter_subset _ _)
  have front : ∏p∈core,W p ≤ ∏p∈A,W p := by
    apply prod_le_prod_of_subset_of_one_le core_in
    · intro p h
      exact B_nonneg (by have := hA p (core_in h); omega)
    · intro p h _
      have hbig := hA p h
      have hh : (2 : ℚ)≤p := by exact_mod_cast hbig
      change 1≤((p:ℚ)+1)/((p:ℚ)-1)
      apply (le_div_iff₀ (by linarith)).mpr
      linarith
  have wide : 3≤2^d*r := by
    have sw := Nat.le_mul_of_pos_left r (pow_pos (by decide : 0<2) d)
    omega
  have back : ∏p∈tail,W p ≤ ((2^d*r : ℕ):ℚ)/(((2^d*r : ℕ):ℚ)-2) := by
    apply fiber_bound wide
    intro p hm
    obtain ⟨first,large⟩ := mem_filter.mp hm
    refine ⟨K p-d, by omega, ?_⟩
    rw [iscr p first, ←mul_assoc, ←pow_add,show K p-d+d=K p by omega]
  have upper : ∏p∈high,W p ≤ (r : ℚ)^2/((r : ℚ)^2-3) := by
    apply zleaf_bound hr 2 (by decide)
    intro p hm
    obtain ⟨inside,ex⟩ := mem_filter.mp hm
    obtain ⟨kp,jp,shape⟩ := sk p inside
    exact ⟨K p,J p,kp,by omega,shape⟩
  have frontback := mul_le_mul front back (weightQ tail qtail) weightA
  have frontpos : 0≤(∏p∈A,W p)*(((2^d*r : ℕ):ℚ)/(((2^d*r : ℕ):ℚ)-2)) := by
    apply mul_nonneg weightA
    have bnd : (3 : ℚ)≤(2^d*r : ℕ) := by exact_mod_cast wide
    exact div_nonneg (by linarith) (by linarith)
  have total := mul_le_mul frontback upper (weightQ high qhigh) frontpos
  have row_split := prod_filter_mul_prod_filter_not row (fun p => K p≤d) W
  have all_split := prod_filter_mul_prod_filter_not Q (fun p => J p=1) W
  change (∏p∈core,W p)*(∏p∈tail,W p) = ∏p∈row,W p at row_split
  change (∏p∈row,W p)*(∏p∈high,W p) = ∏p∈Q,W p at all_split
  rwa [row_split,all_split] at total

/-- For a finite set of prime leaves with successors of the form 2^k r^j, k,j positive. -/
theorem leaf_bound {r : ℕ} (hr : 4≤r) (Q : Finset ℕ) (hp : ∀ p∈Q, p.Prime)
    (hf : ∀ p∈Q, ∃ k j : ℕ, 1≤k ∧ 1≤j ∧ p+1=2^k*r^j) :
    ∏ p∈Q,(((p : ℚ)+1)/((p : ℚ)-1)) ≤
      (if r=5 then (20/18)*(80/78)*(320/318)*(25/22)
       else if r=7 then (14/12)*(112/110)*(49/46)
       else if r=11 then (22/20)*(121/118)
       else (r : ℚ)/((r : ℚ)-3)) := by
  by_cases h5 : r=5
  · subst r
    have classif (p k : ℕ) (prime : p.Prime) (lo : 1≤k) (hi : k≤6) (eqn : p+1=2^k*5) :
        p∈({19,79} : Finset ℕ) := by
      interval_cases k <;> norm_num at eqn <;> obtain rfl : p = _ := Nat.eq_sub_of_add_eq eqn <;>
        first | decide | norm_num at prime
    have q := rectangle hr 6 {19,79} Q (by intro p h; simp at h; omega) hp hf classif
    exact q.trans (by norm_num [Finset.prod_insert,Finset.prod_singleton])
  by_cases h7 : r=7
  · subst r
    have classif (p k : ℕ) (prime : p.Prime) (lo : 1≤k) (hi : k≤4) (eqn : p+1=2^k*7) :
        p∈({13} : Finset ℕ) := by
      interval_cases k <;> norm_num at eqn <;> obtain rfl : p = _ := Nat.eq_sub_of_add_eq eqn <;>
        first | decide | norm_num at prime
    have q := rectangle hr 4 {13} Q (by intro p h; simp at h; omega) hp hf classif
    exact q.trans (by norm_num)
  by_cases h11 : r=11
  · subst r
    have classif (p k : ℕ) (prime : p.Prime) (lo : 1≤k) (hi : k≤1) (eqn : p+1=2^k*11) :
        p∈(∅ : Finset ℕ) := by
      obtain rfl : k=1 := by omega
      norm_num at eqn
      obtain rfl : p=21 := by omega
      norm_num at prime
    have q := rectangle hr 1 ∅ Q (by simp) hp hf classif
    exact q.trans (by norm_num)
  have q := zleaf_bound hr 1 (by decide) Q hf
  simpa [h5,h7,h11] using q

end PurePrimeFactors

/- Small repeated primes outside every chosen stage of the 65537 ladder. -/
namespace SmallRepeatedPrimes
open Finset

set_option maxHeartbeats 800000 in
theorem extra_small {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (no3 : ¬3∣n)
    (ha : 10 ≤ padicValNat 2 n) (hk : S.card≤900) (hf : 65537∈S) (hr : r∈S)
    (rf : r≠65537) : ∃s∈S, s≠65537 ∧ s≠r ∧ s<146802881 := by
  classical
  by_contra! none
  let N := S.erase r
  let T := N.erase 65537
  have tag : insert r N=S := insert_erase hr
  have rN : r∉N := notMem_erase _ _
  have fN : 65537∈N := mem_erase.mpr ⟨rf.symm,hf⟩
  have nc : N.card ≤ 899 := by
    change (S.erase r).card ≤ 899
    rw [card_erase_of_mem hr]
    omega
  have tc : T.card ≤ 900 := by
    change (N.erase 65537).card ≤ 900
    rw [card_erase_of_mem fN]
    omega
  have cutoff {x : ℕ} (hx : x∈T) : 146802881≤x :=
    none x (mem_erase.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1 (mem_erase.mp (mem_erase.mp hx).2).1
  have floorN {x:ℕ} (hx:x∈N) : 65537≤x := by
    by_cases eq : x=65537
    · omega
    have := cutoff (mem_erase.mpr ⟨eq,hx⟩)
    omega
  obtain ⟨rp,r2,rsq⟩ := (hS r).1 hr
  have r3 : r≠3 := fun eq => no3 (eq ▸ ((dvd_pow_self r (by decide : (2:ℕ)≠0)).trans rsq))
  have r5 : 5≤r := by
    have r4 : r≠4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ rp)
    have := rp.two_le
    omega
  let U (r : ℕ) : ℚ := if r=5 then (20/18)*(80/78)*(320/318)*(25/22)
    else if r=7 then (14/12)*(112/110)*(49/46)
    else if r=11 then (22/20)*(121/118)
    else (r:ℚ)/((r:ℚ)-3)
  let H (x:ℕ) : ℚ := 1+1/(x:ℚ)^2
  have u0 : 0≤U r := by
    have r5' : (5:ℚ)≤r := by exact_mod_cast r5
    dsimp only [U]
    split_ifs <;> try norm_num
    exact div_nonneg (by positivity) (by linarith)
  have hm {x y : ℕ} (lo : 1≤y) (le : y≤x) : H x ≤ H y := by
    have yh : (1:ℚ)≤y := by exact_mod_cast lo
    have xy : (y:ℚ)≤x := by exact_mod_cast le
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀
      (by positivity) xy 2)) _
  let V (x:ℕ) : ℚ := (x:ℚ)/((x:ℚ)-3-(N.card:ℚ))
  let W (x:ℕ) : ℚ := H x*((x:ℚ)/((x:ℚ)-902))
  let G (x:ℕ) : ℚ := H x*V x
  have nq : (N.card:ℚ)≤899 := by exact_mod_cast nc
  have hpos (x:ℕ) : 0≤H x := by dsimp [H]; positivity
  have vpos {x:ℕ} (hx:x∈N) : 0≤V x := by
    have fx : (65537:ℚ)≤x := by exact_mod_cast floorN hx
    exact div_nonneg (by positivity) (by linarith)
  have gpos {x:ℕ} (hx:x∈N) : 0≤G x := mul_nonneg (hpos _) (vpos hx)
  have cap {x y:ℕ} (hxy : y≤x) (hy : 65537≤y) : G x ≤ W y := by
    have hy' : (65537:ℚ)≤y := by exact_mod_cast hy
    have le' : (y:ℚ)≤x := by exact_mod_cast hxy
    apply mul_le_mul (hm (by omega) hxy) _ (div_nonneg (by positivity) (by linarith)) (hpos _)
    apply (div_le_div_iff₀ (by linarith) (by linarith)).2
    nlinarith [mul_nonneg (show (0:ℚ)≤y by positivity) (show (0:ℚ)≤899-(N.card:ℚ) by linarith)]
  have positive : 0≤U r*N.prod V := mul_nonneg u0 (prod_nonneg fun _ hz => vpos hz)
  have ns (s:ℕ) (hs:s∈N) : s.Prime ∧ N.card+4≤ s :=
    ⟨((hS s).1 (mem_of_mem_erase hs)).1,by have := floorN hs; omega⟩
  have B := GrahamProductBound.transfer h hS no3 ha _ positive (fun L hl =>
    MixedPrimeFactors.combined (by omega : 4≤r) rp N L ns (fun p hp => tag.symm ▸ hl p hp)
      (U r) u0 (PurePrimeFactors.leaf_bound (by omega : 4≤r)))
  change 2 ≤ (1679360/1160649:ℚ)*(S.prod H*(U r*N.prod V)) at B
  rw [←tag,prod_insert rN] at B
  have total : 2 ≤ (1679360/1160649:ℚ)*(H r*U r)*(N.prod G) := by
    change 2 ≤ (1679360/1160649:ℚ)*(H r*U r)*(∏z∈N,H z*V z)
    rw [prod_mul_distrib]
    exact B.trans (le_of_eq (by ring))
  rw [←mul_prod_erase N G fN] at total
  change 2 ≤ (1679360/1160649:ℚ)*(H r*U r)*(G 65537*T.prod G) at total
  have tail : T.prod G ≤ (W 146802881)^900 := calc
    _ ≤ ∏ _∈T, W 146802881 := prod_le_prod (fun _ hz => gpos (mem_of_mem_erase hz))
      (fun _ hz => cap (cutoff hz) (by decide))
    _ = (W 146802881)^T.card := prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by norm_num [W,H]) tc
  have pbase : W 146802881 ≤ 1/(1+ -(1/160000:ℚ)) := by norm_num [W,H]
  have bern : 1+(900:ℚ)*(-(1/160000:ℚ)) ≤ (1+ -(1/160000:ℚ))^900 :=
    one_add_mul_le_pow (by norm_num) 900
  have down : (159100/160000:ℚ) ≤ (1+ -(1/160000:ℚ))^900 :=
    le_trans (le_of_eq (by norm_num)) bern
  have pbound : (W 146802881)^900 ≤ 1600/1591 := calc
    _ ≤ (1/(1+ -(1/160000:ℚ)))^900 := pow_le_pow_left₀ (by norm_num [W,H]) pbase _
    _ = 1/(1+ -(1/160000:ℚ))^900 := by rw [div_pow,one_pow]
    _ ≤ 1/(159100/160000:ℚ) := one_div_le_one_div_of_le (by norm_num) down
    _ = _ := by norm_num
  have all := mul_le_mul (cap (x:=65537) (y:=65537) le_rfl le_rfl) (tail.trans pbound)
    (prod_nonneg fun _ hz => gpos (mem_of_mem_erase hz)) (by norm_num [W,H])
  have scaled := total.trans (mul_le_mul_of_nonneg_left all
    (mul_nonneg (by norm_num) (mul_nonneg (hpos _) u0)))
  let C : ℚ := (1679360/1160649)*(W 65537*(1600/1591))
  have final : 2≤ C*(H r*U r) := scaled.trans (le_of_eq (by dsimp only [C]; ring))
  by_cases h5 : r=5
  · subst r; norm_num [C,H,W,U] at final
  by_cases h7 : r=7
  · subst r; norm_num [C,H,W,U] at final
  by_cases h11 : r=11
  · subst r; norm_num [C,H,W,U] at final
  have r13 : 13≤r := by
    by_contra! small
    have check : ∀ i : Fin 13, i.val.Prime → 5 ≤ i.val → i.val=5 ∨ i.val=7 ∨ i.val=11 := by decide
    exact (check ⟨r,by omega⟩ rp r5).elim h5 (fun h => h.elim h7 h11)
  have r13' : (13:ℚ)≤r := by exact_mod_cast r13
  have umax : U r ≤ (13/10:ℚ) := by
    simp only [U,if_neg h5,if_neg h7,if_neg h11]
    apply (div_le_div_iff₀ (by linarith only [r13']) (by norm_num)).2
    linarith only [r13']
  have endgame := final.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (hm (by decide) r13) umax u0 (hpos 13)) (by norm_num [C,H,W]))
  norm_num [C,H,W] at endgame

theorem two_small {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2∣n) (no3 : ¬3∣n)
    (ha : 10 ≤ padicValNat 2 n) (hk : S.card≤900) (hf : 65537∈S)
    (hq : q∈S) (hne : q≠65537) :
    ∃ x∈S, ∃ y∈S, x≠65537 ∧ y≠65537 ∧ x≠y ∧ x<146802881 ∧ y<146802881 := by
  obtain ⟨x,hx,xf,_,xs⟩ := extra_small h hS no3 ha hk hf hq hne
  obtain ⟨y,hy,yf,yx,ys⟩ := extra_small h hS no3 ha hk hf hx xf
  exact ⟨x,hx,y,hy,xf,yf,yx.symm,xs,ys⟩

end SmallRepeatedPrimes

namespace BinarySourceBounds

/-- Distinct positive divisors give distinct integers in the interval from 1 to the source. -/
theorem source_card_le {a : ℕ} {T : Finset ℕ} (h : ∀ r ∈ T, r ∣ 2^a+1) :
    T.card ≤ 2^a+1 := by
  have src : 0 < 2^a+1 := Nat.zero_lt_succ _
  have sub : T ⊆ Finset.Icc 1 (2^a+1) := by
    intro r hr
    exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (h r hr) src, Nat.le_of_dvd src (h r hr)⟩
  simpa using Finset.card_le_card sub

/-- The same bound stated with the natural p-adic valuation. -/
theorem odd_padic_card_le {a : ℕ} {T : Finset ℕ}
    (h : ∀ r ∈ T, r.Prime ∧ Odd (padicValNat r (2^a+1))) : T.card ≤ 2^a+1 := by
  apply source_card_le
  intro r hr
  obtain ⟨prime,odd⟩ := h r hr
  let _ : Fact r.Prime := ⟨prime⟩
  exact (dvd_iff_padicValNat_ne_zero (Nat.succ_ne_zero _)).mpr (Odd.pos odd).ne'

/-- Every binary source divisor has signed base order dividing the odd part of a. -/
theorem order_dvd_odd_part {a r : ℕ} (ha : a%32=16) (hr : r∣2^a+1) :
    orderOf (-(65536 : ZMod r)) ∣ a/16 := by
  have odd : Odd (a/16) := Nat.odd_iff.mpr (by omega)
  have prod : 16*(a/16)=a := by omega
  have modzero : (2 : ZMod r)^a+1=0 := by
    simpa only [Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_zero_iff _ r).mpr hr
  apply orderOf_dvd_of_pow_eq_one
  rw [odd.neg_pow,show (65536 : ZMod r)=(2 : ZMod r)^16 by norm_num,← pow_mul,prod]
  exact neg_eq_iff_eq_neg.mpr (eq_neg_of_add_eq_zero_left modzero)

theorem order_le {a r : ℕ} (ha : a%32=16) (hr : r∣2^a+1) :
    orderOf (-(65536 : ZMod r)) ≤ a :=
  (Nat.le_of_dvd (by omega : 0<a/16) (order_dvd_odd_part ha hr)).trans (Nat.div_le_self a 16)

end BinarySourceBounds

/-- For small kernels, two repeated primes lie below every ranked binary
recipient, and the Fermat prime is a third distinct member. -/
theorem ranked_card_lower {n j : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r∈S ↔ r.Prime ∧ r≠2 ∧ r^2∣n) (no3 : ¬3∣n)
    (amin : 10 ≤ padicValNat 2 n) (even : ∀ r∈n.primeFactors, r%3=2 → n.factorization r%2=0)
    (ha : padicValNat 2 n%32=16) (hP : 65537∈S) (hPa : 65537∣padicValNat 2 n)
    (small : S.card≤900) (hj : 65537^j∣padicValNat 2 n) : j+3≤S.card := by
  classical
  obtain ⟨g,_,gprop⟩ := RankedBinaryPrimes.binary_odd_cohort_ranked hn hS even ha
    (j:=1) (by simpa only [pow_one] using hPa)
  obtain ⟨gm,gp,_⟩ := gprop 0
  obtain ⟨s,sm,sp,_,sl⟩ := SmallRepeatedPrimes.extra_small hn hS no3 amin small hP gm gp
  obtain ⟨t,tm,tp,ts,tl⟩ := SmallRepeatedPrimes.extra_small hn hS no3 amin small hP sm sp
  obtain ⟨f,inj,prop⟩ := RankedBinaryPrimes.binary_odd_cohort_ranked hn hS even ha hj
  let T := ((S.erase 65537).erase s).erase t
  have lower : j≤T.card := by
    rw [← Fintype.card_fin j, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn f
    · intro i _
      obtain ⟨mem,np,_,big,_⟩ := prop i
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨np,mem⟩⟩⟩
    · exact inj.injOn
  have sm' := Finset.mem_erase.mpr ⟨sp,sm⟩
  have tm' := Finset.mem_erase.mpr ⟨ts,Finset.mem_erase.mpr ⟨tp,tm⟩⟩
  have pcard := Finset.card_erase_add_one hP
  have scard := Finset.card_erase_add_one sm'
  have tcard := Finset.card_erase_add_one tm'
  dsimp only [T] at lower
  omega


open scoped Classical

/-- Bound the number of repeated primes with odd contributions from two sources. -/
def H1 : Prop :=
  ∃ J : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    ((∃ q ∈ S, 146802881 ≤ q ∧ q % 3 = 2 ∧ 64 * 65537 ∣ q-1) ∧
      (S.card ≤ 900 →
        (∃ x ∈ S, ∃ y ∈ S, x ≠ 65537 ∧ y ≠ 65537 ∧ x ≠ y ∧ x < 146802881 ∧ y < 146802881) ∧
        (∀ i, 65537^i ∣ padicValNat 2 n → i+3 ≤ S.card))) →
    (S.filter (fun z => 146802881 ≤ z ∧ z % 3 = 2 ∧ 64 * 65537 ∣ z-1 ∧
      Odd (padicValNat z (2 ^ padicValNat 2 n + 1)) ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ Odd (padicValNat z (1 + q ^ n.factorization q)))).card ≤ J

/-- Bound the prime-power orders other than powers of 65537 on simple prime divisors of the binary component. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    ((∃ q ∈ S, 146802881 ≤ q ∧ q % 3 = 2 ∧ 64 * 65537 ∣ q-1) ∧
      (S.card ≤ 900 →
        (∃ x ∈ S, ∃ y ∈ S, x ≠ 65537 ∧ y ≠ 65537 ∧ x ≠ y ∧ x < 146802881 ∧ y < 146802881) ∧
        (∀ i, 65537^i ∣ padicValNat 2 n → i+3 ≤ S.card))) →
    ∀ r ∈ n.primeFactors, n.factorization r = 1 → r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ q i : ℕ, q.Prime → q ≠ 65537 → orderOf (-(65536 : ZMod r)) = q ^ (i + 1) → q ^ (i + 1) ≤ B

/-- Bound the prime-power orders other than powers of 65537 on repeated prime divisors of the binary component. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    65537 ∣ padicValNat 2 n →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = padicValNat 65537 (padicValNat 2 n) + 1 →
    (∀ j, 65537 ^ j ∣ padicValNat 2 n → j + 1 ≤ S.card) →
    ((∃ q ∈ S, 146802881 ≤ q ∧ q % 3 = 2 ∧ 64 * 65537 ∣ q-1) ∧
      (S.card ≤ 900 →
        (∃ x ∈ S, ∃ y ∈ S, x ≠ 65537 ∧ y ≠ 65537 ∧ x ≠ y ∧ x < 146802881 ∧ y < 146802881) ∧
        (∀ i, 65537^i ∣ padicValNat 2 n → i+3 ≤ S.card))) →
    ∀ r ∈ S, r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ q i : ℕ, q.Prime → q ≠ 65537 → orderOf (-(65536 : ZMod r)) = q ^ (i + 1) → q ^ (i + 1) ≤ B

/-- Each power of the Fermat prime costs a distinct two-source recipient.
Every prime power in the complementary factor is an exact order on one
of the two types of binary source prime. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  classical
  rintro ⟨J,hJ⟩ ⟨B,hB⟩ ⟨C,hC⟩
  let M := max B C
  refine ⟨16 * 65537^J * M.factorial, ?_⟩
  intro n hn S hS hc fail no3 amin simple even hit card src ha hP hPa val ranks
  have kernel : (∃ q ∈ S, 146802881 ≤ q ∧ q % 3 = 2 ∧ 64 * 65537 ∣ q-1) ∧
      (S.card≤900 →
        (∃ x ∈ S, ∃ y ∈ S, x ≠ 65537 ∧ y ≠ 65537 ∧ x ≠ y ∧ x < 146802881 ∧ y < 146802881) ∧
        (∀ i, 65537^i ∣ padicValNat 2 n → i+3 ≤ S.card)) := by
    obtain ⟨f,_,prop⟩ := RankedBinaryPrimes.binary_odd_cohort_ranked hn hS even ha
      (j:=1) (by simpa only [pow_one] using hPa)
    obtain ⟨mem,np,res,lower,stride,_,_⟩ := prop 0
    have dv : 64 * 65537 ∣ f 0 - 1 := by simpa using stride
    refine ⟨⟨f 0,mem,lower,res,dv⟩,fun small => ⟨?_,?_⟩⟩
    · exact SmallRepeatedPrimes.two_small hn hS no3 (by omega) small hP mem np
    · exact fun _ hi => ranked_card_lower hn hS no3 (by omega) even ha hP hPa small hi
  specialize hJ n hn S hS hc fail no3 amin simple even hit card src ha hP hPa val ranks kernel
  specialize hB n hn S hS hc fail no3 amin simple even hit card src ha hP hPa val ranks kernel
  specialize hC n hn S hS hc fail no3 amin simple even hit card src ha hP hPa val ranks kernel
  let m := padicValNat 2 n / 16
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp only [m]; omega)
  have am : padicValNat 2 n = 16*m := by dsimp only [m]; omega
  let j := m.factorization 65537
  let w := ordCompl[65537] m
  have jw : 65537^j*w=m := Nat.ordProj_mul_ordCompl_eq_self m 65537
  have hj : 65537^j ∣ padicValNat 2 n := am ▸ dvd_mul_of_dvd_right (Nat.ordProj_dvd m 65537) 16
  obtain ⟨f,inj,props⟩ := RankedBinaryPrimes.binary_odd_cohort_ranked hn hS even ha hj
  have jle : j ≤ J := by
    apply le_trans _ hJ
    rw [← Fintype.card_fin j, ← Finset.card_univ]
    apply Finset.card_le_card_of_injOn f
    · intro t _
      obtain ⟨hs,_,r3,lower,div,v,d⟩ := props t
      have basic := (Nat.mul_dvd_mul_left 64 (dvd_pow_self 65537 (Nat.succ_ne_zero t.val))).trans div
      exact Finset.mem_filter.mpr ⟨hs,lower,r3,basic,v,d⟩
    · exact inj.injOn
  have wp : w ≠ 0 := (Nat.ordCompl_pos 65537 hm.pos.ne').ne'
  have fact : w ∣ M.factorial := by
    apply BinarySourceOrders.cofactor_dvd_factorial wp
    intro q hq dq
    have qp : q ≠ 65537 := by
      rintro rfl
      exact Nat.not_dvd_ordCompl Erdos1052FermatFour.fermat_four_prime hm.pos.ne' dq
    have ep := (hq.dvd_iff_one_le_factorization wp).mp dq
    obtain ⟨i,ei⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w.factorization q ≠ 0)
    rw [ei]
    have power : q^(i+1)∣m := by
      change q^i.succ ∣ m
      rw [←ei]
      exact (Nat.ordProj_dvd w q).trans (Nat.ordCompl_dvd m 65537)
    obtain ⟨r,hr,r2,div,ord⟩ := BinarySourceOrders.realize_on_source hq hm power
    rw [←am] at div
    have dn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1.dvd_n_of_dvd_two_pow_add_one
      hn hr r2 (by simpa only [Nat.add_comm 1] using div)
    have rf := Nat.mem_primeFactors.mpr ⟨hr,dn,hn.2.ne'⟩
    by_cases one : n.factorization r = 1
    · exact (hB r rf one div q i hq qp ord).trans (le_max_left _ _)
    · have pos := (hr.dvd_iff_one_le_factorization hn.2.ne').mp dn
      have member := (hS r).mpr ⟨hr,r2,(hr.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
      exact (hC r member div q i hq qp ord).trans (le_max_right _ _)
  calc
    padicValNat 2 n = 16 * (65537^j * w) := by rw [jw,am]
    _ ≤ 16 * (65537^J * M.factorial) := Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) jle) (Nat.le_of_dvd (Nat.factorial_pos _) fact))
    _ = _ := (Nat.mul_assoc ..).symm


/-- A bound on the binary exponent bounds both its divisors and their
orders, so the three remaining uniform estimates are also necessary. -/
theorem equivalent_bounds : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 ↔ H1 ∧ H2 ∧ H3 := by
  classical
  constructor
  · rintro ⟨A,hA⟩
    refine ⟨⟨2^A+1,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩
    all_goals intro n hn S hS hc fail no3 amin simple even hit card src ha hP hPa val ranks _
    all_goals have bounded := hA n hn S hS hc fail no3 amin simple even hit card src ha hP hPa val ranks
    · apply le_trans _ (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0 < 2) bounded) 1)
      apply BinarySourceBounds.odd_padic_card_le
      intro r hr
      obtain ⟨mem,_,_,_,v,_⟩ := Finset.mem_filter.mp hr
      exact ⟨((hS r).mp mem).1,v⟩
    · intro r _ _ div q i _ _ ord
      rw [←ord]
      exact (BinarySourceBounds.order_le ha div).trans bounded
    · intro r _ div q i _ _ ord
      rw [←ord]
      exact (BinarySourceBounds.order_le ha div).trans bounded
  · rintro ⟨h₁,h₂,h₃⟩
    exact main h₁ h₂ h₃


end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
