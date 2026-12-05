import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3
import Mathlib

/-!
# Prime paths from 23 and 31 in the residual exponent-eleven balance

The two marked primes have unique increasing paths to divisors of the binary seed.
When both paths terminate at the same divisor, the first meeting prime is at least
2851 and its successor is divisible by twice the product of the two distinct children.
Otherwise there are disjoint sets of descendants. Every residual seed prime is at least
1697. Its predecessor is divisible by 32r for some prime r ≥ 53 dividing a/8. Cancelling
all non-seed factors gives the exact squarefree product for (2^a+1)/257, so uniform
bounds on the seed primes in the two cases suffice. The starting cancellation is
from @kaleidoKurt's reduction #43647.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1
open Finset

/-- If the eighth power of x is minus one, x has order sixteen. A square root
of x, when it exists, has order thirty-two. -/
private theorem order_from_half {q : ℕ} [Fact q.Prime] {x : ZMod q} {k : ℕ}
    (hne : (-1 : ZMod q) ≠ 1) (h : x^(2^k) = -1) :
    2^(k+1) ∣ q-1 := by
  have hn : x^(2^k) ≠ 1 := h ▸ hne
  have hf : x^(2^(k+1)) = 1 := by rw [pow_succ, pow_mul, h]; norm_num
  have hh := orderOf_eq_prime_pow (p := 2) hn hf
  have hpos : 0 < 2^k := by positivity
  have hx : x ≠ 0 := by
    intro e
    rw [e, zero_pow hpos.ne'] at h
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod q) ≠ 0)) h.symm
  rw [← hh]
  exact ZMod.orderOf_dvd_card_sub_one hx

/-- Each residual prime of the binary seed is 1 modulo 32r for some prime
r at least 53 dividing a/8. In particular it is at least 1697. -/
theorem large_seed {a q : ℕ} (h8 : a%16=8) (pq : q.Prime) (q2 : q≠2) (q257 : q≠257)
    (avoid : ∀ d : ℕ, 1 ≤ d → d ≤ 400 →
      d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a%(2*d)≠d)
    (hd : q ∣ 2^a+1) : ∃ r : ℕ, r.Prime ∧ 53 ≤ r ∧ r ∣ a/8 ∧ 32*r ∣ q-1 ∧ 1697 ≤ q := by
  let : Fact q.Prime := ⟨pq⟩
  let m := a/8
  have ha : 8*m=a := by dsimp [m]; omega
  have hm : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have twoNZ : (2 : ZMod q) ≠ 0 := by
    have hq : ¬ q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp h)
    exact_mod_cast mt (ZMod.natCast_eq_zero_iff 2 q).mp hq
  have mn : (-1 : ZMod q) ≠ 1 := by
    intro h
    apply twoNZ
    linear_combination -h
  have zero : ((2:ZMod q)^a)+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have powA : (2:ZMod q)^a = -1 := eq_neg_of_add_eq_zero_left zero
  have hhalf : ((2:ZMod q)^m)^8 = -1 := by rw [← pow_mul, Nat.mul_comm m 8, ha, powA]
  have div16 := order_from_half (x := (2:ZMod q)^m) (k:=3) mn hhalf
  have h8q : q%8=1 := by norm_num at div16; have := pq.two_le; omega
  obtain ⟨b, hb⟩ := (ZMod.exists_sq_eq_two_iff q2).mpr (Or.inl h8q)
  have b2 : b^2=(2:ZMod q) := by simpa [pow_two] using hb.symm
  have halfB : (b^m)^16 = -1 := by
    calc (b^m)^16 = (b^2)^(m*8) := by rw [← pow_mul, ← pow_mul]; congr 1; omega
         _ = -1 := by rw [b2, Nat.mul_comm m 8, ha, powA]
  have div32 : 32 ∣ q-1 := order_from_half (x:=b^m) (k:=4) mn halfB
  let x : ZMod q := -(2:ZMod q)^8
  have xm : x^m = 1 := by rw [show x=-(2:ZMod q)^8 from rfl, hm.neg_pow, ← pow_mul, ha, powA, neg_neg]
  have x1 : orderOf x ≠ 1 := by
    intro e
    have bad := orderOf_eq_one_iff.mp e
    change -(2:ZMod q)^8=1 at bad
    have hz : ((257:ℕ):ZMod q)=0 := by push_cast; linear_combination -bad
    exact q257 ((Nat.prime_dvd_prime_iff_eq pq (by norm_num : Nat.Prime 257)).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hz))
  obtain ⟨r, pr, rd⟩ := Nat.exists_prime_and_dvd x1
  have rm : r ∣ m := rd.trans (orderOf_dvd_of_pow_eq_one xm)
  obtain ⟨j, hj⟩ := rm
  have odds : Odd r ∧ Odd j := Nat.odd_mul.mp (hj ▸ hm)
  have larg : 53 ≤ r := by
    have fifty : 50 < r := by
      by_contra! small
      have hr := pr.two_le
      have no := avoid (8*r) (by omega) (by omega) (by
        simp only [mem_insert, mem_singleton]; omega)
      obtain ⟨t, ht⟩ := odds.2
      have form : a = 2*(8*r)*t + 8*r := by rw [← ha, hj, ht]; ring
      apply no
      rw [form, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    by_contra! small
    have hc : r=51 ∨ r=52 := by omega
    rcases hc with rfl | rfl <;> norm_num at pr
  have xNZ : x ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ twoNZ)
  have rdq := rd.trans (ZMod.orderOf_dvd_card_sub_one xNZ)
  have cop : Nat.Coprime 32 r := (Nat.coprime_two_left.mpr odds.1).pow_left 5
  have both := cop.mul_dvd_of_dvd_of_dvd div32 rdq
  have bound := Nat.le_of_dvd (show 0 < q-1 by have := pq.two_le; omega) both
  exact ⟨r,pr,larg,⟨j,hj⟩,both,by omega⟩

private theorem along {T : Finset ℕ} {x p : ℕ}
    (h : Relation.ReflTransGen (fun x p : ℕ =>
      x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1) x p) : x ≤ p := by
  induction h with
  | refl => exact le_rfl
  | tail _ e ih => exact ih.trans e.2.2.2.1.le

/-- Every marked path can be extended up to a divisor of the binary seed. -/
theorem terminal {a : ℕ} {T : Finset ℕ} (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (balance : (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    {x : ℕ} (hx : x ∈ T) :
    let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
    ∃ z ∈ T, Relation.ReflTransGen step x z ∧ z ∣ 2^a+1 := by
  let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
  let reach := Relation.ReflTransGen step
  classical
  let F := T.filter (reach x)
  have non : F.Nonempty := ⟨x, mem_filter.mpr ⟨hx,.refl⟩⟩
  let z := F.max' non
  have hz : z ∈ F := max'_mem F non
  obtain ⟨hzT, path⟩ := mem_filter.mp hz
  refine ⟨z,hzT,path,?_⟩
  obtain ⟨pz, z2⟩ := prime z hzT
  have dv : z ∣ (2^a+1)*2^21*(∏ p ∈ T, (p+1)) := by
    rw [balance]
    exact (dvd_prod_of_mem (fun p : ℕ => p) hzT).mul_left _
  rcases pz.dvd_mul.mp dv with h | h
  · rcases pz.dvd_mul.mp h with s | two
    · exact s
    · exact (z2 ((Nat.prime_dvd_prime_iff_eq pz Nat.prime_two).mp (pz.dvd_of_dvd_pow two))).elim
  · obtain ⟨y,hy,link⟩ := (Prime.dvd_finsetProd_iff (S := T) pz.prime (fun p : ℕ => p+1)).mp h
    obtain ⟨py,y2⟩ := prime y hy
    have zo := Nat.odd_iff.mp (pz.odd_of_ne_two z2)
    have yo := Nat.odd_iff.mp (py.odd_of_ne_two y2)
    obtain ⟨j, hj⟩ := link
    have j2 : 2 ≤ j := by
      by_contra! hj'
      rcases (show j=0 ∨ j=1 by omega) with h | h
      · subst j; simp at hj
      · subst j; simp at hj; omega
    have growth : 2*z ≤ y+1 := by rw [hj, Nat.mul_comm 2 z]; exact Nat.mul_le_mul_left z j2
    have lt : z < y := by have := pz.two_le; omega
    have step : step z y := ⟨hzT,hy,growth,lt,⟨j,hj⟩⟩
    have new : y ∈ F := mem_filter.mpr ⟨hy,path.tail step⟩
    exact (lt.not_ge (le_max' F y new)).elim

/-- The first common vertex on the way to a specified seed receives two distinct children. -/
theorem first_fork {T : Finset ℕ} (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    {z : ℕ} (hz : z ∈ T) :
    let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
    let reach := Relation.ReflTransGen step
    reach 23 z → reach 31 z →
    ∃ p ∈ T, ∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ reach 23 r ∧ reach 31 s ∧
      step r p ∧ step s p ∧ 2*r*s ∣ p+1 ∧ 2851 ≤ p ∧ reach p z := by
  intro step reach from23 from31
  classical
  let C := T.filter (fun p => reach 23 p ∧ reach 31 p ∧ reach p z)
  have hn : C.Nonempty := ⟨z, mem_filter.mpr ⟨hz,from23,from31,.refl⟩⟩
  let p := C.min' hn
  have pc : p ∈ C := min'_mem C hn
  obtain ⟨hp, path23, path31, onward⟩ := mem_filter.mp pc
  have b31 := along path31
  have p31 : p ≠ 31 := by
    intro he
    rcases path23.cases_head with e | ⟨v,first,rest⟩
    · omega
    · have d := first.2.2.1
      have e := along rest
      omega
  obtain ⟨r, pathR, er⟩ := path23.cases_tail.resolve_left (by omega)
  obtain ⟨s, pathS, es⟩ := path31.cases_tail.resolve_left p31
  have hr := er.1
  have hs := es.1
  have ne : r ≠ s := by
    rintro rfl
    have hc : r ∈ C := mem_filter.mpr ⟨hr,pathR,pathS,(Relation.ReflTransGen.single er).trans onward⟩
    have ⟨_,_,_,h, _⟩ := er
    exact h.not_ge (min'_le C r hc)
  have cr := (prime r hr).1
  have cs := (prime s hs).1
  have evenP := (prime p hp).1.odd_of_ne_two (prime p hp).2
  have d2 : 2 ∣ p+1 := by have := Nat.odd_iff.mp evenP; omega
  have rsD := ((Nat.coprime_primes cr cs).mpr ne).mul_dvd_of_dvd_of_dvd er.2.2.2.2 es.2.2.2.2
  have cop := (Nat.coprime_two_left.mpr (cr.odd_of_ne_two (prime r hr).2)).mul_right
    (Nat.coprime_two_left.mpr (cs.odd_of_ne_two (prime s hs).2))
  have both : 2*r*s ∣ p+1 := by simpa only [Nat.mul_assoc] using cop.mul_dvd_of_dvd_of_dvd d2 rsD
  have gap23 : r=23 ∨ 47 ≤ r := by
    rcases pathR.cases_head with he | ⟨v, e, rest⟩
    · exact Or.inl he.symm
    · right
      have growth := e.2.2.1
      have vp := (prime v e.2.1).1
      have low : 47 ≤ v := by
        by_contra! small
        have hv : v=45 ∨ v=46 := by omega
        rcases hv with rfl | rfl <;> norm_num at vp
      exact low.trans (along rest)
  have gap31 : s=31 ∨ 61 ≤ s := by
    rcases pathS.cases_head with he | ⟨v,e,rest⟩
    · exact Or.inl he.symm
    · have first := e.2.2.1
      have later := along rest
      right; omega
  have pp := (prime p hp).1
  have ub := Nat.le_of_dvd (by omega : 0<p+1) both
  have low : 2851 ≤ p := by
    rcases gap23 with rfl | hr47
    · rcases gap31 with rfl | hs61
      · by_contra! small
        norm_num at both
        have he : p=1425 := by omega
        rw [he] at pp; norm_num at pp
      · by_cases h61 : s=61
        · subst s
          by_contra! small
          norm_num at both
          have he : p=2805 := by omega
          rw [he] at pp; norm_num at pp
        · omega
    · have minimum := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr47) (along pathS)
      omega
  exact ⟨p,hp,r,hr,s,hs,ne,pathR,pathS,er,es,both,low,onward⟩

/-- After removing 257, the binary seed is exactly the squarefree product of its residual primes. -/
theorem seed_product {a : ℕ} {T : Finset ℕ}
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 257)
    (balance : (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    (h2 : ¬2 ∣ 2^a+1) (h3 : ¬3 ∣ 2^a+1) (h19 : ¬19 ∣ 2^a+1) (h257 : 257 ∣ 2^a+1) :
    2^a+1 = 257*(∏ p ∈ T.filter (fun p => p ∣ 2^a+1), p) := by
  classical
  let D := 2^a+1
  let Q := T.filter (fun p => p ∣ D)
  have sub : Q ⊆ T := filter_subset _ _
  have c2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.pow_right (a+1)
  have c3 := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm.pow_right 5
  have c19 := ((show Nat.Prime 19 by decide).coprime_iff_not_dvd.mpr h19).symm
  have cRest : D.Coprime (∏ p ∈ T \ Q,p) := Nat.coprime_prod_right_iff.mpr (by
    intro p hp
    obtain ⟨ht, hn⟩ := mem_sdiff.mp hp
    exact ((prime p ht).1.coprime_iff_not_dvd.mpr (fun hd => hn (mem_filter.mpr ⟨ht,hd⟩))).symm)
  have d : D ∣ 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) := by
    rw [← balance]
    exact (dvd_mul_right D _).mul_right _
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p) sub] at d
  have regroup : D ∣ (2^(a+1)*(3^5*19)*(∏ p ∈ T \ Q,p)) * (257*(∏ p ∈ Q,p)) := by
    convert d using 1; ac_rfl
  have top : D ∣ 257*(∏ p ∈ Q,p) := ((c2.mul_right (c3.mul_right c19)).mul_right cRest).dvd_of_dvd_mul_left regroup
  have out : 257 ∉ Q := fun h => (prime _ (sub h)).2 rfl
  have bot := Finset.prod_primes_dvd (s:=insert 257 Q) D (fun p hp => by
    rcases mem_insert.mp hp with rfl | hp
    · exact (show Nat.Prime 257 by norm_num).prime
    · exact (prime p (sub hp)).1.prime) (fun p hp => by
    rcases mem_insert.mp hp with rfl | hp
    · exact h257
    · exact (mem_filter.mp hp).2)
  rw [prod_insert out] at bot
  exact Nat.dvd_antisymm top bot

/-- The prime-square exclusion makes the increasing parent map single-valued.
Every point consequently belongs to the ancestry of just one binary seed prime. -/
theorem unique_terminal {a : ℕ} {T : Finset ℕ}
    (support : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧
      p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (balance : (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p))
    {x u v : ℕ} :
    let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
    let reach := Relation.ReflTransGen step
    reach x u → reach x v → u ∈ T → v ∈ T → u ∣ 2^a+1 → v ∣ 2^a+1 → u=v := by
  intro step reach pu pv hu hv du dv
  let N : Finset ℕ := {3,19,257}
  have factors : ∀ c : ℕ, c.Prime → c ∣ 3^5*257*19 → c ∈ N := by
    intro c hc h
    rcases hc.dvd_mul.mp h with h | h
    · rcases hc.dvd_mul.mp h with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h)
        simp [N,this]
      · have := (Nat.prime_dvd_prime_iff_eq hc (by norm_num : Nat.Prime 257)).mp h
        simp [N,this]
    · have := (Nat.prime_dvd_prime_iff_eq hc (by decide : Nat.Prime 19)).mp h
      simp [N,this]
  have never {p : ℕ} (hp : p ∈ T) : p ∉ N := by
    intro h
    apply (support p hp).2.2
    simp only [N,mem_insert,mem_singleton] at h
    simp only [mem_insert,mem_singleton]
    tauto
  obtain ⟨_,_,single,closed,_⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts
      (fun p hp => ⟨(support p hp).1,(support p hp).2.1⟩) factors balance
  have unique : Relator.RightUnique (step) := by
    intro p y z hy hz
    exact single p (support p hy.1).1 (support p hy.1).2.1 (never hy.1)
      y hy.2.1 z hz.2.1 hy.2.2.2.2 hz.2.2.2.2
  have stop {p z : ℕ} (hp : p ∈ T) (seed : p ∣ 2^a+1) (path : reach p z) : p=z := by
    rcases path.cases_head with e | ⟨w,step,_⟩
    · exact e
    · exact (closed p (support p hp).1 (support p hp).2.1 (never hp) seed w step.2.1 step.2.2.2.2).elim
  rcases Relation.ReflTransGen.total_of_right_unique unique pu pv with uFirst | vFirst
  · exact stop hu du uFirst
  · exact (stop hv dv vFirst).symm

/-- Bound a binary seed prime above the first fork joining 23 and 31. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
    let path := Relation.ReflTransGen step
    (a % 16 = 8 ∧ 262 ≤ a ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ 400 →
        d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a%(2*d) ≠ d) ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) ∧
      (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧ (∃! p, p ∈ T ∧ 19 ∣ p+1) ∧
      (∑ p ∈ T, (p+1).factorization 3) = 5 ∧ 37 ∉ T ∧ (23 ∈ T ∧ 31 ∈ T) ∧
      2^a+1 = 257*(∏ p ∈ T.filter (fun p => p ∣ 2^a+1), p) ∧
      (∀ z ∈ T, z ∣ 2^a+1 → ∃ t : ℕ, t.Prime ∧ 53 ≤ t ∧ t ∣ a/8 ∧ 32*t ∣ z-1 ∧ 1697 ≤ z)) → ∀ q ∈ T, q ∣ 2^a+1 →
    (∃ p ∈ T, ∃ r ∈ T, ∃ s ∈ T, r ≠ s ∧ path 23 r ∧ path 31 s ∧
      step r p ∧ step s p ∧ 2*r*s ∣ p+1 ∧ 2851 ≤ p ∧ path p q) → q ≤ B

/-- Bound a binary seed prime when a different seed carries at least one marked prime
and the two sets of descendants are disjoint. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (T : Finset ℕ),
    let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
    let path := Relation.ReflTransGen step
    (a % 16 = 8 ∧ 262 ≤ a ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ 400 →
        d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a%(2*d) ≠ d) ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) ∧
      (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧ (∃! p, p ∈ T ∧ 19 ∣ p+1) ∧
      (∑ p ∈ T, (p+1).factorization 3) = 5 ∧ 37 ∉ T ∧ (23 ∈ T ∧ 31 ∈ T) ∧
      2^a+1 = 257*(∏ p ∈ T.filter (fun p => p ∣ 2^a+1), p) ∧
      (∀ z ∈ T, z ∣ 2^a+1 → ∃ t : ℕ, t.Prime ∧ 53 ≤ t ∧ t ∣ a/8 ∧ 32*t ∣ z-1 ∧ 1697 ≤ z)) → ∀ q ∈ T, q ∣ 2^a+1 →
    (∃ v ∈ T, q ≠ v ∧ v ∣ 2^a+1 ∧ (path 23 v ∨ path 31 v) ∧
      ∀ b ∈ T, ¬ (path b q ∧ path b v)) → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3.H3 := by
  classical
  rintro ⟨U,fork⟩ ⟨V,separate⟩
  let B := max U V
  refine ⟨257*(∏ p ∈ Icc 1 B,p),?_⟩
  intro a T h8 h262 avoid support eqn exc donor budget missing h23 h31
  let step := fun x p : ℕ => x ∈ T ∧ p ∈ T ∧ 2*x ≤ p+1 ∧ x < p ∧ x ∣ p+1
  let path := Relation.ReflTransGen step
  have prime (p : ℕ) (hp : p ∈ T) := And.intro (support p hp).1 (support p hp).2.1
  have nz257 (p : ℕ) (hp : p ∈ T) : p ≠ 257 := by
    rintro rfl
    exact (support 257 hp).2.2 (by simp)
  have d257 : 257 ∣ 2^a+1 := by
    have d := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul (z:=2) (e0:=8) h8
    norm_num [Nat.add_comm 1] at d
    exact d
  have forbid (q : ℕ) (pq : q.Prime) (q2 : q≠2) (q257 : q≠257) (small : q<1697) :
      ¬ q ∣ 2^a+1 := by
    intro h
    obtain ⟨_,_,_,_,_,absurd⟩ := large_seed h8 pq q2 q257 avoid h
    omega
  have h2 : ¬2 ∣ 2^a+1 := by
    have := dvd_pow_self (2 : ℕ) (by omega : a ≠ 0)
    omega
  have prodEq := seed_product (fun p hp => ⟨(prime p hp).1,nz257 p hp⟩) eqn h2
    (forbid 3 Nat.prime_three (by decide) (by decide) (by decide))
    (forbid 19 (by decide) (by decide) (by decide) (by decide)) d257
  have cfg : (a % 16 = 8 ∧ 262 ≤ a ∧
      (∀ d : ℕ, 1 ≤ d → d ≤ 400 →
        d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a%(2*d) ≠ d) ∧
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) ∧
      (2^a+1)*2^21*(∏ p ∈ T, (p+1)) = 2^(a+1)*(3^5*257*19)*(∏ p ∈ T,p) ∧
      (∀ p ∈ T, ¬5 ∣ p+1 ∧ ¬257 ∣ p+1) ∧ (∃! p, p ∈ T ∧ 19 ∣ p+1) ∧
      (∑ p ∈ T, (p+1).factorization 3) = 5 ∧ 37 ∉ T ∧ (23 ∈ T ∧ 31 ∈ T) ∧
      2^a+1 = 257*(∏ p ∈ T.filter (fun p => p ∣ 2^a+1), p) ∧
      (∀ z ∈ T, z ∣ 2^a+1 → ∃ t : ℕ, t.Prime ∧ 53 ≤ t ∧ t ∣ a/8 ∧ 32*t ∣ z-1 ∧ 1697 ≤ z)) := ⟨h8,h262,avoid,support,eqn,exc,donor,budget,missing,⟨h23,h31⟩,prodEq,
    fun q hq hd => large_seed h8 (prime q hq).1 (prime q hq).2 (nz257 q hq) avoid hd⟩
  let Q := T.filter (fun p => p ∣ 2^a+1)
  have bound : Q ⊆ Icc 1 B := by
    intro q hq
    obtain ⟨hqT,hqSeed⟩ := mem_filter.mp hq
    refine mem_Icc.mpr ⟨(prime q hqT).1.one_le,?_⟩
    by_cases joined : path 23 q ∧ path 31 q
    · exact (fork a T cfg q hqT hqSeed (first_fork prime hqT joined.1 joined.2)).trans (le_max_left U V)
    · have other : ∃ b ∈ ({23,31} : Finset ℕ), b ∈ T ∧ ¬path b q := by
        by_cases first : path 23 q
        · exact ⟨31,by simp,h31,fun second => joined ⟨first,second⟩⟩
        · exact ⟨23,by simp,h23,first⟩
      obtain ⟨b,mark,bT,miss⟩ := other
      obtain ⟨v,hv,bToV,seed⟩ := terminal prime eqn bT
      have ne : q≠v := fun e => miss (e ▸ bToV)
      have marked : path 23 v ∨ path 31 v := by
        rcases mem_insert.mp mark with rfl | singleton
        · exact Or.inl bToV
        · have := mem_singleton.mp singleton
          subst b
          exact Or.inr bToV
      apply le_trans (separate a T cfg q hqT hqSeed ⟨v,hv,ne,seed,marked,?_⟩) (le_max_right U V)
      rintro b' _ ⟨fromQ,fromV⟩
      exact ne (unique_terminal support eqn fromQ fromV hqT hv hqSeed seed)
  have positive : 0 < ∏ p ∈ Icc 1 B,p := prod_pos (fun p hp => (mem_Icc.mp hp).1)
  have cmp := Nat.le_of_dvd positive (Finset.prod_dvd_prod_of_subset Q (Icc 1 B) (fun p : ℕ => p) bound)
  calc a ≤ 2^a+1 := Nat.le_succ_of_le (Nat.lt_two_pow_self (n:=a)).le
       _ = 257*(∏ p ∈ Q,p) := prodEq
       _ ≤ _ := Nat.mul_le_mul_left _ cmp

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H3_R1
