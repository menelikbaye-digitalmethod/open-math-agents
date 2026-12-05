import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3
import Mathlib

/-!
# Binary orders at odd-valuation prime divisors

For every positive even a, the least common multiple of the orders of two
over the prime divisors of 2^a+1 of odd multiplicity is exactly 2a.
For each odd prime power in a, removing one factor of its base loses an
odd-multiplicity divisor. Negative Pell descent excludes a square quotient.
A specialization of the Jacobi-symbol argument of Rotkiewicz excludes a
prime times a square. Both exclusions are proved below.

For the unitary-perfect problem, three order bounds suffice. The first
concerns primes of odd exponent in n. Each remaining recipient is repeated
and has an odd-valuation contribution from three or from another odd base.
At an inert binary and ternary recipient the two dyadic heights are constrained.
The exact ternary valuation limits how many inert recipients can have no odd
source beyond the binary and ternary packets.

The prime-times-square exclusion is Theorem 5 of A. Rotkiewicz, Applications
of Jacobi's symbol to Lehmer's numbers, Acta Arithmetica 42 (1983), 163–187,
specialized to roots 2^b and -1. See also Theorem R1 of F. Luca and P. Walsh,
Squares in Lehmer sequences and some Diophantine applications (2001).
The negative-three character and ternary reciprocity calculations adapt
earlier merged reductions in this problem tree.
-/
-- Credit: @davidiach

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R3

open Finset

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mod_four_of_dvd_one_add_pow_even)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.Erdos1052H1R2
  (nine_dvd_one_add_pow_iff three_dvd_one_add_pow_iff)

/-- Exact two-adic height of an even period with the indicated negative power. -/
theorem order_height {p k : ℕ} [Fact p.Prime] (hp : 2 < p) (x : ZMod p) (h : x^k = -1) :
    (orderOf x).factorization 2 = k.factorization 2 + 1 := by
  have n1 : (-1 : ZMod p) ≠ 1 := by
    intro eq
    have zero : (2:ZMod p)=0 := by linear_combination -eq
    have d : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)
    exact hp.not_ge (Nat.le_of_dvd (by decide) d)
  have k0 : k ≠ 0 := by rintro rfl; simp only [pow_zero] at h; exact n1 h.symm
  have per : x^(2*k)=1 := by rw [mul_comm,pow_mul,h]; norm_num
  have dv := orderOf_dvd_of_pow_eq_one per
  obtain ⟨v,hv⟩ := dv
  have mult : Odd v := by
    by_contra ne
    obtain ⟨w,hw⟩ := Nat.not_odd_iff_even.mp ne
    have split : k=orderOf x*w := by rw [hw,Nat.mul_add] at hv; omega
    exact n1 (h.symm.trans (orderOf_dvd_iff_pow_eq_one.mp ⟨w,split⟩))
  have nz : orderOf x ≠ 0 := by intro o; rw [o,zero_mul] at hv; omega
  have v0 : v ≠ 0 := mult.pos.ne'
  have val:=congrArg (fun z : ℕ => z.factorization 2) hv
  change (2*k).factorization 2 = (orderOf x*v).factorization 2 at val
  rw [Nat.factorization_mul (by decide) k0, Nat.factorization_mul nz v0,
    Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd mult.not_two_dvd_nat,
    add_zero] at val
  have two : (2:ℕ).factorization 2=1 := by decide +kernel
  omega

theorem cast_neg {p b k : ℕ} (d : p∣b^k+1) : (b:ZMod p)^k = -1 := by
  have z:=(ZMod.natCast_eq_zero_iff _ _).mpr d
  push_cast at z
  exact eq_neg_of_add_eq_zero_left z

theorem two_half_one {p : ℕ} [Fact p.Prime] (h8:p%8=1) : (2:ZMod p)^(p/2)=1 := by
  have h : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_mod_eight, h8]
    decide
  have hcast := congrArg (fun z : ℤ => (z : ZMod p)) h
  rw [legendreSym.eq_pow] at hcast
  simpa using hcast

theorem half_val {p : ℕ} (hp:2 < p) (odd:Odd p) :
    (p-1).factorization 2 = (p/2).factorization 2+1 := by
  have ho := Nat.odd_iff.mp odd
  have eq : p-1=2*(p/2) := by omega
  rw [eq,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply]
  have v : (2:ℕ).factorization 2=1 := by decide +kernel
  omega

theorem binary_height {p a : ℕ} (hp : p.Prime) (hbig : 2 < p) (ha : Even a)
    (root : p∣2^a+1) :
    p%4=1 ∧ (p%8=5 ∧ a.factorization 2=1 ∨
      p%8=1 ∧ a.factorization 2+2 ≤ (p-1).factorization 2) := by
  let : Fact p.Prime := ⟨hp⟩
  have four := mod_four_of_dvd_one_add_pow_even (p:=2) hp (by omega) ha
    (by rw [add_comm]; exact root)
  have height:=order_height hbig (2:ZMod p) (cast_neg root)
  have nz : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    exact fun h => hbig.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have d:=ZMod.orderOf_dvd_card_sub_one nz
  have ord0 : orderOf (2:ZMod p) ≠ 0 := by intro z; rw [z,zero_dvd_iff] at d; omega
  have mon (m:ℕ) (m0:m ≠ 0) (dv:orderOf (2:ZMod p)∣m) :=
    (Nat.factorization_le_iff_dvd ord0 m0).mpr dv 2
  have ae : a ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at root
    exact hbig.not_ge (Nat.le_of_dvd (by decide) root)
  have low := Nat.prime_two.factorization_pos_of_dvd ae (even_iff_two_dvd.mp ha)
  refine ⟨four,?_⟩
  by_cases f:p%8=5
  · have v : (p-1).factorization 2=2 := by
      have div : 2^2∣p-1 := by omega
      have no : ¬2^3∣p-1 := by omega
      have a := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0)).mp div
      have b : ¬3 ≤ (p-1).factorization 2 := fun h =>
        no ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0)).mpr h)
      omega
    have := mon (p-1) (by omega) d
    exact Or.inl ⟨f,by omega⟩
  · have f1 : p%8=1 := by omega
    have half := orderOf_dvd_iff_pow_eq_one.mpr (two_half_one f1)
    have h := mon (p/2) (by omega) half
    have e := half_val hbig (hp.odd_of_ne_two (by omega))
    exact Or.inr ⟨f1,by omega⟩

/-- A square root of −3 would produce a nontrivial cube root of unity modulo p. -/
theorem neg_three_nonsquare (p : ℕ) [Fact p.Prime] (hp : 3 < p) (hmod : p % 3 = 2) :
    ¬ IsSquare (-(3 : ZMod p)) := by
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 2)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  have hthree : (3 : ZMod p) ≠ 0 := by
    change ((3 : ℕ) : ZMod p) ≠ 0
    exact fun h => (by omega : ¬ p ≤ 3)
      (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  rintro ⟨x,hx⟩
  let w := (x - 1) / 2
  have hw : w^2+w+1 = 0 := by
    dsimp [w]
    field_simp
    linear_combination -hx
  have hw0 : w ≠ 0 := by
    rintro h
    simp [h] at hw
  have hw3 : w^3 = 1 := by linear_combination (w-1)*hw
  have hflt := ZMod.pow_card_sub_one_eq_one hw0
  have hpform : p-1 = 3*(p/3)+1 := by omega
  rw [hpform,pow_succ,pow_mul,hw3,one_pow,one_mul] at hflt
  rw [hflt] at hw
  apply hthree
  linear_combination hw


lemma three_pow_half_mod (p : ℕ) [Fact p.Prime] (h4 : p % 4 = 1) (h3 : p % 3 = 2) :
    (3 : ZMod p) ^ (p / 2) = -1 := by
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hrec := legendreSym.quadratic_reciprocity_one_mod_four (p := p) (q := 3) h4 (by norm_num)
  have hrec' : legendreSym p 3 = legendreSym 3 p := by
    push_cast at hrec
    exact hrec.symm
  have h3p : legendreSym 3 (p : ℤ) = -1 := by
    rw [legendreSym.mod 3 (p : ℤ)]
    have hm : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by
      push_cast
      omega
    rw [hm, legendreSym.at_two (by norm_num), ZMod.χ₈_nat_eq_if_mod_eight]
    norm_num
  have h := legendreSym.eq_pow p 3
  rw [hrec', h3p] at h
  push_cast at h
  exact h.symm

theorem ternary_height {p e : ℕ} (hp : p.Prime) (hbig : 3 < p)
    (hclass : p%3=2) (root : p∣3^e+1) :
    Even e ∧ p%4=1 ∧ (p-1).factorization 2 = e.factorization 2+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hroot : (3:ZMod p)^e = -1 := cast_neg root
  have ev : Even e := by
    by_contra hn
    obtain ⟨k,hk⟩:=Nat.not_even_iff_odd.mp hn
    apply neg_three_nonsquare p hbig hclass
    refine ⟨(3:ZMod p)^(k+1),?_⟩
    calc -(3:ZMod p) = 3 * 3^e := by rw [hroot]; ring
         _ = 3^(k+1)*3^(k+1) := by rw [← pow_succ',← pow_add]; congr 1; omega
  have four:=mod_four_of_dvd_one_add_pow_even (p:=3) hp (by omega) ev
    (by rw [add_comm]; exact root)
  have h:=order_height (by omega : 2 < p) (3:ZMod p) hroot
  have h':=order_height (by omega : 2 < p) (3:ZMod p) (three_pow_half_mod p four hclass)
  have hval:=half_val (by omega : 2 < p) (hp.odd_of_ne_two (by omega))
  exact ⟨ev,four,by omega⟩

theorem common_height {p a e : ℕ} (hp : p.Prime) (big : 3 < p) (cls : p%3=2) (ea : Even a)
    (binary : p∣2^a+1) (ternary : p∣3^e+1) :
    Even e ∧ ((a.factorization 2=1 ∧ e.factorization 2=1) ∨ a.factorization 2 < e.factorization 2) := by
  obtain ⟨even,_,height⟩:=ternary_height hp big cls ternary
  obtain ⟨_,h|h⟩:=binary_height hp (by omega) ea binary
  · have v : (p-1).factorization 2=2 := by
      have d : 2^2∣p-1 := by obtain ⟨f,_⟩:=h; omega
      have n : ¬2^3∣p-1 := by obtain ⟨f,_⟩:=h; omega
      have ld:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0)).mp d
      have hi : ¬3 ≤ (p-1).factorization 2 := fun eq =>
        n ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p-1 ≠ 0)).mpr eq)
      omega
    exact ⟨even,Or.inl ⟨h.2,by omega⟩⟩
  · exact ⟨even,Or.inr (by obtain ⟨_,hh⟩:=h; omega)⟩

theorem odd_class_factor {m : ℕ} (hm : m%3=2) :
    ∃ p∈m.primeFactors,p%3=2 ∧ Odd (m.factorization p) := by
  by_contra! fail
  have nz : m ≠ 0 := by omega
  have h (p : ℕ) (pm : p∈m.primeFactors) : (p:ZMod 3)^(m.factorization p)=1 := by
    have n3:p%3 ≠ 0 := by
      intro z
      have d:=(Nat.dvd_of_mod_eq_zero z).trans (Nat.dvd_of_mem_primeFactors pm)
      omega
    have reduce : (p:ZMod 3) = ((p%3:ℕ):ZMod 3) := by simp
    by_cases cl:p%3=2
    · have ev := Nat.not_odd_iff_even.mp (fail p pm cl)
      obtain ⟨k,hk⟩:=ev
      rw [hk,show k+k=2*k by omega,pow_mul,reduce,cl]
      change ((2:ZMod 3)^2)^k=1
      rw [show (2:ZMod 3)^2=1 by decide,one_pow]
    · rw [reduce,show p%3=1 by omega]
      simp
  have eq:=congrArg (Nat.cast : ℕ → ZMod 3) (Nat.prod_primeFactors_pow_factorization nz)
  push_cast at eq
  have prod : (∏ p∈m.primeFactors,(p:ZMod 3)^(m.factorization p))=1 :=
    Finset.prod_eq_one h
  have cls : (m:ZMod 3)=2 := by
    calc (m:ZMod 3)=((m%3:ℕ):ZMod 3) := by simp
         _=2 := by rw [hm]; rfl
  rw [cls,prod] at eq
  exact (by decide : (2:ZMod 3) ≠ 1) eq

theorem binary_odd {a:ℕ} (ha:0 < a) (ev:Even a) :
    ∃ r:ℕ,r.Prime ∧ 3 < r ∧ r%3=2 ∧ r∣2^a+1 ∧ Odd ((2^a+1).factorization r) := by
  obtain ⟨k,hk⟩:=ev
  have cl :(2^a+1)%3=2 := by
    rw [hk,show k+k=2*k by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    change ((1:ℕ)^k%3+1%3)%3=2
    rw [one_pow]
    decide
  obtain ⟨r,hr,hc,odd⟩:=odd_class_factor cl
  obtain ⟨pr,dv,_⟩:=Nat.mem_primeFactors.mp hr
  have dv2 : 2∣2^a := dvd_pow_self 2 ha.ne'
  have ne : r ≠ 2 := by rintro rfl; omega
  exact ⟨r,pr,by have := pr.two_le; omega,hc,dv,odd⟩

/-- At an odd recipient the exact sum of incoming valuations equals its exponent. -/
theorem component_value {n c:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (big:2 < c) :
    (∑p∈n.primeFactors,(1+p^n.factorization p).factorization c)=n.factorization c := by
  have bal:=congrArg (fun m:ℕ => m.factorization c)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul hn)
  simpa only [Nat.factorization_prod_apply (show ∀ p∈n.primeFactors,1+p^n.factorization p≠0 by intros; positivity),
    Nat.factorization_mul (by decide : (2:ℕ)≠0) hn.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬c∣2 by intro d; have:=Nat.le_of_dvd (by decide) d; omega),zero_add] using bal

theorem parity_source {n r:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (big:3 < r)
    (h2:2∈n.primeFactors) (h3:3∈n.primeFactors)
    (hseed:Odd ((1+2^n.factorization 2).factorization r+(1+3^n.factorization 3).factorization r))
    (even:Even (n.factorization r)) :
    ∃ z∈n.primeFactors, z≠2 ∧ z≠3 ∧ z≠r ∧ Odd ((1+z^n.factorization z).factorization r) := by
  classical
  let f (z:ℕ):=(1+z^n.factorization z).factorization r
  have bal:=component_value hn (by omega : 2 < r)
  change (∑ z∈n.primeFactors,f z)=_ at bal
  have h3':3∈n.primeFactors.erase 2:=mem_erase.mpr ⟨by decide,h3⟩
  rw [←add_sum_erase _ _ h2,←add_sum_erase _ _ h3'] at bal
  by_contra! none
  have es:Even (∑z∈(n.primeFactors.erase 2).erase 3,f z) := by
    apply Finset.even_sum _
    intro z hz
    obtain ⟨ne3,hz'⟩:=mem_erase.mp hz
    obtain ⟨ne2,mem⟩:=mem_erase.mp hz'
    by_cases zr:z=r
    · subst z
      have pos := (Nat.prime_of_mem_primeFactors mem).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
      have d:=dvd_pow_self r pos.ne'
      have no:¬r∣1+r^n.factorization r := by
        intro di
        have od:= (Nat.dvd_add_left d).mp di
        exact (by omega : ¬r ≤ 1) (Nat.le_of_dvd (by decide) od)
      dsimp only [f]; rw [Nat.factorization_eq_zero_of_not_dvd no]; exact ⟨0,rfl⟩
    · exact Nat.not_odd_iff_even.mp (none z mem ne2 ne3 zr)
  change Odd (f 2 + f 3) at hseed
  have := Nat.odd_iff.mp hseed
  have := Nat.even_iff.mp es
  have := Nat.even_iff.mp even
  omega

/-- The heavy donor pays at least two units and every other odd-exponent inert
prime pays at least one unit out of the same exact ternary budget. -/
theorem heavy_budget {n q:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (hq:q∈n.primeFactors)
    (cl:q%3=2) (oq:n.factorization q%2=1) (hc:q%9=8 ∨ 3∣n.factorization q)
    (T:Finset ℕ) (sub:T⊆n.primeFactors) (pq:q∉T)
    (prop:∀r∈T,r%3=2 ∧ Odd (n.factorization r)) :
    T.card+2 ≤ n.factorization 3 := by
  classical
  let f (p:ℕ):=(1+p^n.factorization p).factorization 3
  have qv:2 ≤ f q := by
    apply (Nat.prime_three.pow_dvd_iff_le_factorization (by positivity)).mp
    exact (nine_dvd_one_add_pow_iff cl).mpr ⟨oq,hc⟩
  have tv:∀r∈T,1 ≤ f r := by
    intro r hr
    obtain ⟨pr,dv,_⟩:=Nat.mem_primeFactors.mp (sub hr)
    have fpos:=pr.factorization_pos_of_dvd hn.2.ne' dv
    have d:3∣1+r^n.factorization r := (three_dvd_one_add_pow_iff pr fpos).mpr
      ⟨(prop r hr).1,Nat.odd_iff.mp (prop r hr).2⟩
    exact Nat.prime_three.factorization_pos_of_dvd (by positivity) d
  have card:T.card≤∑r∈T,f r := by
    simpa using (sum_le_sum tv : (∑ _r∈T,1) ≤ _)
  have bd:=sum_le_sum_of_subset (f:=f) (insert_subset hq sub)
  rw [sum_insert pq] at bd
  have eq := component_value hn (by decide : 2 < 3)
  change (∑p∈n.primeFactors,f p)=_ at eq
  omega

/-- Distinct seed signs must acquire at least this many outside odd suppliers. -/
theorem outside_count {n q:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (hq:q∈n.primeFactors)
    (cl:q%3=2) (oq:n.factorization q%2=1) (hc:q%9=8 ∨ 3∣n.factorization q)
    (h2:2∈n.primeFactors) (h3:3∈n.primeFactors) (T:Finset ℕ) (sub:T⊆n.primeFactors)
    (hs:∀r∈T,3 < r ∧ r%3=2 ∧ Odd ((1+2^n.factorization 2).factorization r+
      (1+3^n.factorization 3).factorization r)) :
    let U:=T.filter (fun r => ∃z∈n.primeFactors,z≠2 ∧ z≠3 ∧ z≠r ∧
      Odd ((1+z^n.factorization z).factorization r))
    T.card+(if q∈T\U then 1 else 2) ≤ n.factorization 3 + U.card := by
  classical
  intro U
  let R:=T\U
  have rs:R⊆T:=sdiff_subset
  have prop:∀r∈R,r%3=2 ∧ Odd (n.factorization r) := by
    intro r hr
    obtain ⟨big,cls,odd⟩:=hs r (rs hr)
    refine ⟨cls,Nat.not_even_iff_odd.mp ?_⟩
    intro ev
    exact (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨rs hr,parity_source hn big h2 h3 odd ev⟩)
  have c:=card_sdiff_add_card_eq_card (show U⊆T from filter_subset _ _)
  change R.card+U.card=T.card at c
  by_cases qm:q∈R
  · have bd:=heavy_budget hn hq cl oq hc (R.erase q) ((erase_subset _ _).trans (rs.trans sub))
      (notMem_erase _ _) (fun r hr => prop r (mem_of_mem_erase hr))
    have er:=card_erase_add_one qm
    change T.card+(if q∈R then 1 else 2) ≤ _
    rw [if_pos qm]
    omega
  · have bd:=heavy_budget hn hq cl oq hc R (rs.trans sub) qm prop
    change T.card+(if q∈R then 1 else 2) ≤ _
    rw [if_neg qm]
    omega

/-- A simple odd component supplying an inert prime has an additional
factor of at least four in its shift when its own base is one modulo three. -/
theorem source_size {n r z:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (zm:z∈n.primeFactors)
    (z2:z≠2) (rp:r.Prime) (rb:3 < r) (odd:Odd ((1+z^n.factorization z).factorization r)) :
    z^2∣n ∨ (n.factorization z=1 ∧ 2*r ≤ z+1 ∧ (r%3=2 → z%3=1 → 4*r ≤ z+1)) := by
  obtain ⟨zp,zd,_⟩:=Nat.mem_primeFactors.mp zm
  have fpos:=zp.factorization_pos_of_dvd hn.2.ne' zd
  by_cases hi:2 ≤ n.factorization z
  · exact Or.inl ((zp.pow_dvd_iff_le_factorization hn.2.ne').mpr hi)
  have one:n.factorization z=1:=by omega
  rw [one,pow_one] at odd
  have dv:= (rp.dvd_iff_one_le_factorization (by positivity : 1+z≠0)).mpr odd.pos
  obtain ⟨k,hk⟩:=dv
  have zo:=Nat.odd_iff.mp (zp.odd_of_ne_two z2)
  have ro:=Nat.odd_iff.mp (rp.odd_of_ne_two (by omega))
  have positive:0 < k:=Nat.pos_of_ne_zero (fun k0 => by rw [k0,mul_zero] at hk; omega)
  have two:k%2=0:=by have h:=congrArg (fun s:ℕ => s%2) hk; simpa [Nat.mul_mod r k,ro,Nat.add_mod,zo] using h.symm
  refine Or.inr ⟨one,?_,?_⟩
  · have:=Nat.mul_le_mul_left r (show 2 ≤ k by omega)
    omega
  · intro r3 z3
    have h:=congrArg (fun s:ℕ => s%3) hk
    change (1+z)%3=(r*k)%3 at h
    rw [Nat.add_mod,z3,Nat.mul_mod,r3] at h
    have m:=Nat.mod_lt k (by decide : 0 < 3)
    have stride:4 ≤ k:=by omega
    have:=Nat.mul_le_mul_left r stride
    omega

theorem recipient_mem {n r:ℕ} (hn:Erdos1052.IsUnitaryPerfect n) (_rp:r.Prime) (rb:2 < r)
    (h2:2∈n.primeFactors) (odd:Odd ((1+2^n.factorization 2).factorization r)) :
    r∈n.primeFactors := by
  have bal:=component_value hn rb
  have bd:=single_le_sum (f:=fun p => (1+p^n.factorization p).factorization r)
    (fun _ _ => Nat.zero_le _) h2
  have pos:=odd.pos
  have nz:n.factorization r≠0:=by omega
  exact Finsupp.mem_support_iff.mpr nz

/- Negative Pell contraction and the factorization of a square cofactor follow the
arithmetic lemmas in the merged #58763 branch of the unitary-perfect project. -/

theorem contract {D u v x y : ℤ} (hD : 1 < D)
    (hu : 0 < u) (hv : 0 ≤ v) (hux : u < x) (hy : 0 ≤ y)
    (h₁ : D * v^2 = u^2 + 1) (h₂ : D * y^2 = x^2 + 1)
    (hd : 2*u ∣ x) :
    ∃ X Y : ℤ, |X| < x ∧ 2*u ∣ X ∧ D*Y^2 = X^2+1 := by
  let X := (2*u^2+1)*x - 2*D*u*v*y
  let Y := (2*u^2+1)*y - 2*u*v*x
  have hx : 0 < x := lt_trans hu hux
  have hleft : (u*x)^2 < (D*v*y)^2 := by
    calc
      (u*x)^2 < (u^2+1)*(x^2+1) := by nlinarith [sq_nonneg u, sq_nonneg x]
      _ = (D*v*y)^2 := by rw [← h₁, ← h₂]; ring
  have hlt : u*x < D*v*y := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ D*v*y by positivity) hh]
  have hright : (D*u*v*y)^2 < ((u^2+1)*x)^2 := by
    calc
      (D*u*v*y)^2 = u^2*(D*v^2)*(D*y^2) := by ring
      _ = u^2*(u^2+1)*(x^2+1) := by rw [h₁,h₂]
      _ < ((u^2+1)*x)^2 := by
        have hp : 0 < (u^2+1)*(x-u)*(x+u) := by
          exact mul_pos (mul_pos (by positivity) (by omega)) (by omega)
        nlinarith only [hp]
  have hgt : D*u*v*y < (u^2+1)*x := by
    by_contra! hh
    nlinarith [mul_self_le_mul_self (show 0 ≤ (u^2+1)*x by positivity) hh]
  refine ⟨X,Y, abs_lt.mpr ⟨?_,?_⟩, ?_, ?_⟩
  · dsimp [X]
    linarith only [hgt]
  · dsimp [X]
    nlinarith only [mul_pos hu (sub_pos.mpr hlt)]
  · obtain ⟨k,hk⟩ := hd
    exact ⟨(2*u^2+1)*k - D*v*y, by dsimp [X]; rw [hk]; ring⟩
  · dsimp [X,Y]
    linear_combination ((2*u^2+1)^2-4*D*u^2*v^2)*h₂ - 4*u^2*h₁

theorem no_multiple (D u v : ℕ) (hD : 1 < D) (hu : 0 < u)
    (h₁ : D*v^2 = u^2+1) (x : ℕ) :
    ∀ y : ℕ, 2*u ∣ x → D*y^2 = x^2+1 → False := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hd h₂
    have hx : x ≠ 0 := by
      rintro rfl
      have hem : D ∣ 1 := ⟨y^2, by simpa using h₂.symm⟩
      have := Nat.le_of_dvd (by decide : 0 < 1) hem
      omega
    have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero hx) hd
    obtain ⟨X,Y,hX,hdiv,hn⟩ := contract (D := (D:ℤ)) (u := (u:ℤ)) (v := (v:ℤ))
      (x := (x:ℤ)) (y := (y:ℤ)) (by exact_mod_cast hD) (by exact_mod_cast hu)
      (by positivity) (by exact_mod_cast (show u < x by omega)) (by positivity)
      (by exact_mod_cast h₁) (by exact_mod_cast h₂) (by exact_mod_cast hd)
    have habs : (X.natAbs : ℤ) = |X| := Int.natCast_natAbs X
    have hx' : X.natAbs < x := by exact_mod_cast (habs ▸ hX : (X.natAbs : ℤ) < x)
    apply ih X.natAbs hx' Y.natAbs
    · simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hdiv
    · have hxx : (X.natAbs : ℤ)^2 = X^2 := by rw [Int.natCast_natAbs, sq_abs]
      have hyy : (Y.natAbs : ℤ)^2 = Y^2 := by rw [Int.natCast_natAbs, sq_abs]
      exact_mod_cast (show (D:ℤ)*(Y.natAbs : ℤ)^2 = (X.natAbs : ℤ)^2+1 by rw [hxx,hyy]; exact hn)

theorem same_exponent {D j k v y : ℕ}
    (hj : D*v^2 = (2^j)^2+1) (hk : D*y^2 = (2^k)^2+1) : j = k := by
  have hD : 1 < D := by
    by_contra! h
    interval_cases D
    · simp at hj
    · simp only [one_mul] at hj
      have hp : 0 < (2:ℕ)^j := by positivity
      rcases le_or_gt v (2^j) with hl | hl
      · nlinarith [Nat.pow_le_pow_left hl 2]
      · have hz : 2^j+1 ≤ v := by omega
        nlinarith [Nat.pow_le_pow_left hz 2]
  have imp (a b t s : ℕ) (h : a < b) (h₁ : D*t^2=(2^a)^2+1)
      (h₂ : D*s^2=(2^b)^2+1) : False := by
    apply no_multiple D (2^a) t hD (by positivity) h₁ (2^b) s _ h₂
    rw [mul_comm, ← pow_succ]
    exact pow_dvd_pow 2 h
  rcases lt_trichotomy j k with h | h | h
  · exact False.elim (imp j k v y h hj hk)
  · exact h
  · exact False.elim (imp k j y v h hk hj)

lemma square_from_even {c : ℕ} (hc : c ≠ 0)
    (even : ∀ r ∈ c.primeFactors, c.factorization r % 2 = 0) :
    ∃ y : ℕ, y^2 = c := by
  refine ⟨∏ r ∈ c.primeFactors, r^(c.factorization r/2),?_⟩
  rw [←Finset.prod_pow]
  apply Eq.trans _ (Nat.prod_factorization_pow_eq_self hc)
  refine Finset.prod_congr rfl fun r hr => ?_
  rw [←pow_mul]
  congr 1
  have := even r hr
  omega

lemma cofactor_val {b t c r : ℕ} (bpos : 0 < b) (tc : Odd t) (hr : r.Prime)
    (hrd : r ∣ 2^b+1) (hc : 2^(b*t)+1=(2^b+1)*c) : c.factorization r=t.factorization r := by
  let _ : Fact r.Prime := ⟨hr⟩
  have nd : ¬ r ∣ 2^b := fun h => hr.not_dvd_one ((Nat.dvd_add_right h).mp hrd)
  have nr2 : r ≠ 2 := by rintro rfl; exact nd (dvd_pow_self 2 bpos.ne')
  have cc : c ≠ 0 := by intro z; simp [z] at hc
  have lte := padicValNat.pow_add_pow (p:=r) (x:=2^b) (y:=1) (hr.odd_of_ne_two nr2) hrd nd tc
  rw [one_pow,←pow_mul] at lte
  have fact : (2^(b*t)+1).factorization r = (2^b+1).factorization r+t.factorization r := by
    simpa only [Nat.factorization_def _ hr] using lte
  rw [hc,Nat.factorization_mul (Nat.succ_ne_zero _) cc,Finsupp.add_apply] at fact
  exact Nat.add_left_cancel fact

/-- Negative Pell descent excludes an entirely square odd-index quotient. -/
theorem nonsquare_layer {b t c:ℕ} (bpos:0 < b) (be:2∣b) (gt:1 < t)
    (hc:2^(b*t)+1=(2^b+1)*c) (y:ℕ) : y^2≠c := by
  intro hy
  obtain ⟨m,hm⟩:=be
  have first:(2^b+1)*1^2=(2^m)^2+1:=by simp [hm,←pow_mul,Nat.mul_comm]
  have second:(2^b+1)*y^2=(2^(m*t))^2+1:=by
    rw [hy,←hc,hm,←pow_mul]; congr 2; ring
  have eq:=same_exponent first second
  have inc:=Nat.mul_lt_mul_of_pos_left gt (show 0 < m by omega)
  omega

/-- For a square x divisible by four, alternating geometric sums at
coprime odd indices have Jacobi symbol one. -/
theorem packet_jacobi {b:ℕ} (bp:0 < b) (be:Even b) (Q:ℕ→ℕ)
    (form:∀ m:ℕ,Odd m → (2^b+1)*Q m=(2^b)^m+1) :
    ∀ m k:ℕ,Odd m → Odd k → m.Coprime k → jacobiSym (Q m) (Q k)=1 := by
  let x:ℕ:=2^b
  have ef:=Nat.even_iff.mp be
  have four:4∣x:=pow_dvd_pow 2 (by omega : 2 ≤ b)
  have x4:x%4=0:=Nat.mod_eq_zero_of_dvd four
  have qc (m:ℕ) (mo:Odd m):(Q m)%4=1:=by
    have e:=congrArg (fun z:ℕ => z%4) (form m mo)
    change ((x+1)*Q m)%4=(x^m+1)%4 at e
    have dx:=four.trans (dvd_pow_self x mo.pos.ne')
    have zm:=Nat.mod_eq_zero_of_dvd dx
    rw [Nat.mul_mod,Nat.add_mod,x4,Nat.add_mod (x^m),zm] at e
    simpa using e
  have qone:Q 1=1:=by
    have h:=form 1 (by decide)
    rw [pow_one] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^b+1) (h.trans (mul_one _).symm)
  have f (i:ℕ) (oi:Odd i):((x:ℤ)+1)*(Q i:ℤ)=(x:ℤ)^i+1:=by exact_mod_cast form i oi
  have plus (t k:ℕ) (to':Odd t) (ko:Odd k) :
      jacobiSym (Q (t+2*k)) (Q k)=jacobiSym (Q t) (Q k) := by
    have odd:Odd (t+2*k):=Nat.odd_iff.mpr (by have:=Nat.odd_iff.mp to'; omega)
    have fm:=f _ odd
    rw [pow_add,show (x:ℤ)^(2*k)=((x:ℤ)^k)^2 by rw [mul_comm 2 k,pow_mul]] at fm
    have id: (Q (t+2*k):ℤ)-(Q t:ℤ) =
        (Q k:ℤ)*((x:ℤ)^t*((x:ℤ)^k-1)):=by
      apply mul_left_cancel₀ (by positivity : (x:ℤ)+1≠0)
      linear_combination fm - f t to' - ((x:ℤ)^t*((x:ℤ)^k-1))*f k ko
    have mod : (Q t:ℤ) ≡ (Q (t+2*k):ℤ) [ZMOD (Q k:ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨_,id⟩
    exact (jacobiSym.mod_left' mod).symm
  have reflect (m t k:ℕ) (mo:Odd m) (to':Odd t) (ko:Odd k) (mt:m+t=2*k) :
      jacobiSym (Q m) (Q k)=jacobiSym (Q t) (Q k) := by
    have zpow:(x:ℤ)^t*(x:ℤ)^m=((x:ℤ)^k)^2:=by
      rw [←pow_add,←pow_mul]; congr 1; omega
    have id: (x:ℤ)^t*(Q m:ℤ)-(Q t:ℤ)=(Q k:ℤ)*((x:ℤ)^k-1):=by
      apply mul_left_cancel₀ (by positivity : (x:ℤ)+1≠0)
      linear_combination (x:ℤ)^t*f m mo - f t to' - ((x:ℤ)^k-1)*f k ko + zpow
    have mod:(Q t:ℤ) ≡ ((x:ℤ)^t*(Q m:ℤ)) [ZMOD (Q k:ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨_,id⟩
    have sym:=jacobiSym.mod_left' mod
    have xo:jacobiSym (x:ℤ) (Q k)=1:=by
      obtain ⟨i,hi⟩:=be
      have eu:b=2*i:=by omega
      change jacobiSym (((2^b:ℕ):ℤ)) (Q k)=1
      rw [eu,Nat.cast_pow,Nat.cast_ofNat,pow_mul,jacobiSym.pow_left]
      change jacobiSym 4 (Q k)^i=1
      rw [jacobiSym.at_four (Nat.odd_iff.mpr (by have:=qc k ko; omega)),one_pow]
    rw [jacobiSym.mul_left,jacobiSym.pow_left,xo,one_pow,one_mul] at sym
    exact sym.symm
  have reci (m k:ℕ) (mo:Odd m) (ko:Odd k):
      jacobiSym (Q m) (Q k)=jacobiSym (Q k) (Q m) :=
    jacobiSym.quadratic_reciprocity_one_mod_four (qc m mo)
      (Nat.odd_iff.mpr (by have:=qc k ko; omega))
  have all (s:ℕ):∀m k:ℕ,m+k ≤ s → Odd m → Odd k → m.Coprime k → jacobiSym (Q m) (Q k)=1:=by
    induction s with
    | zero => intro m k low mo; have:=mo.pos; omega
    | succ s ih =>
      have order (m k:ℕ) (low:m+k ≤ s+1) (mo:Odd m) (ko:Odd k) (cp:m.Coprime k)
          (km:k ≤ m):jacobiSym (Q m) (Q k)=1:=by
        have kp:=ko.pos
        by_cases same:k=m
        · subst k
          have eq:m=1:=by simpa [Nat.Coprime] using cp
          rw [eq,qone,jacobiSym.one_right]
        by_cases hi:2*k ≤ m
        · let t:=m-2*k
          have mt:m=t+2*k:=by dsimp [t]; omega
          have ot:Odd t:=Nat.odd_iff.mpr (by have:=Nat.odd_iff.mp mo; omega)
          have ct:t.Coprime k:=by
            rw [mt] at cp
            simpa [Nat.Coprime,Nat.gcd_add_mul_left_left] using cp
          exact (mt ▸ plus t k ot ko).trans (ih t k (by omega) ot ko ct)
        · let t:=2*k-m
          have mt:m+t=2*k:=by dsimp [t]; omega
          have ot:Odd t:=Nat.odd_iff.mpr (by have:=Nat.odd_iff.mp mo; omega)
          have ct:t.Coprime k:=by
            apply Nat.coprime_iff_gcd_eq_one.mpr
            let d:=t.gcd k
            have dk:d∣k:=Nat.gcd_dvd_right _ _
            have dt:d∣t:=Nat.gcd_dvd_left _ _
            have d2:d∣2*k:=dk.trans (dvd_mul_left _ _)
            have dm:d∣m:=(Nat.dvd_add_left dt).mp (mt ▸ d2)
            have h:d∣m.gcd k:=Nat.dvd_gcd dm dk
            rw [cp.gcd_eq_one] at h
            exact Nat.dvd_one.mp h
          exact (reflect m t k mo ot ko mt).trans (ih t k (by omega) ot ko ct)
      intro m k low mo ko cp
      rcases le_total k m with km|mk
      · exact order m k low mo ko cp km
      · exact (reci m k mo ko).trans (order k m (by omega) ko mo cp.symm mk)
  exact fun m k => all (m+k) m k le_rfl

/-- Specialized exclusion of a prime times a square in a Lehmer sequence,
using the Jacobi-symbol argument of Rotkiewicz. -/
theorem no_prime_square_quotient {b p y:ℕ} (bp:0 < b) (be:Even b) (pr:p.Prime) (po:Odd p)
    (div:p∣2^b+1) : 2^(b*p)+1 ≠ (2^b+1)*(p*y^2) := by
  intro eq
  let _ : Fact p.Prime:=⟨pr⟩
  let x:ℕ:=2^b
  let Q:ℕ→ℕ:=fun m => (x^m+1)/(x+1)
  have form (m:ℕ) (mo:Odd m):(x+1)*Q m=x^m+1 := by
    have d:x+1∣x^m+1:=by simpa using mo.nat_add_dvd_pow_add_pow x 1
    exact Nat.mul_div_cancel' d
  have f (i:ℕ) (oi:Odd i):((x:ℤ)+1)*(Q i:ℤ)=(x:ℤ)^i+1:=by exact_mod_cast form i oi
  have qone:Q 1=1:=by
    have h:=form 1 (by decide)
    rw [pow_one] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x+1) (h.trans (mul_one _).symm)
  have xn:(x:ZMod p) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff (x+1) p).mpr div
  have qval (j:ℕ):((Q (2*j+1):ℕ):ZMod p)=((2*j+1:ℕ):ZMod p):=by
    induction j with
    | zero => simp [qone]
    | succ j ih =>
      have oi (k:ℕ):Odd (2*k+1):=⟨k,rfl⟩
      have hh:=f (2*(j+1)+1) (oi _)
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add] at hh
      have ident:(Q ((2*j+1)+2):ℤ)+(x:ℤ)-1=(x:ℤ)^2*(Q (2*j+1):ℤ):=by
        apply mul_left_cancel₀ (by positivity : (x:ℤ)+1≠0)
        linear_combination hh - (x:ℤ)^2*f (2*j+1) (oi _)
      have mod:=congrArg (fun z:ℤ => (z:ZMod p)) ident
      push_cast at mod ih ⊢
      rw [xn,ih] at mod
      rw [show 2*(j+1)+1=(2*j+1)+2 by omega]
      linear_combination mod
  have pn:p≠2:=by have:=Nat.odd_iff.mp po; omega
  obtain ⟨v,hv⟩:=FiniteField.exists_nonsquare (F:=ZMod p) (by rw [ringChar.eq (ZMod p) p]; exact pn)
  let m:=if Odd v.val then v.val else v.val+p
  have mo:Odd m:=by
    dsimp [m]; split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_odd po
  have mv:(m:ZMod p)=v:=by dsimp [m]; split_ifs <;> simp
  have vn:v≠0:=by intro z; exact hv ⟨0,by simp [z]⟩
  have cp:m.Coprime p:=by
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro d
    exact vn (mv ▸ (ZMod.natCast_eq_zero_iff m p).mpr d)
  have jm:=packet_jacobi bp be Q form m p mo po cp
  have qq:Q p=p*y^2:=by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < x+1)
    rw [form p po]; simpa only [x,←pow_mul] using eq
  have yp:y≠0:=by intro z; exact (by positivity : 2^(b*p)+1≠0) (by simpa [z] using eq)
  have qm:(Q m:ZMod p)=(m:ZMod p):=by obtain ⟨j,hj⟩:=mo; rw [hj]; exact qval j
  have neg:jacobiSym (Q m) p = -1:=by
    apply ZMod.nonsquare_iff_jacobiSym_eq_neg_one.mpr
    simpa only [Int.cast_natCast,qm,mv] using hv
  rw [qq,jacobiSym.mul_right' _ pr.ne_zero (pow_ne_zero 2 yp),jacobiSym.pow_right,neg] at jm
  nlinarith [sq_nonneg (jacobiSym (Q m) y)]

theorem square_if_no_new {a p:ℕ} (apos:0 < a) (ae:Even a) (pr:p.Prime) (po:Odd p)
    (dv:p∣a) (none:∀r:ℕ,r.Prime → (2^a+1).factorization r%2=1 → r∣2^(a/p)+1) :
    ∃ y:ℕ,¬p∣y ∧ p∣2^(a/p)+1 ∧ 2^a+1=(2^(a/p)+1)*(p*y^2) := by
  let b:=a/p
  have spl:b*p=a:=Nat.div_mul_cancel dv
  have pos:0 < b:=Nat.div_pos (Nat.le_of_dvd apos dv) pr.pos
  have cop:=Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat
  have be:2∣b:=cop.dvd_of_dvd_mul_right (spl ▸ even_iff_two_dvd.mp ae)
  have sd:2^b+1∣2^a+1:=by rw [←spl,pow_mul]; simpa using po.nat_add_dvd_pow_add_pow (2^b) 1
  obtain ⟨c,hc⟩:=sd
  have cz:c≠0:=by intro h; exact (by positivity : 2^a+1≠0) (by simpa [h] using hc)
  have old (r:ℕ) (rh:r∈c.primeFactors) (odd:c.factorization r%2=1):r∣2^b+1 := by
    by_contra no
    have whole:(2^a+1).factorization r%2=1 := by
      rw [hc,Nat.factorization_mul (by positivity) cz,Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd no,zero_add]; exact odd
    exact no (none r (Nat.prime_of_mem_primeFactors rh) whole)
  have uniq (r:ℕ) (rh:r∈c.primeFactors) (odd:c.factorization r%2=1):r=p := by
    by_contra ne
    have rp:=Nat.prime_of_mem_primeFactors rh
    have val:=cofactor_val pos po rp (old r rh odd) (spl ▸ hc)
    have nd:¬r∣p:=fun d => ne (((Nat.dvd_prime pr).mp d).resolve_left rp.ne_one)
    rw [Nat.factorization_eq_zero_of_not_dvd nd] at val
    omega
  obtain ⟨r,rh,odd⟩:∃r∈c.primeFactors,c.factorization r%2=1 := by
    by_contra! no
    obtain ⟨y,hy⟩:=square_from_even cz (fun s hs => by have:=no s hs; omega)
    exact nonsquare_layer pos be pr.one_lt (spl ▸ hc) y hy
  obtain rfl:=uniq r rh odd
  have rp:=old r rh odd
  have val:=cofactor_val pos po pr rp (spl ▸ hc)
  have one:c.factorization r=1:=by simpa [Nat.Prime.factorization_self pr] using val
  obtain ⟨d,hd⟩:=Nat.dvd_of_mem_primeFactors rh
  have dz:d≠0:=by intro z; apply cz; simp [hd,z]
  have vd (s:ℕ):c.factorization s=r.factorization s+d.factorization s:=by
    rw [hd,Nat.factorization_mul pr.ne_zero dz,Finsupp.add_apply]
  have dr:d.factorization r=0:=by
    have h:=vd r
    rw [pr.factorization_self,one] at h
    omega
  have sq:∃y:ℕ,y^2=d := by
    apply square_from_even dz
    intro s sh
    by_cases sr:s=r
    · simpa [sr,dr]
    · have sc:s∈c.primeFactors:=Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors sh,
        (Nat.dvd_of_mem_primeFactors sh).trans (hd ▸ dvd_mul_left d _),cz⟩
      have v:=vd s
      have np:¬s∣r:=fun dd => sr (((Nat.dvd_prime pr).mp dd).resolve_left (Nat.prime_of_mem_primeFactors sh).ne_one)
      rw [Nat.factorization_eq_zero_of_not_dvd np,zero_add] at v
      have no:=mt (uniq s sc) sr
      omega
  obtain ⟨y,hy⟩:=sq
  refine ⟨y,?_,rp,?_⟩
  · intro ry
    have rd:r∣d:=hy ▸ ry.trans (dvd_pow_self y (by decide : 2≠0))
    have:=pr.factorization_pos_of_dvd dz rd
    omega
  · rw [hy,←hd]; exact hc


/-- Removing a prime index always loses an odd-multiplicity prime divisor. -/
theorem fresh_one {a p:ℕ} (apos:0 < a) (ae:Even a) (pr:p.Prime) (po:Odd p) (dv:p∣a) :
    ∃r:ℕ,r.Prime ∧ ¬r∣2^(a/p)+1 ∧ (2^a+1).factorization r%2=1 := by
  by_contra! none
  have bad (r:ℕ) (rp:r.Prime) (odd:(2^a+1).factorization r%2=1):r∣2^(a/p)+1 := by
    by_contra no
    exact none r rp no odd
  obtain ⟨y,_,div,eq⟩:=square_if_no_new apos ae pr po dv bad
  have spl:a/p*p=a:=Nat.div_mul_cancel dv
  have twice:2∣a/p*p:=by rw [spl]; exact even_iff_two_dvd.mp ae
  have be:Even (a/p):=even_iff_two_dvd.mpr
    ((Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat).dvd_of_dvd_mul_right twice)
  have pos:=Nat.div_pos (Nat.le_of_dvd apos dv) pr.pos
  exact no_prime_square_quotient pos be pr po div (by rw [spl]; exact eq)

theorem full_stride {a p j:ℕ} (apos:0 < a) (ae:Even a) (pr:p.Prime) (po:Odd p)
    (dv:p^(j+1)∣a) :
    ∃ r:ℕ,r.Prime ∧ (2^(a.factorization 2+1)*p^(j+1))∣r-1 ∧
      p^(j+1)∣orderOf (2:ZMod r) ∧ ¬r∣2^(a/p)+1 ∧ (2^a+1).factorization r%2=1 := by
  obtain ⟨u,hu⟩:=dv
  let b:=u*p^j
  have split : b*p=a := by dsimp [b]; rw [hu,pow_succ]; ring
  have bp:0 < b := by
    by_contra! z
    have bz:b=0:=by omega
    have az:a=0:=by rw [←split,bz,zero_mul]
    omega
  have cop : Nat.Coprime 2 p := Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat
  have pda:p∣a:=split ▸ dvd_mul_left p b
  have beq:a/p=b:=by rw [←split,Nat.mul_div_cancel _ pr.pos]
  obtain ⟨r,rp,new,odd⟩:=fresh_one apos ae pr po pda
  rw [beq] at new
  have lo:1 ≤ (2^a+1).factorization r:=by omega
  have div:r∣2^a+1:=(rp.dvd_iff_one_le_factorization (by positivity)).mpr lo
  have nb : r≠2 := by
    rintro rfl
    have d:=dvd_pow_self 2 apos.ne'
    omega
  have rb : 2 < r := by have:=rp.two_le; omega
  let _ : Fact r.Prime:=⟨rp⟩
  let x:= -((2:ZMod r)^u)
  have calc_pow (i:ℕ) : x^(p^i) = -((2:ZMod r)^(u*p^i)) := by
    dsimp [x]; rw [(po.pow (n:=i)).neg_pow,←pow_mul]
  have root:x^(p^(j+1))=1 := by
    have neg:(2:ZMod r)^a = -1 := cast_neg div
    rw [calc_pow,mul_comm u,←hu,neg,neg_neg]
  have nr:x^(p^j)≠1 := by
    intro h
    rw [calc_pow] at h
    apply new
    rw [←ZMod.natCast_eq_zero_iff]
    push_cast
    dsimp only [b]
    linear_combination -h
  obtain ⟨k,_,eq⟩:=(Nat.dvd_prime_pow pr).mp (orderOf_dvd_of_pow_eq_one root)
  have jk : j < k := by
    by_contra! low
    apply nr
    exact orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow p low)
  have xn:x≠0 := by
    intro zz
    rw [zz,zero_pow (pow_ne_zero _ pr.ne_zero)] at root
    exact zero_ne_one root
  have ord:=ZMod.orderOf_dvd_card_sub_one xn
  rw [eq] at ord
  have ds:p^(j+1)∣r-1 := (pow_dvd_pow p jk).trans ord
  have b0:(2:ZMod r)≠0 := by
    change ((2:ℕ):ZMod r)≠0
    exact fun h => rb.not_ge (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have od :=ZMod.orderOf_dvd_card_sub_one b0
  have nz : orderOf (2:ZMod r) ≠ 0 := by intro z; rw [z,zero_dvd_iff] at od; omega
  have ov:=(Nat.factorization_le_iff_dvd nz (by omega : r-1≠0)).mpr od 2
  rw [order_height rb (2:ZMod r) (cast_neg div)] at ov
  have d2:2^(a.factorization 2+1)∣r-1:=(Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr ov
  have per:x^(2*orderOf (2:ZMod r))=1 := by
    dsimp [x]
    rw [pow_mul,neg_sq,←pow_mul,←pow_mul]
    rw [show u*(2*orderOf (2:ZMod r))=orderOf (2:ZMod r)*(u*2) by ring,pow_mul,pow_orderOf_eq_one,one_pow]
  have reg: p^(j+1)∣orderOf (2:ZMod r) := by
    apply (cop.symm.pow_left _).dvd_of_dvd_mul_left
    exact (pow_dvd_pow p jk).trans (eq ▸ orderOf_dvd_of_pow_eq_one per)
  exact ⟨r,rp,((cop.pow_left _).pow_right _).mul_dvd_of_dvd_of_dvd d2 ds,reg,beq ▸ new,odd⟩

/-- For an even exponent, keeping only the odd prime valuations of the
binary packet preserves the full least common multiple of its orders. -/
theorem exact_order_lcm {a:ℕ} (apos:0 < a) (ev:Even a) :
    let P:=(2^a+1).primeFactors.filter (fun r => Odd ((2^a+1).factorization r))
    P.lcm (fun r => orderOf (2:ZMod r)) = 2*a := by
  classical
  intro P
  let L:=P.lcm (fun r => orderOf (2:ZMod r))
  have high:L∣2*a := by
    apply Finset.lcm_dvd
    intro r hr
    have rd:=Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1
    have h:(2:ZMod r)^a = -1 := cast_neg rd
    exact orderOf_dvd_of_pow_eq_one (show (2:ZMod r)^(2*a)=1 by rw [mul_comm,pow_mul,h]; norm_num)
  have az:2*a≠0:=by positivity
  have nz:L≠0:=by intro z; exact az (zero_dvd_iff.mp (z ▸ high))
  apply Nat.dvd_antisymm high
  apply (Nat.factorization_le_iff_dvd az nz).mp
  intro p
  by_cases pr:p.Prime
  · rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) apos.ne',Finsupp.add_apply]
    by_cases pt:p=2
    · subst p
      obtain ⟨r,rp,big,_,dv,odd⟩:=binary_odd apos ev
      have mem:r∈P:=mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,dv,by positivity⟩,odd⟩
      have d:orderOf (2:ZMod r)∣L:=Finset.dvd_lcm mem
      have o0:orderOf (2:ZMod r)≠0:=by intro z; exact nz (zero_dvd_iff.mp (z ▸ d))
      let _ : Fact r.Prime:=⟨rp⟩
      have v:=(Nat.factorization_le_iff_dvd o0 nz).mpr d 2
      have oh:=order_height (by omega : 2 < r) (2:ZMod r) (show (2:ZMod r)^a = -1 from cast_neg dv)
      rw [oh] at v
      rw [Nat.prime_two.factorization_self]
      omega
    · have nd:¬p∣2:=fun h => pt (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left pr.ne_one)
      rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add]
      cases hv:a.factorization p with
      | zero => exact Nat.zero_le _
      | succ j =>
        have factor:p^(j+1)∣a:=(pr.pow_dvd_iff_le_factorization apos.ne').mpr hv.ge
        obtain ⟨r,rp,_,order,_,odd⟩:=full_stride apos ev pr (pr.odd_of_ne_two pt) factor
        have rd:r∣2^a+1:=(rp.dvd_iff_one_le_factorization (by positivity)).mpr (by omega)
        have mem:r∈P:=mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨rp,rd,by positivity⟩,Nat.odd_iff.mpr odd⟩
        have d:orderOf (2:ZMod r)∣L:=Finset.dvd_lcm mem
        exact (pr.pow_dvd_iff_le_factorization nz).mp (order.trans d)
  · rw [Nat.factorization_eq_zero_of_not_prime _ pr]
    exact Nat.zero_le _

/-- Bound the binary orders at recipients whose own exponent is odd.
The heavy donor leaves at most e-2 other odd-exponent inert bases. -/
def H1 : Prop := ∃ B : ℕ, ∀ (n : ℕ) (S : Finset ℕ) (q : ℕ),
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    let a := n.factorization 2
    let e := n.factorization 3
    Even a → 2 ≤ a → 2 ≤ e →
    q ∈ n.primeFactors → q ≠ 2 → q % 3 = 2 → n.factorization q % 2 = 1 →
    (q % 9 = 8 ∨ 3 ∣ n.factorization q) →
    ∀ r ∈ n.primeFactors, 3 < r → r % 4 = 1 →
    Odd ((1 + 2 ^ a).factorization r) →
    Odd (n.factorization r) →
    ((n.primeFactors.erase q).filter (fun c => c % 3 = 2 ∧ Odd (n.factorization c))).card + 2 ≤ e →
    (e = 2 → r % 3 = 2 → r = q) →
    orderOf (2 : ZMod r) ≤ B

/-- Bound the orders at repeated recipients where the ternary packet also
has odd valuation. At an inert common prime, the ternary height is exact. -/
def H2 : Prop := ∃ B : ℕ, ∀ (n : ℕ) (S : Finset ℕ) (q : ℕ),
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    let a := n.factorization 2
    let e := n.factorization 3
    Even a → 2 ≤ a → 2 ≤ e →
    q ∈ n.primeFactors → q ≠ 2 → q % 3 = 2 → n.factorization q % 2 = 1 →
    (q % 9 = 8 ∨ 3 ∣ n.factorization q) →
    ∀ r ∈ n.primeFactors, 3 < r → r % 4 = 1 →
    Odd ((1 + 2 ^ a).factorization r) →
    Even (n.factorization r) → r ^ 2 ∣ n → Odd ((1 + 3 ^ e).factorization r) →
    (r % 3 = 2 → Even e ∧ (r - 1).factorization 2 = e.factorization 2 + 1 ∧
      ((a.factorization 2 = 1 ∧ e.factorization 2 = 1) ∨ a.factorization 2 < e.factorization 2)) →
    orderOf (2 : ZMod r) ≤ B

/-- Bound the orders at the remaining even-exponent recipients. Each receives
an odd valuation from a third base. The family of such sources obeys the
cardinality constraint imposed by the heavy donor's use of the ternary budget. -/
def H3 : Prop := ∃ B : ℕ, ∀ (n : ℕ) (S : Finset ℕ) (q : ℕ),
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → 3 ∈ S →
    let a := n.factorization 2
    let e := n.factorization 3
    Even a → 2 ≤ a → 2 ≤ e →
    q ∈ n.primeFactors → q ≠ 2 → q % 3 = 2 → n.factorization q % 2 = 1 →
    (q % 9 = 8 ∨ 3 ∣ n.factorization q) →
    ∀ r ∈ n.primeFactors, 3 < r → r % 4 = 1 →
    Odd ((1 + 2 ^ a).factorization r) →
    Even (n.factorization r) → r ^ 2 ∣ n → Even ((1 + 3 ^ e).factorization r) →
    (∃ z ∈ n.primeFactors, z ≠ 2 ∧ z ≠ 3 ∧ z ≠ r ∧
      Odd ((1 + z ^ n.factorization z).factorization r) ∧
      (z ^ 2 ∣ n ∨ (n.factorization z = 1 ∧ 2 * r ≤ z + 1 ∧
        (r % 3 = 2 → z % 3 = 1 → 4 * r ≤ z + 1)))) →
    (let T := n.primeFactors.filter (fun c => 3 < c ∧ c % 3 = 2 ∧
        Odd ((1 + 2 ^ a).factorization c + (1 + 3 ^ e).factorization c))
     let U := T.filter (fun c => ∃ z ∈ n.primeFactors, z ≠ 2 ∧ z ≠ 3 ∧ z ≠ c ∧
        Odd ((1 + z ^ n.factorization z).factorization c))
     T.card + (if q ∈ T \ U then 1 else 2) ≤ e + U.card) →
    orderOf (2 : ZMod r) ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H3 := by
  classical
  rintro ⟨C₁,h₁⟩ ⟨C₂,h₂⟩ ⟨C₃,h₃⟩
  let B := max C₁ (max C₂ C₃)
  refine ⟨B.factorial,?_⟩
  intro n hn S hS sc _ h3s e3 _ _ _ _ _ _ _ ap amin _ _ _ _ _ heavy
  obtain ⟨q,qm,q2,qcl,qo,qh⟩ := heavy
  let a := n.factorization 2
  let e := n.factorization 3
  have af : a = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have ae : Even a := Nat.even_iff.mpr (af ▸ ap)
  have age : 2 ≤ a := af ▸ amin
  have m2 : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization 2 ≠ 0 by change a≠0; omega)
  have m3 : 3 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization 3 ≠ 0 by omega)
  let P := (2^a+1).primeFactors.filter (fun r => Odd ((2^a+1).factorization r))
  have max₁ : C₁ ≤ B := le_max_left ..
  have max₂ : C₂ ≤ B := (le_max_left C₂ C₃).trans (le_max_right ..)
  have max₃ : C₃ ≤ B := (le_max_right C₂ C₃).trans (le_max_right ..)
  have cap (r : ℕ) (mem : r∈P) : orderOf (2:ZMod r) ≤ B := by
    obtain ⟨rf,odd⟩ := mem_filter.mp mem
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rf
    have r2 : r ≠ 2 := by rintro rfl; have:=dvd_pow_self 2 (show a≠0 by omega); omega
    have r3 : r ≠ 3 := by
      rintro rfl
      have cl : (2^a+1)%3=2 := by
        obtain ⟨k,hk⟩:=ae
        rw [hk,show k+k=2*k by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
        change ((1:ℕ)^k%3+1%3)%3=2
        rw [one_pow]; decide
      have := Nat.mod_eq_zero_of_dvd rd
      omega
    have rb : 3 < r := by have:=rp.two_le; omega
    have four := (binary_height rp (by omega) ae rd).1
    rw [add_comm] at odd
    have rm:=recipient_mem hn rp (by omega) m2 odd
    by_cases ro:Odd (n.factorization r)
    · let T := (n.primeFactors.erase q).filter (fun c => c%3=2 ∧ Odd (n.factorization c))
      have sub:T⊆n.primeFactors := (filter_subset _ _).trans (erase_subset _ _)
      have nq:q∉T:=fun h => (ne_of_mem_erase (mem_filter.mp h).1) rfl
      have bd:=heavy_budget hn qm qcl qo qh T sub nq (fun c h => (mem_filter.mp h).2)
      have alone (low:e=2) (rc:r%3=2):r=q:=by
        by_contra ne
        have inT:r∈T:=mem_filter.mpr ⟨mem_erase.mpr ⟨ne,rm⟩,rc,ro⟩
        have sz:=Finset.card_pos.mpr (show T.Nonempty from ⟨r,inT⟩)
        change T.card+2 ≤ e at bd
        omega
      exact (h₁ n S q hn hS sc h3s ae age e3 qm q2 qcl qo qh r rm rb four odd ro bd alone).trans max₁
    · have re:=Nat.not_odd_iff_even.mp ro
      have pos:=rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rm)
      have ep:=Nat.even_iff.mp re
      have sq:r^2∣n:=(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)
      by_cases tr:Odd ((1+3^e).factorization r)
      · have rd3:r∣3^e+1:=by
          rw [add_comm]
          exact (rp.dvd_iff_one_le_factorization (by positivity)).mpr tr.pos
        have matchHeight (rc:r%3=2) := common_height rp rb rc ae rd rd3
        exact (h₂ n S q hn hS sc h3s ae age e3 qm q2 qcl qo qh r rm rb four odd re sq tr
          (fun rc => ⟨(matchHeight rc).1,(ternary_height rp rb rc rd3).2.2,(matchHeight rc).2⟩)).trans max₂
      · have te:=Nat.not_odd_iff_even.mp tr
        obtain ⟨z,zm,z2,z3,zr,zo⟩:=parity_source hn rb m2 m3 (odd.add_even te) re
        have size:=source_size hn zm z2 rp rb zo
        let T:=n.primeFactors.filter (fun c => 3 < c ∧ c%3=2 ∧ Odd ((1+2^a).factorization c+(1+3^e).factorization c))
        have count:=outside_count hn qm qcl qo qh m2 m3 T (filter_subset _ _) (fun c h => (mem_filter.mp h).2)
        exact (h₃ n S q hn hS sc h3s ae age e3 qm q2 qcl qo qh r rm rb four odd re sq te
          ⟨z,zm,z2,z3,zr,zo,size⟩ count).trans max₃
  have lcmEq:=exact_order_lcm (by omega : 0 < a) ae
  change P.lcm (fun r => orderOf (2:ZMod r))=2*a at lcmEq
  have all : P.lcm (fun r => orderOf (2:ZMod r)) ∣ B.factorial := by
    apply Finset.lcm_dvd
    intro r hr
    have div:=Nat.dvd_of_mem_primeFactors (mem_filter.mp hr).1
    have neg:(2:ZMod r)^a = -1:=cast_neg div
    have per:=orderOf_dvd_of_pow_eq_one (show (2:ZMod r)^(2*a)=1 by rw [mul_comm,pow_mul,neg]; norm_num)
    have pos:0 < orderOf (2:ZMod r):=Nat.pos_of_ne_zero (fun h => by rw [h,zero_dvd_iff] at per; omega)
    exact Nat.dvd_factorial pos (cap r hr)
  rw [lcmEq] at all
  have := Nat.le_of_dvd (Nat.factorial_pos B) all
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H3_R3
