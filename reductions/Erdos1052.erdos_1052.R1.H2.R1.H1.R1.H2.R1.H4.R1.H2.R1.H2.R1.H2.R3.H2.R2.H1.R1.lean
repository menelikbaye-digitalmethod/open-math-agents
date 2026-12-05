import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-! Removing exponent-seed primes and branching vertices from the large
simple-prime count on the repeated-11 branch. -/
open Finset
open scoped Classical
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R2_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow five_dvd_two_pow_add_one kernel_balance_one)

/-- Reaching minus one adds exactly one factor of two to the order. -/
theorem twos_of_neg_power {p u : ℕ} [Fact p.Prime] (podd : p ≠ 2)
    {x : ZMod p} (hu : u ≠ 0) (power : x^u = -1) :
    (orderOf x).factorization 2 = u.factorization 2 + 1 := by
  have minus : (-1 : ZMod p) ≠ 1 := by
    intro h
    have hz : (2:ZMod p)=0 := by linear_combination -h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hz)
    exact podd (Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two |>.mp hd)
  have hit : x^(u*2)=1 := by rw [pow_mul,power]; ring
  obtain ⟨v,hv⟩ := orderOf_dvd_of_pow_eq_one hit
  have ord0 : orderOf x ≠ 0 := by intro h; rw [h,zero_mul] at hv; omega
  have v0 : v ≠ 0 := by intro h; rw [h,mul_zero] at hv; omega
  have odd : ¬2∣v := by
    rintro ⟨w,rfl⟩
    have hu' : u=orderOf x*w := by nlinarith [hv]
    apply minus
    rw [← power,hu',pow_mul,pow_orderOf_eq_one,one_pow]
  have h := congrArg (fun z : ℕ => z.factorization 2) hv
  simp only [Nat.factorization_mul hu (by decide : 2≠0),
    Nat.factorization_mul ord0 v0,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd odd,add_zero] at h
  simpa only [(show (2:ℕ).factorization 2=1 by decide +kernel)] using h.symm

set_option maxHeartbeats 1200000 in
/-- For a pure successor with an even positive exponent of 11, quadratic
reciprocity and lifting the exponent give both multiplicative orders at 2. -/
theorem terminal_orders {s p : ℕ} (hs : 0<s) (hp : p.Prime)
    (eq : p+1=2*11^(2*s)) :
    (orderOf (2 : ZMod p)).factorization 2=3 ∧
    (orderOf (11 : ZMod p)).factorization 2=s.factorization 2+4 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 11) := ⟨by decide⟩
  have hpow : 1 < 11^(2*s) := Nat.one_lt_pow (by omega) (by decide)
  have hp2 : p≠2 := by omega
  have hp4 : p%4=1 := by
    have odd : Odd ((11:ℕ)^(2*s)) := (by decide : Odd (11:ℕ)).pow
    have := Nat.odd_iff.mp odd
    omega
  have hp11 : p%11=10 := by
    have hd : 11 ∣ p+1 := eq ▸ (dvd_pow_self 11 (by omega : 2*s≠0)).mul_left _
    omega
  have nonsquare : ¬ IsSquare (11:ZMod p) := by
    intro h
    have sq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : 11≠2)).mp h
    have cast : (p : ZMod 11)=10 := by
      exact (ZMod.natCast_eq_natCast_iff p 10 11).2 hp11
    rw [cast] at sq
    exact (by decide +kernel : ¬IsSquare (10 : ZMod 11)) sq
  have leg : legendreSym p 11 = -1 := (legendreSym.eq_neg_one_iff' p).2 nonsquare
  have pow11 : (11:ZMod p)^(p/2) = -1 := by
    have he := legendreSym.eq_pow p (11:ℤ)
    rw [leg] at he
    simpa using he.symm
  have heq : p/2 = 11^(2*s)-1 := by omega
  have ord11 := twos_of_neg_power hp2 (by omega : p/2≠0) pow11
  have hmul : (2*s).factorization 2 = s.factorization 2+1 := by
    rw [Nat.factorization_mul (by decide) hs.ne',Finsupp.add_apply]
    rw [(show (2:ℕ).factorization 2=1 by decide +kernel),add_comm]
  have hLTE := padicValNat.pow_two_sub_one (x:=11) (n:=2*s) (by decide)
    (by decide) (by omega) (even_two_mul _)
  have h12 : padicValNat 2 (11+1) = 2 := by decide +kernel
  have h10 : padicValNat 2 (11-1) = 1 := by decide +kernel
  rw [h12,h10,← Nat.factorization_def _ Nat.prime_two,
    ← Nat.factorization_def _ Nat.prime_two] at hLTE
  rw [heq] at ord11
  have full : (orderOf (11 : ZMod p)).factorization 2=s.factorization 2+4 := by omega
  refine ⟨?_,full⟩
  have prod1 : (2:ZMod p)*11^(2*s)=1 := by
    have cast := congrArg (fun t : ℕ => (t : ZMod p)) eq
    push_cast at cast
    simpa using cast.symm
  have invOrder : orderOf (2:ZMod p) = orderOf ((11 : ZMod p)^(2*s)) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    have hn := congrArg (fun t : ZMod p => t^n) prod1
    simp only [mul_pow,one_pow] at hn
    constructor <;> intro h <;> simpa [h] using hn
  have onz : orderOf (11 : ZMod p) ≠ 0 := by
    intro h
    rw [h,Nat.factorization_zero,Finsupp.zero_apply] at full
    omega
  rw [invOrder,orderOf_pow' _ (by omega : 2*s≠0),
    Nat.factorization_div (Nat.gcd_dvd_left ..),Finsupp.tsub_apply,
    Nat.factorization_gcd onz (by omega : 2*s≠0),Finsupp.inf_apply,full,hmul]
  omega

theorem seed_order {p g m : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hm : m%4=2) (dvd : p∣g^m+1) :
    (orderOf (g:ZMod p)).factorization 2=2 ∧ p%4=1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).2 dvd
  push_cast at hz
  have power : (g:ZMod p)^m = -1 := by linear_combination hz
  have hm' : m = 2*(m/2) := by omega
  have fac : m.factorization 2=1 := by
    conv_lhs => rw [hm', Nat.factorization_mul (by decide) (by omega : m/2≠0)]
    simp [(show (2:ℕ).factorization 2=1 by decide +kernel), Nat.factorization_eq_zero_of_not_dvd (show ¬2∣m/2 by omega)]
  have ord := twos_of_neg_power hp2 (by omega : m≠0) power
  have one : (orderOf (g:ZMod p)).factorization 2=2 := by omega
  refine ⟨one,?_⟩
  have nn : orderOf (g:ZMod p)≠0 := by intro h; simp [h] at one
  have dvd4 : 2^2 ∣ orderOf (g:ZMod p) :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nn).2 one.ge
  have nz : (g:ZMod p)≠0 := by
    intro h
    rw [h,zero_pow (by omega : m≠0)] at power
    exact (neg_ne_zero.mpr one_ne_zero) power.symm
  have hd : 4 ∣ p-1 := dvd4.trans (ZMod.orderOf_dvd_card_sub_one nz)
  have := hp.two_le
  omega

theorem successor_not_terminal {p a e : ℕ} (hp : p.Prime) (lo : 11<p)
    (mod3 : p%3=1) (ha : a%4=2) (he : e%4=2)
    (seed : p∣2^a+1 ∨ p∣1+11^e) :
    p%4=1 ∧ ∀ h : ℕ, p+1≠2*11^h := by
  have ph := seed.elim (fun d => (seed_order hp (by omega) ha d).2)
    (fun d => (seed_order (g:=11) hp (by omega) he (by simpa [add_comm] using d)).2)
  refine ⟨ph,?_⟩
  intro h eq
  have even : Even h := by
    by_contra odd
    have ho : Odd h := Nat.not_even_iff_odd.mp odd
    have nat3 : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).2 mod3
    have z := congrArg (fun t : ℕ => (t : ZMod 3)) eq
    push_cast at z
    rw [nat3,show (11:ZMod 3) = -1 by decide,ho.neg_one_pow] at z
    exact (by decide : (1:ZMod 3)+1≠2*(-1)) z
  obtain ⟨s,hs⟩ := even
  have hsplit : h=2*s := by omega
  have pos : 0<s := by
    by_contra! hn
    have hz : h=0 := by omega
    simp [hz] at eq
    omega
  obtain ⟨o2,o11⟩ := terminal_orders pos hp (hsplit ▸ eq)
  rcases seed with d|d
  · have hh : (orderOf (2:ZMod p)).factorization 2=2 := (seed_order (g:=2) hp (by omega) ha d).1
    rw [o2] at hh
    contradiction
  · have hh : (orderOf (11:ZMod p)).factorization 2=2 :=
      (seed_order (g:=11) hp (by omega) he (by simpa [add_comm] using d)).1
    rw [o11] at hh
    omega

/-- Every seed prime above 11 consumes at least one other large simple prime. -/
theorem seed_child {P : Finset ℕ} {a e : ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1)) = 2^(a+1)*11^e*(∏p∈P,p))
    (ha : a%4=2) (he : e%4=2) (seven : 223∈P ∨ 307∈P)
    {p : ℕ} (mem : p∈P) (big : 11<p) (seed : p∣2^a+1 ∨ p∣1+11^e) :
    ∃ q∈P, 11<q ∧ q∣p+1 := by
  classical
  obtain ⟨fromChild,fromTwo,unique,noFive,_,_,_,_⟩ := facts hP
    (prime_dvd_prime_pow (z:=11) (e:=e) (by decide)) E
  have fiveSeed := five_dvd_two_pow_add_one ha
  have five : 5∈P := fromTwo 5 (by norm_num) (by decide) (by decide) fiveSeed
  have no3 : ¬3∣p+1 := by
    intro d
    have h := unique 3 (by norm_num) (by decide) (by decide) p mem 5 five d (by decide)
    omega
  have not3p : ¬3∣p := fun d => (by omega : p≠3)
    ((Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p mem).1).1 d).symm
  have p3 : p%3=1 := by omega
  obtain ⟨p4,noTerminal⟩ := successor_not_terminal (hP p mem).1 big p3 ha he seed
  have no7 : ¬7∣p+1 := by
    intro d
    rcases seven with h|h
    · have := unique 7 (by norm_num) (by decide) (by decide) p mem 223 h d (by decide)
      omega
    · have := unique 7 (by norm_num) (by decide) (by decide) p mem 307 h d (by decide)
      omega
  let m := (p+1)/2
  have split : p+1=2*m := by dsimp [m]; omega
  have oddm : ¬2∣m := by dsimp [m]; omega
  by_contra! none
  have only : ∀{q}, Nat.Prime q → q∣m → q=11 := by
    intro q qp qm
    by_contra q11
    have d : q∣p+1 := split ▸ qm.mul_left 2
    have q2 : q≠2 := fun eq => oddm (eq ▸ qm)
    have inP := fromChild q qp q2 (by simpa using q11) p mem d
    have small : q≤11 := by
      by_contra! hi
      exact none q inP hi d
    have cases : ∀ q : Fin 12, q.val.Prime → q.val=2 ∨ q.val=3 ∨ q.val=5 ∨ q.val=7 ∨ q.val=11 := by decide +kernel
    rcases cases ⟨q,by omega⟩ qp with eq|eq|eq|eq|eq <;> change q = _ at eq <;> subst q
    · exact q2 rfl
    · exact no3 d
    · exact noFive 5 (by norm_num) (by decide) (by decide) fiveSeed p mem d
    · exact no7 d
    · exact q11 rfl
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (n:=m) (by dsimp [m]; omega) only
  exact noTerminal _ (split.trans (congrArg (2*·) pure))

/-- Count child incidences. Disjoint child sets avoid all roots, and every
root has a child. This leaves only nonroot vertices of degrees zero and one. -/
theorem forest_count {S R : Finset ℕ} (C : ℕ→Finset ℕ) (roots : R⊆S)
    (into : ∀p∈S,C p⊆S\R)
    (unique : ∀p∈S, ∀q∈S, ∀t∈C p, t∈C q → p=q)
    (nonempty : ∀p∈R,(C p).Nonempty) :
    S.card ≤ 2*(S.filter fun p => p∉R ∧ (C p).card=0).card+
      (S.filter fun p => p∉R ∧ (C p).card=1).card := by
  classical
  have disj : (S:Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    exact Finset.disjoint_left.mpr (fun t ht hs => ne (unique p hp q hq t ht hs))
  have cap : ∑p∈S,(C p).card ≤ (S\R).card := by
    rw [← Finset.card_biUnion disj]
    exact card_le_card (Finset.biUnion_subset.mpr into)
  have point : ∀ p∈S, 2≤(C p).card+2*(if p∉R ∧ (C p).card=0 then 1 else 0)+
      (if p∉R ∧ (C p).card=1 then 1 else 0)+(if p∈R then 1 else 0) := by
    intro p hp
    by_cases hr : p∈R
    · have h := card_pos.mpr (nonempty p hr)
      simp only [hr,not_true_eq_false,false_and,if_false,if_true,mul_zero,add_zero]
      omega
    · simp only [hr,not_false_eq_true,true_and,if_false,add_zero]
      split_ifs <;> omega
  have total := Finset.sum_le_sum point
  simp only [sum_add_distrib,← mul_sum, Finset.sum_boole, sum_const, nsmul_eq_mul] at total
  have RE : (S.filter fun p => p∈R)=R := by
    ext p
    simp only [mem_filter]
    exact ⟨And.right,fun hp => ⟨roots hp,hp⟩⟩
  rw [RE] at total
  simp only [Nat.cast_id] at total
  have size := Finset.card_sdiff_add_card_eq_card roots
  omega

theorem smooth_pair {d : ℕ} (hd : d≠0)
    (only : ∀ q, q.Prime → q∣d → q=2 ∨ q=11) :
    ∃ i j : ℕ, d=2^i*11^j := by
  let m := d/2^(d.factorization 2)
  have eq : 2^(d.factorization 2)*m=d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have m0 : m≠0 := by intro h; rw [h,mul_zero] at eq; exact hd eq.symm
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two hd
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (p:=11) m0 (by
    intro q qp qm
    rcases only q qp (eq ▸ qm.mul_left _) with h|h
    · exact False.elim (m2 (h ▸ qm))
    · exact h)
  exact ⟨d.factorization 2,m.primeFactorsList.length,eq.symm.trans (congrArg (2^d.factorization 2*·) pure)⟩

theorem one_large_factor {d : ℕ} {C : Finset ℕ} (hd : d≠0)
    (allq : ∀q, q.Prime → q∣d → q=2 ∨ q=11 ∨ q∈C)
    (each : ∀q∈C,q∣d ∧ ¬q*q∣d) (count : C.card=1) :
    ∃ q∈C, ∃ i j : ℕ, d=2^i*11^j*q := by
  obtain ⟨q,hC⟩ := card_eq_one.mp count
  have hq : q∈C := by simp [hC]
  obtain ⟨⟨v,eq⟩,sq⟩ := each q hq
  have hv : v≠0 := by rintro rfl; simp_all
  obtain ⟨i,j,repr⟩ := smooth_pair hv (by
    intro t tp tv
    rcases allq t tp (eq ▸ tv.mul_left q) with h|h|h
    · exact Or.inl h
    · exact Or.inr h
    · have hq' : t=q := by simpa [hC] using h
      exact False.elim (sq (eq ▸ Nat.mul_dvd_mul_left q (hq' ▸ tv))))
  exact ⟨q,hq,i,j,by rw [eq,repr,mul_comm q]⟩

theorem exponent_parity {p q i j : ℕ} (pm : p%3=1) (qm : q%3=1)
    (shape : p+1=2^i*11^j*q) : Odd (i+j) := by
  by_contra ho
  have he := Nat.not_odd_iff_even.mp ho
  have pr : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).2 pm
  have qr : (q:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff q 1 3).2 qm
  have eq := congrArg (fun v : ℕ => (v:ZMod 3)) shape
  push_cast at eq
  rw [pr,qr,mul_one,show (2:ZMod 3)=-1 by decide,show (11:ZMod 3)=-1 by decide,
    ← pow_add,he.neg_one_pow] at eq
  exact (by decide : (1:ZMod 3)+1≠1) eq

theorem primitive_leaf {p i j : ℕ} (prime : p.Prime) (big : 11<p)
    (eq : p+1=2^i*11^j) : (j=0 ∧ i.Prime) ∨ (0<j ∧ i.Coprime j) := by
  by_cases zero : j=0
  · subst j
    simp only [pow_zero,mul_one] at eq
    refine Or.inl ⟨rfl,?_⟩
    apply (Nat.prime_of_pow_sub_one_prime (a:=2) (n:=i) ?_ ?_).2
    · rintro rfl
      norm_num at eq
      omega
    · rwa [show 2^i-1=p by omega]
  refine Or.inr ⟨Nat.pos_of_ne_zero zero,?_⟩
  by_contra nc
  have one : i.gcd j≠1 := nc
  obtain ⟨a,ha⟩ := Nat.gcd_dvd_left i j
  obtain ⟨b,hb⟩ := Nat.gcd_dvd_right i j
  have bn : b≠0 := by intro h; rw [h,mul_zero] at hb; exact zero hb
  have line : (2^a*11^b)^(i.gcd j)=p+1 := by
    rw [mul_pow,← pow_mul,← pow_mul, mul_comm a,← ha,mul_comm b,← hb,← eq]
  have small := (Nat.prime_of_pow_sub_one_prime one
    (show ((2^a*11^b)^(i.gcd j)-1).Prime by rwa [line,Nat.add_sub_cancel])).1
  have large : 11 ≤ 11^b := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<11) (show 1≤b by omega))
  have pos : 0<2^a := by positivity
  nlinarith

set_option maxHeartbeats 1500000 in
/-- The prime 7 can occur in the successor of at most one vertex. Its two
possible suppliers have no large child, giving the final additive two. -/
theorem number_count {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (repeated : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11)
    (he : n.factorization 11%4=2) (ha : padicValNat 2 n%4=2)
    (branch : 223∣n ∨ (307∣n ∧ 613∣n)) :
    let S := n.primeFactors.filter fun p => 11<p ∧ n.factorization p=1
    let internal (p : ℕ) := ¬p∣2^(padicValNat 2 n)+1 ∧ ¬p∣1+11^(n.factorization 11)
    let leaf (p : ℕ) := ∃ i j : ℕ, p+1=2^i*11^j ∧ Odd (i+j) ∧
      ((j=0 ∧ i.Prime) ∨ (0<j ∧ i.Coprime j))
    let unary (p : ℕ) := internal p ∧ ∃ q∈S, ∃ i j : ℕ, p+1=2^i*11^j*q ∧ Odd (i+j)
    S.card ≤ 2*(S.filter leaf).card+(S.filter unary).card+2 := by
  classical
  intro S internal leaf unary
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({11}:Finset ℕ))
  have eleven : 11∣n := (dvd_pow_self 11 two_ne_zero).trans ((repeated 11).2 rfl).2.2
  have pf11 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 11),eleven,perfect.2.ne'⟩
  have simple : ∀p∈n.primeFactors,p≠2 → p≠11 → n.factorization p=1 := by
    intro p h hp2 hp11
    have prime := Nat.prime_of_mem_primeFactors h
    have pos := prime.factorization_pos_of_dvd perfect.2.ne' (Nat.dvd_of_mem_primeFactors h)
    by_contra hne
    have square := (prime.pow_dvd_iff_le_factorization perfect.2.ne').2
      (by omega : 2≤n.factorization p)
    exact hp11 ((repeated p).1 ⟨prime,hp2,square⟩)
  obtain ⟨hP,E⟩ := kernel_balance_one perfect pf11 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have inP {p : ℕ} (hp : p.Prime) (big : 11<p) (hd : p∣n) : p∈P :=
    mem_filter.mpr ⟨mem_erase.mpr ⟨by omega,Nat.mem_primeFactors.mpr ⟨hp,hd,perfect.2.ne'⟩⟩,
      by simp only [mem_singleton]; omega⟩
  have seven : 223∈P ∨ 307∈P :=
    branch.imp (inP (p:=223) (by norm_num) (by decide))
      (fun h => inP (p:=307) (by norm_num) (by decide) h.1)
  have SP : S⊆P := by
    intro p hp
    obtain ⟨pf,big,_⟩ := mem_filter.mp hp
    exact inP (Nat.prime_of_mem_primeFactors pf) big (Nat.dvd_of_mem_primeFactors pf)
  let seed (p : ℕ) := p∣2^(padicValNat 2 n)+1 ∨ p∣1+11^(n.factorization 11)
  let R := S.filter seed
  let C (p : ℕ) := S.filter fun q => q∣p+1
  obtain ⟨fromChild,fromTwo,unique,ex2,_,nosq,_,ex11⟩ := facts hP
    (prime_dvd_prime_pow (z:=11) (e:=n.factorization 11) (by decide)) E
  have cap : ∀p∈S,C p⊆S\R := by
    intro p hp q hc
    obtain ⟨hq,qd⟩ := mem_filter.mp hc
    obtain ⟨qpf,qbig,_⟩ := mem_filter.mp hq
    have qp := Nat.prime_of_mem_primeFactors qpf
    have q2 : q≠2 := by omega
    have q11 : q∉({11}:Finset ℕ) := by simp only [mem_singleton]; omega
    apply mem_sdiff.mpr
    refine ⟨hq,?_⟩
    intro hR
    rcases (mem_filter.mp hR).2 with h|h
    · exact ex2 q qp q2 q11 h p (SP hp) qd
    · exact ex11 q qp q2 q11 h p (SP hp) qd
  have distinct : ∀p∈S,∀q∈S,∀t∈C p,t∈C q → p=q := by
    intro p hp q hq t htp htq
    obtain ⟨ht,dp⟩ := mem_filter.mp htp
    obtain ⟨tpf,tbig,_⟩ := mem_filter.mp ht
    exact unique t (Nat.prime_of_mem_primeFactors tpf) (by omega)
      (by simp only [mem_singleton]; omega) p (SP hp) q (SP hq) dp (mem_filter.mp htq).2
  have largeChild : ∀p∈R,(C p).Nonempty := by
    intro p h
    obtain ⟨hp,hs⟩ := mem_filter.mp h
    have big := (mem_filter.mp hp).2.1
    obtain ⟨q,hq,qbig,qd⟩ := seed_child hP E ha he seven (SP hp) big hs
    have qpf := (mem_erase.mp (mem_filter.mp hq).1).2
    exact ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨qpf,qbig,simple q qpf (by omega) (by omega)⟩,qd⟩⟩
  have result := forest_count (S:=S) (R:=R) C (filter_subset ..) cap distinct largeChild
  have fiveSeed := five_dvd_two_pow_add_one ha
  have five : 5∈P := fromTwo 5 (by decide) (by decide) (by decide) fiveSeed
  have residue {p : ℕ} (hp : p∈S) : p%3=1 := by
    obtain ⟨pf,big,_⟩ := mem_filter.mp hp
    have nd : ¬3∣p := fun h => (by omega : p≠3)
      ((Nat.prime_dvd_prime_iff_eq (by decide) (Nat.prime_of_mem_primeFactors pf)).1 h).symm
    have ns : ¬3∣p+1 := by
      intro d
      have := unique 3 (by decide) (by decide) (by decide) p (SP hp) 5 five d (by decide)
      omega
    omega
  have factors {p : ℕ} (hp : p∈S) (sevenFree : ¬7∣p+1) :
      ∀ q, q.Prime → q∣p+1 → q=2 ∨ q=11 ∨ q∈C p := by
    intro q qp qd
    by_cases q2 : q=2
    · exact Or.inl q2
    by_cases q11 : q=11
    · exact Or.inr (Or.inl q11)
    have hq := fromChild q qp q2 (by simpa using q11) p (SP hp) qd
    have pf := (mem_erase.mp (mem_filter.mp hq).1).2
    have hi : 11<q := by
      by_contra! lo
      have choices : ∀ r : Fin 12, r.val.Prime → r.val=2 ∨ r.val=3 ∨ r.val=5 ∨ r.val=7 ∨ r.val=11 := by decide +kernel
      rcases choices ⟨q,by omega⟩ qp with h|h|h|h|h <;> change q=_ at h <;> subst q
      · exact q2 rfl
      · have big := (mem_filter.mp hp).2.1
        have := unique 3 (by decide) (by decide) (by decide) p (SP hp) 5 five qd (by decide)
        omega
      · exact ex2 5 (by decide) (by decide) (by decide) fiveSeed p (SP hp) qd
      · exact sevenFree qd
      · exact q11 rfl
    exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨pf,hi,simple q pf q2 q11⟩,qd⟩))
  let E7 := S.filter fun p => 7∣p+1
  have sevenSize : E7.card≤1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pm,pd⟩ := mem_filter.mp hp
    obtain ⟨qm,qd⟩ := mem_filter.mp hq
    exact unique 7 (by decide) (by decide) (by decide) p (SP pm) q (SP qm) pd qd
  have leafSub : (S.filter fun p => p∉R ∧ (C p).card=0) ⊆ (S.filter leaf) ∪ E7 := by
    intro p hp
    obtain ⟨pm,_,count⟩ := mem_filter.mp hp
    by_cases sev : 7∣p+1
    · exact mem_union_right _ (mem_filter.mpr ⟨pm,sev⟩)
    obtain ⟨i,j,repr⟩ := smooth_pair (Nat.succ_ne_zero p) (by
      intro q qp qd
      rcases factors pm sev q qp qd with h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exact False.elim ((Finset.notMem_empty q) (Finset.card_eq_zero.mp count ▸ h)))
    have par := exponent_parity (residue pm) (q:=1) (i:=i) (j:=j) (by decide) (by simpa using repr)
    have pair := primitive_leaf (hP p (SP pm)).1 (mem_filter.mp pm).2.1 repr
    exact mem_union_left _ (mem_filter.mpr ⟨pm,i,j,repr,par,pair⟩)
  have leafSize := (card_le_card leafSub).trans (card_union_le ..)
  have unarySub : (S.filter fun p => p∉R ∧ (C p).card=1) ⊆ S.filter unary := by
    intro p hp
    obtain ⟨pm,nroot,count⟩ := mem_filter.mp hp
    have sev : ¬7∣p+1 := by
      intro use7
      obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0<(C p).card)
      obtain ⟨qs,qdiv⟩ := mem_filter.mp hq
      obtain ⟨qpf,qbig,_⟩ := mem_filter.mp qs
      have qprime := Nat.prime_of_mem_primeFactors qpf
      have small : ∀ r : Fin 309, 11<r.val → r.val.Prime → ¬r.val∣224 ∧ ¬r.val∣308 := by decide +kernel
      rcases seven with h|h
      · have eq := unique 7 (by decide) (by decide) (by decide) p (SP pm) 223 h use7 (by decide)
        subst p
        have qb := Nat.le_of_dvd (by decide : 0<224) qdiv
        exact (small ⟨q,by omega⟩ qbig qprime).1 qdiv
      · have eq := unique 7 (by decide) (by decide) (by decide) p (SP pm) 307 h use7 (by decide)
        subst p
        have qb := Nat.le_of_dvd (by decide : 0<308) qdiv
        exact (small ⟨q,by omega⟩ qbig qprime).2 qdiv
    obtain ⟨q,hq,i,j,repr⟩ := one_large_factor (Nat.succ_ne_zero p) (factors pm sev) (by
      intro q hq
      obtain ⟨qs,qd⟩ := mem_filter.mp hq
      obtain ⟨qpf,qbig,_⟩ := mem_filter.mp qs
      exact ⟨qd,nosq q (Nat.prime_of_mem_primeFactors qpf) (by omega)
        (by simp only [mem_singleton]; omega) p (SP pm)⟩) count
    apply mem_filter.mpr
    refine ⟨pm,?_,q,(mem_filter.mp hq).1,i,j,repr,
      exponent_parity (residue pm) (residue (mem_filter.mp hq).1) repr⟩
    simpa [R,seed,internal,pm] using nroot
  have unarySize := card_le_card unarySub
  omega

/-- A bound for the primes whose successor has no prime factors outside 2 and 11. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    16 ≤ padicValNat 2 n → 241 ∣ n → 967 ∣ n → (223 ∣ n ∨ (307 ∣ n ∧ 613 ∣ n)) →
    (∃ p q : ℕ, p≠q ∧ p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧
      (p=58321 ∨ p=82903 ∨ 429943≤p) ∧
      q.Prime ∧ q ∣ n ∧ n.factorization q=1 ∧ 967 ∣ q+1 ∧
      (q=1933 ∨ q=680767 ∨ 1725127≤q)) →
    (∀ d ∈ ([29, 37, 41, 43, 47, 61, 73, 89, 101, 113, 131, 137, 139, 149, 163, 173, 179, 181, 199, 229] : List ℕ), ¬ d ∣ n.factorization 11 / 2) →
    (n.factorization 11 / 2).Prime → 31 ≤ n.factorization 11 / 2 →
    let S := n.primeFactors.filter fun p => 11<p ∧ n.factorization p=1
    (S.filter fun p => ∃ i j : ℕ, p+1=2^i*11^j ∧ Odd (i+j) ∧
      ((j=0 ∧ i.Prime) ∨ (0<j ∧ i.Coprime j))).card ≤ B

/-- A bound for nonseed primes whose successor contains exactly one large
prime in addition to its factors of 2 and 11. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    (∀ k ∈ ([3,5,7,11,13,17,19,23] : List ℕ), ¬ k ∣ n.factorization 11 / 2) →
    16 ≤ padicValNat 2 n → 241 ∣ n → 967 ∣ n → (223 ∣ n ∨ (307 ∣ n ∧ 613 ∣ n)) →
    (∃ p q : ℕ, p≠q ∧ p.Prime ∧ p ∣ n ∧ n.factorization p=1 ∧ 241 ∣ p+1 ∧
      (p=58321 ∨ p=82903 ∨ 429943≤p) ∧
      q.Prime ∧ q ∣ n ∧ n.factorization q=1 ∧ 967 ∣ q+1 ∧
      (q=1933 ∨ q=680767 ∨ 1725127≤q)) →
    (∀ d ∈ ([29, 37, 41, 43, 47, 61, 73, 89, 101, 113, 131, 137, 139, 149, 163, 173, 179, 181, 199, 229] : List ℕ), ¬ d ∣ n.factorization 11 / 2) →
    (n.factorization 11 / 2).Prime → 31 ≤ n.factorization 11 / 2 →
    let S := n.primeFactors.filter fun p => 11<p ∧ n.factorization p=1
    (S.filter fun p => (¬p∣2^(padicValNat 2 n)+1 ∧ ¬p∣1+11^(n.factorization 11)) ∧
      ∃ q∈S, ∃ i j : ℕ, p+1=2^i*11^j*q ∧ Odd (i+j)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R2.H1 := by
  rintro ⟨L,hL⟩ ⟨U,hU⟩
  refine ⟨2*L+U+2,?_⟩
  intro n perfect repeated six he ha a20 a28 seven no13 small big p241 p967 branch pair sieve prime floor
  have h := number_count perfect repeated he ha branch
  exact h.trans (by
    have hl := hL n perfect repeated six he ha a20 a28 seven no13 small big p241 p967 branch pair sieve prime floor
    have hu := hU n perfect repeated six he ha a20 a28 seven no13 small big p241 p967 branch pair sieve prime floor
    dsimp only at h hl hu ⊢
    omega)

theorem conditions_of_bound (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R2.H1) : H1 ∧ H2 := by
  obtain ⟨B,hB⟩ := h
  constructor <;> refine ⟨B,?_⟩ <;>
    intro n perfect repeated six he ha a20 a28 seven no13 small big p241 p967 branch pair sieve prime floor <;>
    exact (Finset.card_le_card (Finset.filter_subset ..)).trans
      (hB n perfect repeated six he ha a20 a28 seven no13 small big p241 p967 branch pair sieve prime floor)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R2_H1_R1
