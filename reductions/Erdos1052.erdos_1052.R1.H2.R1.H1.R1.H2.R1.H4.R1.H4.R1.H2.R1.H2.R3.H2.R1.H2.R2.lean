import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1
import Mathlib

/-! Fixed-core divisibility counts for unitary perfect numbers with 23 as their
sole repeated odd prime. A seed leaf divides a binary cyclotomic value given
by the odd part of the exponent at 23. Distinct eligible prime factors obey
a quadratic bound. The three uniform counts are equivalent to the assigned bound. -/
-- Credit: @romius
open Finset
open scoped Classical
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts five_dvd_two_pow_add_one)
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
theorem terminal_orders {s p : ℕ} (hs : 0<s) (hp : p.Prime)
    (eq : p+1=2*23^(2*s)) :
    (orderOf (2 : ZMod p)).factorization 2=4 ∧
    (orderOf (23 : ZMod p)).factorization 2=s.factorization 2+5 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  have hpow : 1 < 23^(2*s) := Nat.one_lt_pow (by omega) (by decide)
  have hp2 : p≠2 := by omega
  have hp4 : p%4=1 := by
    have odd : Odd ((23:ℕ)^(2*s)) := (by decide : Odd (23:ℕ)).pow
    have := Nat.odd_iff.mp odd
    omega
  have hp23 : p%23=22 := by
    have hd : 23 ∣ p+1 := eq ▸ (dvd_pow_self 23 (by omega : 2*s≠0)).mul_left _
    omega
  have nonsquare : ¬ IsSquare (23:ZMod p) := by
    intro h
    have sq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 (by decide : 23≠2)).mp h
    have cast : (p : ZMod 23)=22 := by
      exact (ZMod.natCast_eq_natCast_iff p 22 23).2 hp23
    rw [cast] at sq
    exact (by decide +kernel : ¬IsSquare (22 : ZMod 23)) sq
  have leg : legendreSym p 23 = -1 := (legendreSym.eq_neg_one_iff' p).2 nonsquare
  have pow23 : (23:ZMod p)^(p/2) = -1 := by
    have he := legendreSym.eq_pow p (23:ℤ)
    rw [leg] at he
    simpa using he.symm
  have heq : p/2 = 23^(2*s)-1 := by omega
  have ord23 := twos_of_neg_power hp2 (by omega : p/2≠0) pow23
  have hmul : (2*s).factorization 2 = s.factorization 2+1 := by
    rw [Nat.factorization_mul (by decide) hs.ne',Finsupp.add_apply]
    rw [(show (2:ℕ).factorization 2=1 by decide +kernel),add_comm]
  have hLTE := padicValNat.pow_two_sub_one (x:=23) (n:=2*s) (by decide)
    (by decide) (by omega) (even_two_mul _)
  have h12 : padicValNat 2 (23+1) = 3 := by decide +kernel
  have h10 : padicValNat 2 (23-1) = 1 := by decide +kernel
  rw [h12,h10,← Nat.factorization_def _ Nat.prime_two,
    ← Nat.factorization_def _ Nat.prime_two] at hLTE
  rw [heq] at ord23
  have full : (orderOf (23 : ZMod p)).factorization 2=s.factorization 2+5 := by omega
  refine ⟨?_,full⟩
  have prod1 : (2:ZMod p)*23^(2*s)=1 := by
    have cast := congrArg (fun t : ℕ => (t : ZMod p)) eq
    push_cast at cast
    simpa using cast.symm
  have invOrder : orderOf (2:ZMod p) = orderOf ((23 : ZMod p)^(2*s)) := by
    apply orderOf_eq_orderOf_iff.mpr
    intro n
    have hn := congrArg (fun t : ZMod p => t^n) prod1
    simp only [mul_pow,one_pow] at hn
    constructor <;> intro h <;> simpa [h] using hn
  have onz : orderOf (23 : ZMod p) ≠ 0 := by
    intro h
    rw [h,Nat.factorization_zero,Finsupp.zero_apply] at full
    omega
  rw [invOrder,orderOf_pow' _ (by omega : 2*s≠0),
    Nat.factorization_div (Nat.gcd_dvd_left ..),Finsupp.tsub_apply,
    Nat.factorization_gcd onz (by omega : 2*s≠0),Finsupp.inf_apply,full,hmul]
  omega
theorem seed_phase {p g m : ℕ} (hp : p.Prime) (hp2 : p≠2) (hm : m≠0)
    (d : p∣g^m+1) :
    (orderOf (g:ZMod p)).factorization 2=m.factorization 2+1 ∧
    orderOf (g:ZMod p)∣p-1 ∧ (g:ZMod p)^m = -1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ _).2 d
  push_cast at h
  have pow : (g:ZMod p)^m = -1 := by linear_combination h
  have nz : (g:ZMod p)≠0 := by
    intro h0
    rw [h0,zero_pow hm] at pow
    exact (neg_ne_zero.mpr one_ne_zero) pow.symm
  exact ⟨twos_of_neg_power hp2 hm pow,ZMod.orderOf_dvd_card_sub_one nz,pow⟩

theorem four_of_even_seed {p g m : ℕ} (hp : p.Prime) (hp2 : p≠2)
    (hm : m≠0) (even : 2∣m) (d : p∣g^m+1) : p%4=1 := by
  obtain ⟨eq,div,_⟩ := seed_phase hp hp2 hm d
  have pos := Nat.prime_two.factorization_pos_of_dvd hm even
  have onz : orderOf (g:ZMod p)≠0 := by intro hh; simp [hh] at eq
  have four : 4 ∣ p-1 := ((Nat.prime_two.pow_dvd_iff_le_factorization onz).2
    (show 2≤(orderOf (g:ZMod p)).factorization 2 by omega)).trans div
  have := hp.two_le
  omega

set_option maxHeartbeats 1300000 in
theorem terminal_transfer {p a e i j : ℕ} (hp : p.Prime) (big : 5<p) (p3 : p%3=1)
    (ha : a%4=2) (e0 : e≠0) (he : 2048∣e)
    (root : p∣2^a+1 ∨ p∣1+23^e) (repr : p+1=2^i*23^j) :
    let u := e/2^(e.factorization 2)
    i=1 ∧ 0<j ∧ j.factorization 2+3=e.factorization 2 ∧
    (¬p∣2^a+1) ∧ p∣1+23^e ∧ p∣2^(8*u)+1 ∧ j<2*u := by
  intro u
  have p2 : p≠2 := by omega
  have p4 : p%4=1 := root.elim
    (fun d => four_of_even_seed hp p2 (by omega) (by omega) d)
    (fun d => four_of_even_seed (g:=23) hp p2 e0 (dvd_trans (by decide : 2∣2048) he)
      (by simpa [add_comm] using d))
  have i1 : i=1 := by
    by_contra neq
    by_cases iz : i=0
    · have odd := Nat.odd_iff.mp ((by decide : Odd (23:ℕ)).pow (n:=j))
      rw [iz,pow_zero,one_mul] at repr
      omega
    · have small : (2:ℕ)^2 ∣ 2^i := pow_dvd_pow 2 (show 2 ≤ i by omega)
      have h : 4∣p+1 := repr ▸ small.mul_right _
      omega
  have eq : p+1=2*23^j := by simpa [i1] using repr
  have even : Even j := by
    by_contra ho
    have oj := Nat.not_even_iff_odd.mp ho
    have mod3 : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).2 p3
    have cast := congrArg (fun x : ℕ => (x:ZMod 3)) eq
    push_cast at cast
    rw [mod3,show (23:ZMod 3)=-1 by decide,oj.neg_one_pow] at cast
    exact (by decide : (1:ZMod 3)+1≠2*(-1)) cast
  obtain ⟨s,hs⟩ := even
  have js : j=2*s := by omega
  have s0 : 0<s := by
    by_contra! nz
    have jz : j=0 := by omega
    simp [jz] at eq
    omega
  have j0 : 0<j := by omega
  obtain ⟨o2,o23⟩ := terminal_orders s0 hp (js ▸ eq)
  have no2 : ¬p∣2^a+1 := by
    intro d
    have h : (orderOf (2:ZMod p)).factorization 2=a.factorization 2+1 :=
      (seed_phase (g:=2) hp p2 (by omega) d).1
    have ae : a=2*(a/2) := by omega
    have one : a.factorization 2=1 := by
      conv_lhs => rw [ae,Nat.factorization_mul (by decide) (by omega : a/2≠0)]
      simp [(show (2:ℕ).factorization 2=1 from Nat.prime_two.factorization_self),
        Nat.factorization_eq_zero_of_not_dvd (show ¬2∣a/2 by omega)]
    omega
  have in23 := root.resolve_left no2
  obtain ⟨ord,_,neg⟩ := seed_phase (g:=23) hp p2 e0 (by simpa [add_comm] using in23)
  have jf : j.factorization 2=s.factorization 2+1 := by
    rw [js,Nat.factorization_mul (by decide) s0.ne',Finsupp.add_apply,
      (show (2:ℕ).factorization 2=1 from Nat.prime_two.factorization_self),add_comm]
  have depth : j.factorization 2+3=e.factorization 2 := by
    change (orderOf (23:ZMod p)).factorization 2=_ at ord
    omega
  let w := j/2^(j.factorization 2)
  have epart : 2^(e.factorization 2)*u=e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have jpart : 2^(j.factorization 2)*w=j := Nat.ordProj_mul_ordCompl_eq_self j 2
  have wo : Odd w := Nat.odd_iff.mpr (by
    have nw : ¬2∣w := Nat.not_dvd_ordCompl Nat.prime_two j0.ne'
    omega)
  have balance : j*(8*u)=e*w := by
    calc
      _ = (2^(j.factorization 2)*w)*(8*u) := congrArg (·*(8*u)) jpart.symm
      _ = (2^(j.factorization 2+3)*u)*w := by rw [pow_add]; ring
      _ = _ := by rw [depth,epart]
  have co : (2:ZMod p)*23^j=1 := by
    have h := congrArg (fun x : ℕ => (x:ZMod p)) eq
    push_cast at h
    simpa using h.symm
  have raised := congrArg (fun x : ZMod p => x^(8*u)) co
  change ((2:ZMod p)*23^j)^(8*u)=1^(8*u) at raised
  change (23:ZMod p)^e = -1 at neg
  rw [mul_pow,← pow_mul,balance,pow_mul (23:ZMod p) e w,neg,wo.neg_one_pow,one_pow] at raised
  have div : p∣2^(8*u)+1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    linear_combination -raised
  refine ⟨i1,j0,depth,no2,in23,div,?_⟩
  have size := Nat.le_of_dvd (Nat.succ_pos _) div
  have strict : 2^(4*j)<23^j := by
    rw [pow_mul]
    exact Nat.pow_lt_pow_left (by decide) j0.ne'
  by_contra! large
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show 8*u≤4*j by omega)
  omega

theorem odd_set_square (W : Finset ℕ) (odd : ∀ t∈W, Odd t) : W.card^2 ≤ ∑t∈W,t := by
  induction W using Finset.induction_on_max with
  | empty => simp
  | insert m W lt ih =>
    have ne : m∉W := fun hm => (lt m hm).false
    have om := Nat.odd_iff.mp (odd m (mem_insert_self ..))
    have ow (t : ℕ) (ht : t∈W) := Nat.odd_iff.mp (odd t (mem_insert_of_mem ht))
    have small : W.card ≤ (range (m/2)).card := by
      apply card_le_card_of_injOn (fun t : ℕ => t/2)
      · intro t ht
        apply mem_range.mpr
        change t/2 < m/2
        have := lt t ht
        have := ow t ht
        omega
      · intro t ht r hr e
        have := ow t ht
        have := ow r hr
        dsimp at e
        omega
    rw [card_range] at small
    have prev := ih (fun t ht => odd t (mem_insert_of_mem ht))
    rw [card_insert_of_notMem ne,sum_insert ne]
    have gap : 2*W.card+1 ≤ m := by omega
    nlinarith

theorem sparse_seed_count {u h : ℕ} {E : Finset ℕ}
    (divisors : E ⊆ (2^(8*u)+1).primeFactors)
    (shapes : ∀ p∈E, ∃ w : ℕ, Odd w ∧ p+1=2*23^(2^h*w)) :
    2^h*E.card^2 ≤ 2*u := by
  classical
  choose f ofw sh using shapes
  let w (p : ℕ) := if hp : p∈E then f p hp else 0
  have ow {p : ℕ} (hp : p∈E) : Odd (w p) := by simpa [w,hp] using ofw p hp
  have eq {p : ℕ} (hp : p∈E) : p+1=2*23^(2^h*w p) := by simpa [w,hp] using sh p hp
  have inj : Set.InjOn w E := by
    intro p hp q hq same
    have e := eq hp
    rw [same,←eq hq] at e
    omega
  have count := odd_set_square (E.image w) (by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact ow hp)
  rw [card_image_of_injOn inj,sum_image inj] at count
  have product : (∏p∈E,p) ∣ 2^(8*u)+1 :=
    (prod_dvd_prod_of_subset _ _ id divisors).trans (Nat.prod_primeFactors_dvd _)
  have prod_le := Nat.le_of_dvd (Nat.succ_pos _) product
  have point : ∀p∈E, (2:ℕ)^((4*2^h)*w p)≤p := by
    intro p hp
    have power : (16:ℕ)^(2^h*w p) ≤ 23^(2^h*w p) := Nat.pow_le_pow_left (by decide) _
    have pos : 0<23^(2^h*w p) := pow_pos (by decide) _
    have := eq hp
    rw [mul_assoc,pow_mul]
    change 16^(2^h*w p)≤p
    omega
  have lower := Finset.prod_le_prod' point
  rw [prod_pow_eq_pow_sum,←mul_sum] at lower
  have bound : 2^h*(∑p∈E,w p)≤2*u := by
    by_contra! larger
    have ex : 8*u+2≤(4*2^h)*(∑p∈E,w p) := by
      rw [mul_assoc]
      omega
    have powers := Nat.pow_le_pow_right (by decide : 0<2) ex
    rw [pow_add] at powers
    have pos : 0<2^(8*u) := pow_pos (by decide) _
    omega
  exact (Nat.mul_le_mul_left _ count).trans bound
theorem candidate_square (e : ℕ) :
    let h := e.factorization 2
    let u := e/2^h
    let E := ((2^(8*u)+1).primeFactors.filter fun p => p∣1+23^e ∧
      ∃ j : ℕ, 0<j ∧ j<2*u ∧ j.factorization 2+3=h ∧ p+1=2*23^j)
    2^(h-3)*E.card^2 ≤ 2*u := by
  classical
  intro h u E
  apply sparse_seed_count (u:=u) (h:=h-3) (filter_subset ..)
  intro p hp
  obtain ⟨_,_,j,jpos,_,depth,eq⟩ := mem_filter.mp hp
  let w := j/2^(j.factorization 2)
  have nd : ¬2∣w := Nat.not_dvd_ordCompl Nat.prime_two jpos.ne'
  have odd : Odd w := Nat.odd_iff.mpr (by omega)
  have fac : 2^(j.factorization 2)*w=j := Nat.ordProj_mul_ordCompl_eq_self j 2
  exact ⟨w,odd,by rw [show h-3=j.factorization 2 by omega,fac,eq]⟩

theorem candidate_empty (e : ℕ) :
    let h := e.factorization 2
    let u := e/2^h
    let E := ((2^(8*u)+1).primeFactors.filter fun p => p∣1+23^e ∧
      ∃ j : ℕ, 0<j ∧ j<2*u ∧ j.factorization 2+3=h ∧ p+1=2*23^j)
    2*u ≤ 2^(h-3) → E=∅ := by
  classical
  intro h u E small
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨_,_,j,jpos,upper,depth,_⟩ := mem_filter.mp hp
  have d : 2^(j.factorization 2)∣j := (Nat.prime_two.pow_dvd_iff_le_factorization jpos.ne').2 le_rfl
  have sz := Nat.le_of_dvd jpos d
  rw [show h-3=j.factorization 2 by omega] at small
  omega

theorem covered_count {S R L U E D : Finset ℕ} (C : ℕ→Finset ℕ) (roots : R⊆S)
    (into : ∀p∈S,C p⊆S\R)
    (unique : ∀p∈S,∀q∈S,∀t∈C p,t∈C q → p=q)
    (leaf : ∀p∈S,p∉D → (C p).card=0 → (p∈R → p∈E) ∧ (p∉R → p∈L))
    (unary : ∀p∈S,p∉D → p∉R → (C p).card=1 → p∈U) :
    S.card ≤ 2*L.card+U.card+E.card+2*D.card := by
  classical
  have disj : (S:Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    exact Finset.disjoint_left.mpr (fun t ht hs => ne (unique p hp q hq t ht hs))
  have cap : ∑p∈S,(C p).card ≤ (S\R).card := by
    rw [← Finset.card_biUnion disj]
    exact card_le_card (Finset.biUnion_subset.mpr into)
  have point : ∀p∈S, 2≤(C p).card+2*(if p∈L then 1 else 0)+
      (if p∈U then 1 else 0)+(if p∈E then 1 else 0)+
      2*(if p∈D then 1 else 0)+(if p∈R then 1 else 0) := by
    intro p hp
    by_cases hd : p∈D
    · simp only [hd,if_true]; omega
    by_cases z : (C p).card=0
    · obtain ⟨root,inner⟩ := leaf p hp hd z
      by_cases hr : p∈R
      · simp only [hr,root hr,if_true]; omega
      · simp only [inner hr,if_true]; omega
    by_cases hr : p∈R
    · simp only [hr,if_true]; omega
    by_cases one : (C p).card=1
    · simp only [unary p hp hd hr one,if_true]; omega
    omega
  have total := Finset.sum_le_sum point
  simp only [sum_add_distrib,←mul_sum,Finset.sum_boole,sum_const,nsmul_eq_mul,Nat.cast_id] at total
  have sub (F : Finset ℕ) : (S.filter fun p => p∈F).card ≤ F.card :=
    card_le_card (fun p hp => (mem_filter.mp hp).2)
  have size := Finset.card_sdiff_add_card_eq_card roots
  have := sub L
  have := sub U
  have := sub E
  have := sub D
  have := sub R
  omega

theorem smooth_pair {d : ℕ} (hd : d≠0)
    (only : ∀ q, q.Prime → q∣d → q=2 ∨ q=23) :
    ∃ i j : ℕ, d=2^i*23^j := by
  let m := d/2^(d.factorization 2)
  have eq : 2^(d.factorization 2)*m=d := Nat.ordProj_mul_ordCompl_eq_self d 2
  have m0 : m≠0 := by intro h; rw [h,mul_zero] at eq; exact hd eq.symm
  have m2 : ¬2∣m := Nat.not_dvd_ordCompl Nat.prime_two hd
  have pure := Nat.eq_prime_pow_of_unique_prime_dvd (p:=23) m0 (by
    intro q qp qm
    rcases only q qp (eq ▸ qm.mul_left _) with h|h
    · exact False.elim (m2 (h ▸ qm))
    · exact h)
  exact ⟨d.factorization 2,m.primeFactorsList.length,eq.symm.trans (congrArg (2^d.factorization 2*·) pure)⟩

theorem one_large_factor {d : ℕ} {C : Finset ℕ} (hd : d≠0)
    (allq : ∀q, q.Prime → q∣d → q=2 ∨ q=23 ∨ q∈C)
    (each : ∀q∈C,q∣d ∧ ¬q*q∣d) (count : C.card=1) :
    ∃ q∈C, ∃ i j : ℕ, d=2^i*23^j*q := by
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
    (shape : p+1=2^i*23^j*q) : Odd (i+j) := by
  by_contra ho
  have he := Nat.not_odd_iff_even.mp ho
  have pr : (p:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff p 1 3).2 pm
  have qr : (q:ZMod 3)=1 := (ZMod.natCast_eq_natCast_iff q 1 3).2 qm
  have eq := congrArg (fun v : ℕ => (v:ZMod 3)) shape
  push_cast at eq
  rw [pr,qr,mul_one,show (2:ZMod 3)=-1 by decide,show (23:ZMod 3)=-1 by decide,
    ← pow_add,he.neg_one_pow] at eq
  exact (by decide : (1:ZMod 3)+1≠1) eq

theorem primitive_leaf {p i j : ℕ} (prime : p.Prime) (big : 5<p)
    (eq : p+1=2^i*23^j) : (j=0 ∧ i.Prime) ∨ (0<j ∧ i.Coprime j) := by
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
  have line : (2^a*23^b)^(i.gcd j)=p+1 := by
    rw [mul_pow,← pow_mul,← pow_mul, mul_comm a,← ha,mul_comm b,← hb,← eq]
  have small := (Nat.prime_of_pow_sub_one_prime one
    (show ((2^a*23^b)^(i.gcd j)-1).Prime by rwa [line,Nat.add_sub_cancel])).1
  have large : 23 ≤ 23^b := by
    simpa using (Nat.pow_le_pow_right (by decide : 0<23) (show 1≤b by omega))
  have pos : 0<2^a := by positivity
  nlinarith

theorem core_prime {p : ℕ} (h : p∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)) : p.Prime ∧ p≠2 ∧ p≠23 := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem core_sources {c : ℕ} (hc : c∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)) :
    c∈({733,823,8191,8461} : Finset ℕ) ∨ c=5 ∨ ∃ k∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),c∣k+1 := by
  simp only [mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Or.inr (Or.inr ⟨5,by decide,by decide⟩)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨13,by decide,by decide⟩)
  · exact Or.inr (Or.inr ⟨103,by decide,by decide⟩)
  · exact Or.inr (Or.inr ⟨823,by decide,by decide⟩)
  · exact Or.inr (Or.inr ⟨733,by decide,by decide⟩)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (Or.inr ⟨8461,by decide,by decide⟩)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)

set_option maxHeartbeats 2400000 in
theorem number_count {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (deep : 2048∣n.factorization 23)
    (amod : padicValNat 2 n%4=2) (given : ∀p∈({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),p∣n) :
    let e := n.factorization 23
    let h := e.factorization 2
    let u := e/2^h
    let S := ((n.primeFactors.erase 2).filter fun p => p∉({23}:Finset ℕ)) \ ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)
    let seed (p : ℕ) := p∣2^(padicValNat 2 n)+1 ∨ p∣1+23^e
    let L := S.filter fun p => ¬seed p ∧ ∃ i j : ℕ, p+1=2^i*23^j ∧ Odd (i+j) ∧ ((j=0 ∧ i.Prime) ∨ (0<j ∧ i.Coprime j))
    let U := S.filter fun p => ¬seed p ∧ ∃ q∈S, ∃ i j : ℕ, p+1=2^i*23^j*q ∧ Odd (i+j)
    let E := ((2^(8*u)+1).primeFactors.filter fun p => p∣1+23^e ∧
      ∃ j : ℕ, 0<j ∧ j<2*u ∧ j.factorization 2+3=h ∧ p+1=2*23^j)
    n.primeFactors.card ≤ 2*L.card + U.card + E.card + 21 ∧
      E = S.filter (fun p => seed p ∧ ∃ i j : ℕ, p+1=2^i*23^j) ∧
      L.card ≤ n.primeFactors.card ∧ U.card ≤ n.primeFactors.card ∧ E.card ≤ n.primeFactors.card := by
  classical
  intro e h u S seed L U E
  let F := ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)
  let Q := ({733,823,8191,8461} : Finset ℕ)
  let P := (n.primeFactors.erase 2).filter (fun p => p∉({23}:Finset ℕ))
  have hn := perfect.2.ne'
  have d23 : 23∣n := (show 23∣23^2 by decide).trans ((rep 23).mpr rfl).2.2
  have m23 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 23),d23,hn⟩
  have e0 : e≠0 := (Nat.Prime.factorization_pos_of_dvd (by decide : Nat.Prime 23) hn d23).ne'
  have simple (p : ℕ) (mem : p∈n.primeFactors) (p2 : p≠2) (p23 : p≠23) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬2≤n.factorization p := fun t => p23 ((rep p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn).mpr t⟩)
    omega
  obtain ⟨hP,bal⟩ := kernel_balance_one perfect m23 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨closed,from2,unique,ex2,_,nosq,from23,ex23⟩ := facts hP
    (prime_dvd_prime_pow (e:=e) (by decide : Nat.Prime 23)) bal
  have fiveSeed := five_dvd_two_pow_add_one amod
  have five : 5∈P := from2 5 (by decide) (by decide) (by decide) fiveSeed
  have three : 3∈P := closed 3 (by decide) (by decide) (by decide) 5 five (by decide)
  have incl : F⊆P := by
    intro p hp
    by_cases h3 : p=3
    · exact h3 ▸ three
    by_cases h5 : p=5
    · exact h5 ▸ five
    obtain ⟨pp,p2,p23⟩ := core_prime hp
    have listed : p∈({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ) := by
      simpa only [F,mem_insert,mem_singleton,h3,h5,false_or] using hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,given p listed,hn⟩⟩,by simpa using p23⟩
  have SP {p : ℕ} (hp : p∈S) : p∈P := (mem_sdiff.mp hp).1
  have SF {p : ℕ} (hp : p∈S) : p∉F := (mem_sdiff.mp hp).2
  have attr {p : ℕ} (hp : p∈S) : p.Prime ∧ p≠2 ∧ p∉({23}:Finset ℕ) :=
    ⟨(hP p (SP hp)).1,(hP p (SP hp)).2,(mem_filter.mp (SP hp)).2⟩
  have big {p : ℕ} (hp : p∈S) : 5<p := by
    have atp := attr hp
    have ne3 : p≠3 := fun eq => SF hp (eq ▸ (by decide : 3∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)))
    have ne5 : p≠5 := fun eq => SF hp (eq ▸ (by decide : 5∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)))
    have ne4 : p≠4 := fun eq => (by decide : ¬ Nat.Prime 4) (eq ▸ atp.1)
    have := atp.1.two_le
    obtain ⟨_,p2,_⟩ := atp
    omega
  have residue {p : ℕ} (hp : p∈S) : p%3=1 := by
    have b := big hp
    have nd : ¬3∣p := fun d => (by omega : p≠3)
      ((Nat.prime_dvd_prime_iff_eq (by decide) (attr hp).1).1 d).symm
    have ns : ¬3∣p+1 := by
      intro d
      have := unique 3 (by decide) (by decide) (by decide) p (SP hp) 5 five d (by decide)
      omega
    omega
  let D := S.filter fun p => ∃c∈F,c∣p+1
  let parents (c : ℕ) := S.filter fun p => c∣p+1
  have residual {p : ℕ} (hp : p∈D) : ∃ c∈Q,c∣p+1 := by
    obtain ⟨ps,c,cf,cd⟩ := mem_filter.mp hp
    obtain ⟨cp,c2,c23⟩ := core_prime cf
    rcases core_sources cf with left|rfl|⟨k,kf,kd⟩
    · exact ⟨c,left,cd⟩
    · exact False.elim (ex2 5 (by decide) (by decide) (by decide) fiveSeed p (SP ps) cd)
    · have same := unique c cp c2 (by simpa using c23) p (SP ps) k (incl kf) cd kd
      exact False.elim (SF ps (same ▸ kf))
  have cover : D⊆Q.biUnion parents := by
    intro p hp
    obtain ⟨c,hc,cd⟩ := residual hp
    exact mem_biUnion.mpr ⟨c,hc,mem_filter.mpr ⟨(mem_filter.mp hp).1,cd⟩⟩
  have singles : ∀c∈Q,(parents c).card ≤ 1 := by
    intro c cq
    have cf : c∈F := by
      simp only [Q,mem_insert,mem_singleton] at cq
      rcases cq with rfl|rfl|rfl|rfl <;> decide
    obtain ⟨cp,c2,c23⟩ := core_prime cf
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨ps,pd⟩ := mem_filter.mp hp
    obtain ⟨qs,qd⟩ := mem_filter.mp hq
    exact unique c cp c2 (by simpa using c23) p (SP ps) q (SP qs) pd qd
  have dcard : D.card≤4 := calc
    D.card ≤ (Q.biUnion parents).card := card_le_card cover
    _ ≤ ∑c∈Q,(parents c).card := card_biUnion_le
    _ ≤ ∑_c∈Q,1 := sum_le_sum singles
    _ = 4 := by decide
  let C (p : ℕ) := S.filter fun q => q∣p+1
  let R := S.filter seed
  have cap : ∀p∈S,C p⊆S\R := by
    intro p hp q hc
    obtain ⟨qs,qd⟩ := mem_filter.mp hc
    obtain ⟨qp,q2,q23⟩ := attr qs
    apply mem_sdiff.mpr
    refine ⟨qs,?_⟩
    intro hR
    rcases (mem_filter.mp hR).2 with d|d
    · exact ex2 q qp q2 q23 d p (SP hp) qd
    · exact ex23 q qp q2 q23 d p (SP hp) qd
  have disjoint : ∀p∈S,∀q∈S,∀t∈C p,t∈C q → p=q := by
    intro p hp q hq t htp htq
    obtain ⟨ts,td⟩ := mem_filter.mp htp
    obtain ⟨tp,t2,t23⟩ := attr ts
    exact unique t tp t2 t23 p (SP hp) q (SP hq) td (mem_filter.mp htq).2
  have factors {p : ℕ} (hp : p∈S) (clean : p∉D) :
      ∀q,q.Prime → q∣p+1 → q=2 ∨ q=23 ∨ q∈C p := by
    intro q qp qd
    by_cases q2 : q=2
    · exact Or.inl q2
    by_cases q23 : q=23
    · exact Or.inr (Or.inl q23)
    have qP := closed q qp q2 (by simpa using q23) p (SP hp) qd
    have qF : q∉F := fun qf => clean (mem_filter.mpr ⟨hp,q,qf,qd⟩)
    exact Or.inr (Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨qP,qF⟩,qd⟩))
  have leaves : ∀p∈S,p∉D → (C p).card=0 → (p∈R → p∈E) ∧ (p∉R → p∈L) := by
    intro p hp clean cnt
    obtain ⟨i,j,eq⟩ := smooth_pair (Nat.succ_ne_zero p) (by
      intro q qp qd
      rcases factors hp clean q qp qd with hq|hq|hq
      · exact Or.inl hq
      · exact Or.inr hq
      · exact False.elim ((Finset.notMem_empty q) (Finset.card_eq_zero.mp cnt ▸ hq)))
    constructor
    · intro root
      obtain ⟨one,jpos,depth,_,div23,div,sz⟩ := terminal_transfer (attr hp).1 (big hp)
        (residue hp) amod e0 deep (mem_filter.mp root).2 eq
      have repj : p+1=2*23^j := by simpa [one] using eq
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(attr hp).1,div,Nat.succ_ne_zero _⟩,
        div23,j,jpos,sz,depth,repj⟩
    · intro nr
      have par := exponent_parity (residue hp) (q:=1) (i:=i) (j:=j) (by decide) (by simpa using eq)
      exact mem_filter.mpr ⟨hp,(fun h => nr (mem_filter.mpr ⟨hp,h⟩)),i,j,eq,par,primitive_leaf (attr hp).1 (big hp) eq⟩
  have unary : ∀p∈S,p∉D → p∉R → (C p).card=1 → p∈U := by
    intro p hp clean nr cnt
    obtain ⟨q,hq,i,j,eq⟩ := one_large_factor (Nat.succ_ne_zero p) (factors hp clean) (by
      intro t ht
      obtain ⟨ts,td⟩ := mem_filter.mp ht
      obtain ⟨tp,t2,t23⟩ := attr ts
      exact ⟨td,nosq t tp t2 t23 p (SP hp)⟩) cnt
    exact mem_filter.mpr ⟨hp,(fun h => nr (mem_filter.mpr ⟨hp,h⟩)),q,(mem_filter.mp hq).1,i,j,eq,
      exponent_parity (residue hp) (residue (mem_filter.mp hq).1) eq⟩
  have count := covered_count (S:=S) (R:=R) C (filter_subset ..) cap disjoint leaves unary
  have all : n.primeFactors ⊆ S ∪ insert 2 (insert 23 F) := by
    intro p hp
    by_cases pf : p∈insert 2 (insert 23 F)
    · exact mem_union_right _ pf
    simp only [mem_insert,not_or] at pf
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_erase.mpr ⟨pf.1,hp⟩,
      by simpa using pf.2.1⟩,pf.2.2⟩)
  have size := (card_le_card all).trans (card_union_le ..)
  have fixed : (insert 2 (insert 23 F)).card=13 := by decide
  have mass : n.primeFactors.card ≤ 2*L.card + U.card + E.card + 21 := by omega
  have exact_seed : E = S.filter (fun p => seed p ∧ ∃ i j : ℕ, p+1=2^i*23^j) := by
    ext p
    constructor
    · intro hp
      obtain ⟨pf,d23p,j,jpos,_,depth,shape⟩ := mem_filter.mp hp
      have pp := Nat.prime_of_mem_primeFactors pf
      have v : 11 ≤ h := (Nat.prime_two.pow_dvd_iff_le_factorization e0).1 deep
      have fj : 2^2 ∣ j := (Nat.prime_two.pow_dvd_iff_le_factorization jpos.ne').2 (by omega)
      have jlarge := Nat.le_of_dvd jpos fj
      have plarge := Nat.pow_le_pow_right (by decide : 0<23) (show 3≤j by omega)
      have pbig : 8461<p := by norm_num at plarge; omega
      have ps : p∈S := by
        apply mem_sdiff.mpr
        refine ⟨from23 p pp (by omega) (by simp only [mem_singleton]; omega) d23p,?_⟩
        intro hc
        simp only [mem_insert,mem_singleton] at hc
        omega
      exact mem_filter.mpr ⟨ps,Or.inr d23p,1,j,by simpa using shape⟩
    · intro hp
      obtain ⟨ps,root,i,j,shape⟩ := mem_filter.mp hp
      obtain ⟨one,jpos,depth,_,div23,div,sz⟩ :=
        terminal_transfer (attr ps).1 (big ps) (residue ps) amod e0 deep root shape
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(attr ps).1,div,Nat.succ_ne_zero _⟩,
        div23,j,jpos,sz,depth,by simpa [one] using shape⟩
  have sub : S⊆n.primeFactors := by
    intro p hp
    exact (mem_erase.mp (mem_filter.mp (SP hp)).1).2
  have bound (pred : ℕ → Prop) [DecidablePred pred] :
      (S.filter pred).card ≤ n.primeFactors.card := card_le_card ((filter_subset ..).trans sub)
  exact ⟨mass,exact_seed,bound _,bound _,exact_seed ▸ bound _⟩

theorem bounded_on_prime_count (K : ℕ) (f : ℕ → ℕ) :
    ∃ B : ℕ, ∀n,Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ K → f n ≤ B := by
  have ft := (Set.finite_Iic K).biUnion (fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k)
  obtain ⟨B,hB⟩ := (ft.image f).bddAbove
  refine ⟨B,fun n hn count => ?_⟩
  exact hB ⟨n,Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr count) ⟨hn,rfl⟩,rfl⟩

/-- Uniformly bound the nonseed primes with a successor supported on 2 and 23. -/
def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) → 2048∣n.factorization 23 →
    padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 → padicValNat 2 n%4=2 →
    (∀p∈({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),p∣n) → ¬16927∣n →
    let e := n.factorization 23
    let S := ((n.primeFactors.erase 2).filter fun p => p∉({23}:Finset ℕ)) \ ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)
    let seed (p : ℕ) := p∣2^(padicValNat 2 n)+1 ∨ p∣1+23^e
    (S.filter fun p => ¬seed p ∧ ∃ i j : ℕ,
      p+1=2^i*23^j ∧ Odd (i+j) ∧ ((j=0 ∧ i.Prime) ∨ (0<j ∧ i.Coprime j))).card ≤ B

/-- Uniformly bound the nonseed primes with exactly one successor outside the fixed primes. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) → 2048∣n.factorization 23 →
    padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 → padicValNat 2 n%4=2 →
    (∀p∈({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),p∣n) → ¬16927∣n →
    let e := n.factorization 23
    let S := ((n.primeFactors.erase 2).filter fun p => p∉({23}:Finset ℕ)) \ ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)
    let seed (p : ℕ) := p∣2^(padicValNat 2 n)+1 ∨ p∣1+23^e
    (S.filter fun p => ¬seed p ∧ ∃ q∈S, ∃ i j : ℕ,
      p+1=2^i*23^j*q ∧ Odd (i+j)).card ≤ B

/-- Uniformly bound the eligible prime factors of the odd part's binary cyclotomic value. -/
def H3 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) → 2048∣n.factorization 23 →
    padicValNat 2 n%20≠10 → padicValNat 2 n%28≠14 → padicValNat 2 n%4=2 →
    (∀p∈({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),p∣n) → ¬16927∣n →
    let e := n.factorization 23
    let h := e.factorization 2
    let u := e/2^h
    ((2^(8*u)+1).primeFactors.filter fun p => p∣1+23^e ∧
      ∃ j : ℕ, 0<j ∧ j<2*u ∧ j.factorization 2+3=h ∧ p+1=2*23^j).card ≤ B

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1.H2 := by
  rintro ⟨B₁,h₁⟩ ⟨B₂,h₂⟩ ⟨B₃,h₃⟩
  obtain ⟨A,hA⟩ := bounded_on_prime_count (2*B₁+B₂+B₃+21) (padicValNat 2)
  refine ⟨A,?_⟩
  intro n per rep deep h20 h28 amod core avoid
  let e := n.factorization 23
  let h := e.factorization 2
  let u := e/2^h
  let S := ((n.primeFactors.erase 2).filter fun p => p∉({23}:Finset ℕ)) \ ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)
  let seed (p : ℕ) := p∣2^(padicValNat 2 n)+1 ∨ p∣1+23^e
  let L := S.filter fun p => ¬seed p ∧ ∃ i j : ℕ,
      p+1=2^i*23^j ∧ Odd (i+j) ∧ ((j=0 ∧ i.Prime) ∨ (0<j ∧ i.Coprime j))
  let U := S.filter fun p => ¬seed p ∧ ∃ q∈S, ∃ i j : ℕ,
      p+1=2^i*23^j*q ∧ Odd (i+j)
  let E := ((2^(8*u)+1).primeFactors.filter fun p => p∣1+23^e ∧
      ∃ j : ℕ, 0<j ∧ j<2*u ∧ j.factorization 2+3=h ∧ p+1=2*23^j)
  have b₁ : L.card ≤ B₁ := h₁ n per rep deep h20 h28 amod core avoid
  have b₂ : U.card ≤ B₂ := h₂ n per rep deep h20 h28 amod core avoid
  have b₃ : E.card ≤ B₃ := h₃ n per rep deep h20 h28 amod core avoid
  have cnt : n.primeFactors.card ≤ 2*L.card+U.card+E.card+21 := (number_count per rep deep amod core).1
  exact hA n per (by omega)

/-- A bound for the assigned branch gives the same uniform bound plus two for all three counts. -/
theorem conditions_of_bound (given : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨A,hA⟩ := given
  constructor
  · refine ⟨A+2,?_⟩
    intro n per rep deep h20 h28 amod core avoid
    exact (number_count per rep deep amod core).2.2.1 |>.trans
      ((OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le per).trans
        (Nat.add_le_add_right (hA n per rep deep h20 h28 amod core avoid) 2))
  constructor
  · refine ⟨A+2,?_⟩
    intro n per rep deep h20 h28 amod core avoid
    exact (number_count per rep deep amod core).2.2.2.1 |>.trans
      ((OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le per).trans
        (Nat.add_le_add_right (hA n per rep deep h20 h28 amod core avoid) 2))
  · refine ⟨A+2,?_⟩
    intro n per rep deep h20 h28 amod core avoid
    exact (number_count per rep deep amod core).2.2.2.2 |>.trans
      ((OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le per).trans
        (Nat.add_le_add_right (hA n per rep deep h20 h28 amod core avoid) 2))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H2_R1_H2_R2
