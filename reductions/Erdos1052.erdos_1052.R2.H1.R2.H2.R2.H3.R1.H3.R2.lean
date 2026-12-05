import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1
import Mathlib
-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R2.H3.R1.H3.R2 of step Erdos1052.erdos_1052.R2.H1.R2.H2.R2.H3.R1.H3
-- Credit: @davidiach

/-!
For each unitary perfect number in this branch, choose an odd prime p
with maximal exponent m. Let K bound the number of components q^e
with p dividing q^e+1. If their Fermat valuations v_p(q^(p-1)-1)
are at most W and the binary contribution v_p(v_2(n)) is at most V
when active, then m is at most K squared plus 2KW plus 2V.

The bound follows from the valuation identity at each active source.
For every odd source exponent e the square of v_p(e) is at most e,
hence at most m. Completing the square absorbs the sum of these terms.
The only exponent outside this argument is the exponent of 2.

For that binary component, every p-power index j at least 2 up to
v_p(v_2(n)) produces a binary seed divisor r where 2 has order exactly
2^(v_2(v_2(n))+1) times p^j. The old divisors of each successive
quotient account for at most p by lifting the exponent. The quotient
exceeds p, so a new divisor realizes the full order. It suffices to
exclude a single specified order at the binary seed. Distinct indices
force distinct prime divisors congruent to 1 modulo p squared. The
final theorem
also derives all three proposed restrictions from the original bound.

The active-source valuation identity follows the merged reduction
at commit d11be787ea, which adapts an earlier formal proof
(commit 0d753f509c). The cofactor valuation also occurs in PR 99314.
A related maximum-exponent argument for bounded repeated prime bases is
in the reduction Erdos1052.erdos_1052.R2.H1.R4.H2.R3.
-/

namespace OddDonorBudget

theorem dvd_pow_add_one_iff {p q e : ℕ} :
    p ∣ q^e + 1 ↔ (q : ZMod p)^e = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, add_eq_zero_iff_eq_neg]

private theorem subtraction_lift {p x k : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hx : 1 < x) (hd : p ∣ x-1) (hNo : ¬ p ∣ x) (hk : k ≠ 0) :
    (x^k-1).factorization p = (x-1).factorization p + k.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  simpa only [one_pow, Nat.factorization_def _ hp] using
    padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) hx hd hNo hk

/-- The contribution of a source (q^e+1) is its Fermat valuation
modulo powers of (p), plus the valuation of the exponent. -/
theorem source_valuation {p q e : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hq : 1 < q) (he : e ≠ 0) (hSource : p ∣ q^e+1) :
    (q^e+1).factorization p = (q^(p-1)-1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (2 < p) := ⟨hp2⟩
  have hpNoTwo : ¬ p ∣ 2 := fun h => (Nat.not_le_of_gt hp2) (Nat.le_of_dvd (by decide) h)
  have hpNoSub : ¬ p ∣ p-1 := fun h =>
    (Nat.not_le_of_gt (by omega : p-1 < p)) (Nat.le_of_dvd (by omega) h)
  have hNoPow : ¬ p ∣ q^e := fun h =>
    hp.not_dvd_one ((Nat.dvd_add_right h).mp hSource)
  have hNoQ : ¬ p ∣ q := fun h => hNoPow (dvd_pow h he)
  have hqCast : (q : ZMod p) ≠ 0 := fun h =>
    hNoQ ((ZMod.natCast_eq_zero_iff q p).mp h)
  have hSign := dvd_pow_add_one_iff.mp hSource
  have hSmall : ¬ p ∣ q^e-1 := by
    intro h
    have hZero := (ZMod.natCast_eq_zero_iff (q^e-1) p).mpr h
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one, hSign] at hZero
    exact ZMod.neg_one_ne_one (sub_eq_zero.mp hZero)
  have hTwoFactor : (2*e).factorization p = e.factorization p := by
    rw [Nat.factorization_mul (by decide) he, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpNoTwo, zero_add]
  have hSquared : (q^(2*e)-1).factorization p = (q^e+1).factorization p := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two,
      Nat.factorization_mul (by omega)
        (Nat.sub_ne_zero_of_lt (one_lt_pow' hq he)),
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hSmall, add_zero, one_pow]
  have hDoubled : p ∣ q^(2*e)-1 := by
    rw [Nat.mul_comm 2 e, pow_mul, ← one_pow 2, Nat.pow_two_sub_pow_two]
    exact hSource.mul_right _
  have hSubDvd : p ∣ q^(p-1)-1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.cast_one,
      ZMod.pow_card_sub_one_eq_one hqCast, sub_self]
  have hLeft := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : 2*e ≠ 0))
    hDoubled (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : p-1 ≠ 0)
  have hRight := subtraction_lift hp hp2 (one_lt_pow' hq (by omega : p-1 ≠ 0))
    hSubDvd (fun h => hNoQ (hp.dvd_of_dvd_pow h)) (by omega : 2*e ≠ 0)
  rw [← pow_mul, hSquared, Nat.factorization_eq_zero_of_not_dvd hpNoSub, add_zero] at hLeft
  rw [← pow_mul, hTwoFactor] at hRight
  rw [Nat.mul_comm (p-1) (2*e)] at hRight
  exact hLeft.symm.trans hRight

end OddDonorBudget

namespace OddDonorBudget
open Finset

theorem square_le_three_pow (k : ℕ) : k^2 ≤ 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain _|k := k
    · decide
    obtain _|k := k
    · decide
    change (k+2)^2  ≤  3^(k+2) at ih
    change (k+3)^2  ≤  3^(k+2+1)
    rw [pow_succ 3 (k+2)]
    calc (k+3)^2 ≤ (k+3)^2+(2*k^2+6*k+3) := Nat.le_add_right .. 
         _ = (k+2)^2*3 := by ring
         _ ≤ 3^(k+2)*3 := Nat.mul_le_mul_right 3 ih

theorem feedback_le {p e m : ℕ} (hp : 3 ≤ p) (pos : 0<e) (em : e ≤ m) :
    e.factorization p ≤ m.sqrt := by
  apply Nat.le_sqrt'.mpr
  exact (square_le_three_pow _).trans ((Nat.pow_le_pow_left hp _).trans
    ((Nat.le_of_dvd pos (Nat.ordProj_dvd e p)).trans em))

/-- Sum the valuations of the contributing unitary factors. -/
theorem active_balance {n p : ℕ} (un : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (pb : 2<p) :
    let A := n.primeFactors.filter (fun q => p∣q^(n.factorization q)+1)
    n.factorization p = ∑q∈A,(q^(n.factorization q)+1).factorization p := by
  intro A
  obtain ⟨npos,h⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect un
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod npos.ne'] at h
  have twice : (∏q∈n.primeFactors,(q^(n.factorization q)+1))=2*n := by simpa only [add_comm 1] using h
  have nt : ¬p∣2 := fun hd => pb.not_ge (Nat.le_of_dvd (by decide) hd)
  calc n.factorization p = (2*n).factorization p := by
         rw [Nat.factorization_mul (by decide) npos.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nt,zero_add]
       _ = ∑q∈n.primeFactors,(q^(n.factorization q)+1).factorization p := by
         rw [←twice,Nat.factorization_prod_apply (fun q _ => Nat.succ_ne_zero _)]
       _ = _ := by
         symm
         exact sum_subset (filter_subset _ _) (fun q hq out =>
           Nat.factorization_eq_zero_of_not_dvd (fun d => out (mem_filter.mpr ⟨hq,d⟩)))

theorem source_parts {n p q : ℕ} (un : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (pb : 2<p)
    (hq : q∈n.primeFactors) (d : p∣q^(n.factorization q)+1) :
    (q^(n.factorization q)+1).factorization p =
      (q^(p-1)-1).factorization p + (n.factorization q).factorization p := by
  obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
  exact source_valuation pp pb qp.one_lt (qp.factorization_pos_of_dvd un.2.ne' qd).ne' d

theorem quadratic_budget {n p K W V : ℕ} (un : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (pb : 2<p)
    (maximal : ∀q∈n.primeFactors,q≠2 → n.factorization q ≤ n.factorization p)
    (size : (n.primeFactors.filter (fun q => p∣q^(n.factorization q)+1)).card ≤ K)
    (depth : ∀q∈n.primeFactors,p∣q^(n.factorization q)+1 → (q^(p-1)-1).factorization p ≤ W)
    (binary : p∣2^(n.factorization 2)+1 → (n.factorization 2).factorization p ≤ V) :
    n.factorization p  ≤  K^2 + 2*K*W + 2*V := by
  let m := n.factorization p
  let A := n.primeFactors.filter (fun q => p∣q^(n.factorization q)+1)
  have balance := active_balance un pp pb
  change m = ∑q∈A,(q^(n.factorization q)+1).factorization p at balance
  have each (q : ℕ) (hq : q∈A) :
      (q^(n.factorization q)+1).factorization p  ≤  (W + m.sqrt) + (if q=2 then V else 0) := by
    obtain ⟨qm,d⟩ := mem_filter.mp hq
    rw [source_parts un pp pb qm d]
    have fw := depth q qm d
    by_cases two : q=2
    · subst q
      have v := binary d
      simp only [ite_true]; omega
    · have pos := (Nat.prime_of_mem_primeFactors qm).factorization_pos_of_dvd un.2.ne' (Nat.dvd_of_mem_primeFactors qm)
      have v := feedback_le (by omega : 3 ≤ p) pos (maximal q qm two)
      change (n.factorization q).factorization p ≤ m.sqrt at v
      simp only [two,ite_false,add_zero]; omega
  have bound := sum_le_sum each
  rw [←balance,sum_add_distrib] at bound
  have single : (∑q∈A,if q=2 then V else 0)  ≤  V := by
    simp only [sum_ite_eq']
    split <;> omega
  have count : (∑_q∈A,(W+m.sqrt))  ≤  K*(W+m.sqrt) := by
    simpa using Nat.mul_le_mul_right (W+m.sqrt) size
  have total : m ≤ K*(W+m.sqrt)+V := by omega
  have sq := Nat.sqrt_le' m
  have amgm : 2*K*m.sqrt ≤ K^2+m.sqrt^2 := by
    have h : 2*(K:ℤ)*(m.sqrt:ℤ)  ≤  (K:ℤ)^2+(m.sqrt:ℤ)^2 := by nlinarith [sq_nonneg ((K:ℤ)-(m.sqrt:ℤ))]
    exact_mod_cast h
  change m ≤ _
  nlinarith

end OddDonorBudget

namespace OddDonorBudget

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

/-- In the layer from b to bp, the old prime divisors contribute at most p
in total, by LTE. The assumption on b makes the quotient strictly larger. -/
theorem fresh_binary {p b : ℕ} (pp : p.Prime) (po : Odd p) (large : p  ≤  b) :
    ∃ r, r.Prime ∧ r∣2^(b*p)+1 ∧ ¬r∣2^b+1 := by
  have pb := pp.two_le
  have bp : 0<b := by omega
  have div : 2^b+1∣2^(b*p)+1 := by
    rw [pow_mul]; simpa only [one_pow] using po.nat_add_dvd_pow_add_pow (x:=2^b) (y:=1)
  obtain ⟨C,hc⟩ := div
  have cz : C≠0 := by intro z; simp [z] at hc
  have cb : p<C := by
    have xbig : p<2^b := lt_of_le_of_lt large Nat.lt_two_pow_self
    have exp := Nat.pow_le_pow_right (show 0<2^b by positivity) pb
    by_contra! low
    have le := Nat.mul_le_mul_left (2^b+1) low
    have lo := Nat.mul_le_mul_left (2^b) (show p+1 ≤ 2^b by omega)
    rw [pow_mul] at hc
    nlinarith only [exp,hc,le,lo,xbig]
  by_contra! h
  have cd : C∣p := by
    apply (Nat.factorization_le_iff_dvd cz pp.ne_zero).mp
    intro r
    by_cases rp : r.Prime
    · by_cases d : r∣C
      · have root : r∣2^(b*p)+1 := hc ▸ d.trans (dvd_mul_left ..)
        exact (cofactor_val bp po rp (h r rp root) hc).le
      · simp [Nat.factorization_eq_zero_of_not_dvd d]
    · simp [Nat.factorization_eq_zero_of_not_prime _ rp]
  exact cb.not_ge (Nat.le_of_dvd pp.pos cd)

theorem divisor_top {d p t i : ℕ} (pp : p.Prime) (top : d∣2^(t+1)*p^(i+1))
    (n2 : ¬d∣2^t*p^(i+1)) (np : ¬d∣2^(t+1)*p^i) : d=2^(t+1)*p^(i+1) := by
  obtain ⟨w,hw⟩ := top
  have w1 : w=1 := by
    by_contra ne
    obtain ⟨z,zp,zw⟩ := Nat.exists_prime_and_dvd ne
    have zd : z∣2^(t+1)*p^(i+1) := hw ▸ zw.trans (dvd_mul_left ..)
    rcases zp.dvd_mul.mp zd with z2|zP
    · have ze := (Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp (zp.dvd_of_dvd_pow z2)
      subst z
      obtain ⟨s,hs⟩ := zw
      apply n2
      refine ⟨s,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
      calc 2*(2^t*p^(i+1)) = 2^(t+1)*p^(i+1) := by ring
           _ = d*w := hw
           _ = 2*(d*s) := by rw [hs]; ring
    · have ze := (Nat.prime_dvd_prime_iff_eq zp pp).mp (zp.dvd_of_dvd_pow zP)
      subst z
      obtain ⟨s,hs⟩ := zw
      apply np
      refine ⟨s,?_⟩
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      calc p*(2^(t+1)*p^i) = 2^(t+1)*p^(i+1) := by ring
           _ = d*w := hw
           _ = p*(d*s) := by rw [hs]; ring
  simpa only [w1,mul_one] using hw.symm

theorem prime_power_order {p t i : ℕ} (pp : p.Prime) (po : Odd p) (ip : 1 ≤ i) :
    ∃ r, r.Prime ∧ r∣2^(2^t*p^(i+1))+1 ∧ orderOf (2:ZMod r)=2^(t+1)*p^(i+1) := by
  let b := 2^t*p^i
  have pl : p ≤ p^i := by simpa only [pow_one] using Nat.pow_le_pow_right pp.pos ip
  have lb : p ≤ b := pl.trans (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0<2) t))
  have bp : 0<b := pp.pos.trans_le lb
  obtain ⟨r,rp,dr,old⟩ := fresh_binary pp po lb
  have idx : b*p=2^t*p^(i+1) := by dsimp [b]; ring
  have nr : r≠2 := by
    rintro rfl
    have even := dvd_pow_self 2 (mul_pos bp pp.pos).ne'
    omega
  have : Fact r.Prime := ⟨rp⟩
  have : Fact (2<r) := ⟨by have := rp.two_le; omega⟩
  have neg : (2:ZMod r)^(b*p)= -1 := by
    have z := (ZMod.natCast_eq_zero_iff ..).mpr dr
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have nz : (2:ZMod r)^b≠-1 := by
    intro h
    apply old
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast; rw [h]; ring
  have ne : (-1:ZMod r)≠1 := ZMod.neg_one_ne_one
  refine ⟨r,rp,idx ▸ dr,divisor_top pp ?_ ?_ ?_⟩
  · apply orderOf_dvd_of_pow_eq_one
    rw [show 2^(t+1)*p^(i+1)=(b*p)*2 by rw [idx]; ring,pow_mul,neg]; ring
  · intro d
    exact ne (neg.symm.trans (idx.symm ▸ orderOf_dvd_iff_pow_eq_one.mp d))
  · intro d
    have sq := orderOf_dvd_iff_pow_eq_one.mp d
    rw [show 2^(t+1)*p^i=b*2 by dsimp [b]; ring,pow_mul] at sq
    have one := (sq_eq_one_iff.mp sq).resolve_right nz
    rw [pow_mul,one,one_pow] at neg
    exact ne neg.symm

/-- The root at this index is also a root of the entire binary seed. -/
theorem binary_level {a p j : ℕ} (ap : 0<a) (pp : p.Prime) (po : Odd p) (jj : 2 ≤ j) (div : p^j∣a) :
    ∃ r, r.Prime ∧ r∣2^a+1 ∧ orderOf (2:ZMod r)=2^(a.factorization 2+1)*p^j := by
  let t := a.factorization 2
  let u := ordCompl[2] a
  have split : 2^t*u=a := Nat.ordProj_mul_ordCompl_eq_self a 2
  have ou : Odd u := Nat.not_even_iff_odd.mp (fun e => Nat.not_dvd_ordCompl Nat.prime_two ap.ne' (even_iff_two_dvd.mp e))
  have cop := ((Nat.coprime_two_right.mpr po).pow_left j).pow_right t
  have du : p^j∣u := cop.dvd_of_dvd_mul_left (split ▸ div)
  obtain ⟨h,hh⟩ := du
  have oh := ou.of_dvd_nat (show h∣u from hh ▸ dvd_mul_left ..)
  have ih : j-1+1=j := by omega
  obtain ⟨r,rp,rd,per⟩ := prime_power_order (t:=t) pp po (show 1 ≤ j-1 by omega)
  rw [ih] at rd per
  have ext : a=(2^t*p^j)*h := by rw [←split,hh]; ring
  have old : 2^(2^t*p^j)+1∣2^a+1 := by
    rw [ext,pow_mul 2 (2^t*p^j) h]; simpa only [one_pow] using oh.nat_add_dvd_pow_add_pow (x:=2^(2^t*p^j)) (y:=1)
  exact ⟨r,rp,rd.trans old,per⟩

end OddDonorBudget

namespace OddDonorBudget
open Finset

/-- Distinct powers in the exponent force different seed primes in one residue class. -/
theorem binary_level_count {a p : ℕ} (ap : 0 < a) (pp : p.Prime) (po : Odd p) :
    a.factorization p ≤ 1 + ((2^a+1).primeFactors.filter (fun r => p^2 ∣ r-1)).card := by
  classical
  let L := Icc 2 (a.factorization p)
  let B := (2^a+1).primeFactors.filter (fun r => p^2 ∣ r-1)
  let f := fun j : ℕ => 2^(a.factorization 2+1)*p^j
  let ord := fun r : ℕ => orderOf (2:ZMod r)
  have sub : L.image f ⊆ B.image ord := by
    intro x hx
    obtain ⟨j,jm,rfl⟩ := mem_image.mp hx
    obtain ⟨low,high⟩ := mem_Icc.mp jm
    obtain ⟨r,rp,hit,per⟩ := binary_level ap pp po low ((pp.pow_dvd_iff_le_factorization ap.ne').mpr high)
    have rr : r ∈ (2^a+1).primeFactors := Nat.mem_primeFactors.mpr ⟨rp,hit,Nat.succ_ne_zero _⟩
    have r2 : ¬r∣2 := by
      intro hd
      have eq := (Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp hd
      subst r
      have even := dvd_pow_self 2 ap.ne'
      omega
    letI : Fact r.Prime := ⟨rp⟩
    have nonzero : (2:ZMod r)≠0 := by
      intro z
      exact r2 ((ZMod.natCast_eq_zero_iff 2 r).mp z)
    have dv := ZMod.orderOf_dvd_card_sub_one nonzero
    rw [per] at dv
    have good : p^2∣r-1 := (pow_dvd_pow p low).trans ((dvd_mul_left _ _).trans dv)
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨rr,good⟩,per⟩
  have inj : Function.Injective f := by
    intro j k h
    change 2^(a.factorization 2+1)*p^j=2^(a.factorization 2+1)*p^k at h
    exact (Nat.pow_right_injective pp.two_le) (Nat.eq_of_mul_eq_mul_left (by positivity) h)
  have h := (card_le_card sub).trans (card_image_le (s:=B) (f:=ord))
  rw [card_image_of_injective _ inj] at h
  change (Icc 2 (a.factorization p)).card ≤ B.card at h
  rw [Nat.card_Icc] at h
  change a.factorization p ≤ 1+B.card
  omega

end OddDonorBudget

namespace OddDonorBudget
open Finset

theorem cap_binary {a p V : ℕ} (ap : 0<a) (pp : p.Prime) (po : Odd p)
    (exclude : ¬∃ r, r.Prime ∧ r∣2^a+1 ∧ orderOf (2:ZMod r)=2^(a.factorization 2+1)*p^(V+2)) :
    a.factorization p ≤ V+1 := by
  by_contra! high
  exact exclude (binary_level ap pp po (by omega) ((pp.pow_dvd_iff_le_factorization ap.ne').mpr (by omega)))

theorem cap_fermat {q p W : ℕ} (qp : q.Prime) (pp : p.Prime)
    (exclude : ¬p^(W+2)∣q^(p-1)-1) : (q^(p-1)-1).factorization p ≤ W+1 := by
  have pb := pp.two_le
  have nz := Nat.sub_ne_zero_of_lt (one_lt_pow₀ qp.one_lt (show p-1≠0 by omega))
  by_contra! high
  exact exclude ((pp.pow_dvd_iff_le_factorization nz).mpr (by omega))

/-- Every restriction in the reduction is bounded by the original
multiplicity at the receiving prime. -/
theorem necessary_data {n p : ℕ} (un : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (pb : 2<p) :
    let A := n.primeFactors.filter (fun q => p∣q^(n.factorization q)+1)
    A.card ≤ n.factorization p ∧ ∀q∈A,
      (q^(p-1)-1).factorization p + (n.factorization q).factorization p ≤ n.factorization p := by
  intro A
  have balance := active_balance un pp pb
  change n.factorization p=∑q∈A,(q^(n.factorization q)+1).factorization p at balance
  constructor
  · have le : (∑_q∈A,1) ≤ ∑q∈A,(q^(n.factorization q)+1).factorization p := by
      apply sum_le_sum
      intro q hq
      exact pp.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp hq).2
    simpa only [sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,←balance] using le
  · intro q hq
    rw [←source_parts un pp pb (mem_filter.mp hq).1 (mem_filter.mp hq).2,balance]
    exact single_le_sum (f:=fun i : ℕ => (i^(n.factorization i)+1).factorization p) (fun i _ => Nat.zero_le _) hq

theorem level_gives_exponent {a p r t j : ℕ} (ap : 0<a) (pp : p.Prime) (po : Odd p)
    (hit : r∣2^a+1) (per : orderOf (2:ZMod r)=2^t*p^j) : j ≤ a.factorization p := by
  have z := (ZMod.natCast_eq_zero_iff ..).mpr hit
  push_cast at z
  have neg : (2:ZMod r)^a= -1 := eq_neg_of_add_eq_zero_left z
  have d : orderOf (2:ZMod r) ∣ 2*a := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm,pow_mul,neg]; ring
  have sub : p^j∣2*a := (dvd_mul_left _ (2^t)).trans (per ▸ d)
  exact (pp.pow_dvd_iff_le_factorization ap.ne').mp (((Nat.coprime_two_right.mpr po).pow_left j).dvd_of_dvd_mul_left sub)

end OddDonorBudget

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1_H3_R2

open Finset OddDonorBudget

/-- Bound how many distinct prime-power components supply a receiving
odd prime of largest multiplicity. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4  ≤  S.card →
    3  ≤  n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹))  ≤  4 / 3 →
    (4 / 3 : ℚ)  ≤  ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9  ≤  2 ^ n.factorization 2 + 1 →
    ∀ p ∈ R, (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q  ≤  n.factorization p) →
    (n.primeFactors.filter (fun q => p∣q^(n.factorization q)+1)).card  ≤  K

/-- Exclude high Fermat congruences at active source and target pairs.
This tests the two prime bases at a fixed power of the receiving prime. -/
def H2 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4  ≤  S.card →
    3  ≤  n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹))  ≤  4 / 3 →
    (4 / 3 : ℚ)  ≤  ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9  ≤  2 ^ n.factorization 2 + 1 →
    ∀ p ∈ R, (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q  ≤  n.factorization p) →
    ∀ q ∈ n.primeFactors, p∣q^(n.factorization q)+1 → ¬p^(W+2)∣q^(p-1)-1

/-- For a maximizing prime in the binary seed, exclude a second seed divisor
at one specified multiplicative order. The odd part of this order is a
pure power of the first prime. -/
def H3 : Prop :=
  ∃ V : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4  ≤  S.card →
    3  ≤  n.factorization 2 →
    ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹))  ≤  4 / 3 →
    (4 / 3 : ℚ)  ≤  ∏ p ∈ S, (1 + (p : ℚ)⁻¹) →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9  ≤  2 ^ n.factorization 2 + 1 →
    ∀ p ∈ R, (∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q  ≤  n.factorization p) →
    let a := n.factorization 2
    p∣2^a+1 → ¬∃ r : ℕ, r.Prime ∧ r∣2^a+1 ∧
      orderOf (2:ZMod r)=2^(a.factorization 2+1)*p^(V+2)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1.H3 := by
  rintro ⟨K,hK⟩ ⟨W,hW⟩ ⟨V,hV⟩
  refine ⟨K^2+2*K*(W+1)+2*(V+1),?_⟩
  intro n un S R hs ha prod wr ws seed sub big r hr
  obtain ⟨rn,nt,n1⟩ := mem_filter.mp hr
  have pos := (Nat.prime_of_mem_primeFactors rn).factorization_pos_of_dvd un.2.ne' (Nat.dvd_of_mem_primeFactors rn)
  have rmem : r∈n.primeFactors.erase 2 := mem_erase.mpr ⟨nt,rn⟩
  obtain ⟨p,pm,maximum⟩ := exists_max_image (n.primeFactors.erase 2) (fun q => n.factorization q) ⟨r,rmem⟩
  have m : n.factorization r ≤ n.factorization p := maximum r rmem
  obtain ⟨pt,pn⟩ := mem_erase.mp pm
  have pr := Nat.prime_of_mem_primeFactors pn
  have pl := pr.two_le
  have pmem : p∈R := mem_filter.mpr ⟨pn,pt,by omega⟩
  have maximal (q : ℕ) (qm : q∈n.primeFactors) (qt : q≠2) : n.factorization q ≤ n.factorization p :=
    maximum q (mem_erase.mpr ⟨qt,qm⟩)
  apply m.trans (quadratic_budget un pr (by omega) maximal (hK n un hs ha prod wr ws seed sub big p pmem maximal) ?_ ?_)
  · intro q qm active
    exact cap_fermat (Nat.prime_of_mem_primeFactors qm) pr (hW n un hs ha prod wr ws seed sub big p pmem maximal q qm active)
  · intro active
    exact cap_binary (by omega) pr (pr.odd_of_ne_two pt) (hV n un hs ha prod wr ws seed sub big p pmem maximal active)

/-- Each of the three restrictions also follows from the original bound. -/
theorem necessary (old : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1.H3) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨E,old⟩ := old
  refine ⟨⟨E,?_⟩,⟨E,?_⟩,⟨E,?_⟩⟩
  · intro n un S R hs ha prod wr ws seed sub big p pm _
    obtain ⟨pn,nt,_⟩ := mem_filter.mp pm
    have pr := Nat.prime_of_mem_primeFactors pn
    have low := pr.two_le
    exact (necessary_data un pr (by omega)).1.trans (old n un hs ha prod wr ws seed sub big p pm)
  · intro n un S R hs ha prod wr ws seed sub big p pm _ q qm active div
    obtain ⟨pn,nt,_⟩ := mem_filter.mp pm
    have pr := Nat.prime_of_mem_primeFactors pn
    have low := pr.two_le
    have val := (necessary_data un pr (by omega)).2 q (mem_filter.mpr ⟨qm,active⟩)
    have limit := old n un hs ha prod wr ws seed sub big p pm
    have qp := Nat.prime_of_mem_primeFactors qm
    have nz := Nat.sub_ne_zero_of_lt (one_lt_pow₀ qp.one_lt (show p-1≠0 by omega))
    have lower := (pr.pow_dvd_iff_le_factorization nz).mp div
    omega
  · intro n un S R hs ha prod wr ws seed sub big p pm _ a act
    rintro ⟨r,_,hit,per⟩
    obtain ⟨pn,nt,_⟩ := mem_filter.mp pm
    have pr := Nat.prime_of_mem_primeFactors pn
    have low := pr.two_le
    have ap : 0<a := by change 0<n.factorization 2; omega
    have nm : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.prime_two.dvd_iff_one_le_factorization un.2.ne').mpr (by omega),un.2.ne'⟩
    have val := (necessary_data un pr (by omega)).2 2 (mem_filter.mpr ⟨nm,act⟩)
    have limit := old n un hs ha prod wr ws seed sub big p pm
    have lower := level_gives_exponent ap pr (pr.odd_of_ne_two nt) hit per
    change E+2  ≤  (n.factorization 2).factorization p at lower
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R2_H3_R1_H3_R2
