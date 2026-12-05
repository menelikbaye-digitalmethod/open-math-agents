import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-! The nine simple prime components force a squared 29. A maximal anomalous prime
either has a terminal Wieferich or nonbinary source, or forces a strictly larger
prime of opposite exponent parity. The remaining estimates concern strictly smaller
prime powers in the half-successor of the original prime. -/

/- A least-coordinate application of the public negative Pell contraction in PR 58763. -/

namespace PQOrderPublicPell

theorem no_square_scaling {j k y : ℕ} (jk : j < k) :
    ((2^j)^2+1)*y^2 ≠ (2^k)^2+1 := by
  intro eqn
  classical
  let u := (2:ℕ)^j
  let D : ℤ := (u:ℤ)^2+1
  have hu : 0 < u := by dsimp [u]; positivity
  have hu' : 0 < (u:ℤ) := by exact_mod_cast hu
  have large : 1 < D := by
    have pos : 0 < (u:ℤ)^2 := by positivity
    dsimp [D]
    omega
  let admissible (m : ℕ) := 0 < m ∧ 2*u ∣ m ∧ ∃ z : ℤ, D*z^2=(m:ℤ)^2+1
  have possible : ∃ m, admissible m := by
    refine ⟨2^k,by positivity,?_,(y:ℤ),?_⟩
    · change 2*2^j ∣ 2^k
      rw [←pow_succ']
      exact pow_dvd_pow 2 jk
    · dsimp only [D,u]
      exact_mod_cast eqn
  let m := Nat.find possible
  obtain ⟨positive,divisible,w,soln⟩ := Nat.find_spec possible
  have two : 2*u ≤ m := Nat.le_of_dvd positive divisible
  have step := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1.contract
    (D:=D) (u:=(u:ℤ)) (v:=1) (x:=(m:ℤ)) (y:=|w|)
    large hu' (by decide) (by exact_mod_cast (show u < m by omega)) (abs_nonneg w)
    (by simp [D]) (by simpa only [sq_abs] using soln) (by exact_mod_cast divisible)
  obtain ⟨X,Y,smaller,divX,solX⟩ := step
  have Xnonzero : X ≠ 0 := by
    intro zero
    have one : D*Y^2=1 := by simpa [zero] using solX
    have lhs : D ∣ 1 := ⟨Y^2,one.symm⟩
    have := Int.le_of_dvd (by decide : (0:ℤ)<1) lhs
    omega
  have new : admissible X.natAbs := by
    refine ⟨Int.natAbs_pos.mpr Xnonzero,?_,Y,?_⟩
    · simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr divX
    · simpa only [Int.natCast_natAbs,sq_abs] using solX
  have low := Nat.find_min' possible new
  have strict : X.natAbs < m := by
    exact_mod_cast (show (X.natAbs:ℤ)<(m:ℤ) by simpa only [Int.natCast_natAbs] using smaller)
  exact (Nat.not_lt_of_le low) strict

end PQOrderPublicPell

namespace PQOrder
open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1
private lemma square_from_even {c : ℕ} (hc : c ≠ 0)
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

private lemma cofactor_val {b t c r : ℕ} (bpos : 0 < b) (tc : Odd t) (hr : r.Prime)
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

/-- Distinct binary exponents a square index apart have an odd-valuation prime
in the larger sum that does not divide the smaller sum. -/
theorem fresh {b t : ℕ} (bpos : 0 < b) (beven : 2 ∣ b) (tpos : 1 < t) (tc : Odd t) :
    ∃ r : ℕ, r.Prime ∧ ¬ r ∣ 2^b+1 ∧ (2^(b*t^2)+1).factorization r % 2 = 1 := by
  obtain ⟨m,rfl⟩ := beven
  let B : ℕ := 2^(2*m)+1
  let A : ℕ := 2^((2*m)*t^2)+1
  have hd : B ∣ A := by
    simpa only [B,A,pow_mul,one_pow] using (tc.pow (n:=2)).nat_add_dvd_pow_add_pow (2^(2*m)) 1
  obtain ⟨c,hc⟩ := hd
  have cc : c ≠ 0 := by intro z; simp [A,z] at hc
  have nonsq (y : ℕ) (sq : y^2=c) : False := by
    have first : B*1^2=(2^m)^2+1 := by simp [B,←pow_mul,Nat.mul_comm]
    have second : B*y^2=(2^(m*t^2))^2+1 := by
      rw [sq,←hc,←pow_mul]
      dsimp only [A]
      congr 2
      ring
    have mp : 0 < m := by omega
    have gt : 1 < t^2 := one_lt_pow₀ tpos (by decide)
    have above : m < m*t^2 := by simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left gt mp
    rw [show B=(2^m)^2+1 by simpa using first] at second
    exact PQOrderPublicPell.no_square_scaling above second
  obtain ⟨r,hr,ho⟩ : ∃ r ∈ c.primeFactors, c.factorization r % 2 = 1 := by
    by_contra! none
    obtain ⟨y,hy⟩ := square_from_even cc (fun s hs => by have := none s hs; omega)
    exact nonsq y hy
  have rp := Nat.prime_of_mem_primeFactors hr
  have new : ¬ r ∣ B := by
    intro rd
    have vc := cofactor_val bpos (tc.pow (n:=2)) rp rd hc
    rw [Nat.factorization_pow,Finsupp.smul_apply] at vc
    change c.factorization r = 2 * t.factorization r at vc
    omega
  refine ⟨r,rp,new,?_⟩
  change A.factorization r % 2 = 1
  rw [hc,Nat.factorization_mul (show B ≠ 0 by dsimp [B]; positivity) cc,
    Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd new,zero_add]
  exact ho

private lemma order_lift {b q r : ℕ} (qp : q.Prime) (qo : Odd q)
    (rp : r.Prime) (new : ¬ r ∣ 2^b+1) (div : r ∣ 2^(b*q^2)+1) :
    q ∣ r-1 := by
  let _ : Fact r.Prime := ⟨rp⟩
  let x := -((2:ZMod r)^b)
  have powzero := (ZMod.natCast_eq_zero_iff _ _).mpr div
  push_cast at powzero
  have ee : (2:ZMod r)^(b*q^2) = -1 := by linear_combination powzero
  have root : x^(q^2) = 1 := by
    dsimp only [x]
    rw [(qo.pow (n:=2)).neg_pow,←pow_mul,ee,neg_neg]
  have one : x ≠ 1 := by
    intro hx
    apply new
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    change -((2:ZMod r)^b)=1 at hx
    linear_combination -hx
  have xn : x ≠ 0 := by
    intro z
    rw [z,zero_pow (pow_ne_zero 2 qp.ne_zero)] at root
    exact zero_ne_one root
  obtain ⟨j,hj,ho⟩ := (Nat.dvd_prime_pow qp).mp (orderOf_dvd_of_pow_eq_one root)
  have jo : j ≠ 0 := by
    intro z
    rw [z,pow_zero] at ho
    exact one (orderOf_eq_one_iff.mp ho)
  have xd := ZMod.orderOf_dvd_card_sub_one xn
  rw [ho] at xd
  exact (dvd_pow_self q jo).trans xd

/-- A prime square in a four-divisible exponent forces a strictly larger
binary prime of odd valuation, in the class 1 modulo eight times that prime. -/
theorem successor {a q : ℕ} (apos : 0 < a) (four : 4 ∣ a) (qp : q.Prime) (qo : Odd q)
    (sq : q^2 ∣ a) : ∃ r : ℕ, r.Prime ∧ 8*q ∣ r-1 ∧ q < r ∧
      ¬ r ∣ 2^(a/q^2)+1 ∧ (2^a+1).factorization r % 2 = 1 := by
  let b := a/q^2
  have split : b*q^2=a := Nat.div_mul_cancel sq
  have bpos : 0 < b := Nat.div_pos (Nat.le_of_dvd apos sq) (pow_pos qp.pos _)
  have c24 : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr qo.not_two_dvd_nat
  have c4 : Nat.Coprime 4 (q^2) := (c24.pow_left 2).pow_right 2
  have b4 : 4 ∣ b := c4.dvd_of_dvd_mul_right (split ▸ four)
  obtain ⟨r,rp,new,odd⟩ := fresh bpos ((by decide : 2 ∣ 4).trans b4) qp.one_lt qo
  rw [split] at odd
  have lo : 1 ≤ (2^a+1).factorization r := by omega
  have div : r ∣ 2^a+1 := (rp.dvd_iff_one_le_factorization (by positivity)).mpr lo
  have multiple := order_lift qp qo rp new (split ▸ div)
  have a4 : 4 ≤ a := Nat.le_of_dvd apos four
  have mod := mod_eight_of_dvd_two_pow_four_mul_add_one rp a4 four div
  have rtwo := rp.two_le
  have eight : 8 ∣ r-1 := by omega
  have c8 : Nat.Coprime 8 q := c24.pow_left 3
  exact ⟨r,rp,c8.mul_dvd_of_dvd_of_dvd eight multiple,
    by have := Nat.le_of_dvd (show 0 < r-1 by omega) multiple; omega,new,odd⟩

/-- One maximal eligible prime, independent of which case occurs, dominates
the input. A square-divisor maximum forces the opposite parity at a larger
prime. The parameter M may be the product of the odd component shifts. -/
theorem maximal_candidate {n a M : ℕ} (apos : 0 < a) (four : 4 ∣ a)
    (balance : ∀ r : ℕ, r.Prime → 37 < r →
      (2^a+1).factorization r + M.factorization r = n.factorization r)
    (three : ∀ r : ℕ, r.Prime → 37 < r → n.factorization r % 2 = 1 → r % 3 = 1) :
    let eligible := fun p : ℕ => p.Prime ∧ 37 < p ∧ p % 24=1 ∧
      n.factorization p % 2=1 ∧ M.factorization p % 2=0
    ∀ q : ℕ, eligible q → ∃ s : ℕ, q ≤ s ∧ eligible s ∧
      (∀ t : ℕ, eligible t → t ≤ s) ∧
      (¬s^2 ∣ a ∨ (s^2 ∣ a ∧ ∃ r : ℕ, r.Prime ∧ s < r ∧ 8*s ∣ r-1 ∧ r%8=1 ∧
        ¬r ∣ 2^(a/s^2)+1 ∧ (2^a+1).factorization r % 2 = 1 ∧
        2 ≤ n.factorization r ∧ n.factorization r % 2 = 0 ∧ M.factorization r % 2 = 1)) := by
  classical
  intro eligible q hq
  let T := n.primeFactors.filter eligible
  have mem (p) (h : eligible p) : p ∈ T := by
    apply mem_filter.mpr
    have odd : n.factorization p % 2 = 1 := h.2.2.2.1
    have nonzero : n.factorization p ≠ 0 := by omega
    exact ⟨Finsupp.mem_support_iff.mpr nonzero,h⟩
  have nonempty : T.Nonempty := ⟨q,mem q hq⟩
  let s := T.max' nonempty
  have good : eligible s := (mem_filter.mp (T.max'_mem nonempty)).2
  have maxed (p) (h : eligible p) : p ≤ s := T.le_max' p (mem p h)
  refine ⟨s,maxed q hq,good,maxed,?_⟩
  by_cases hs : s^2 ∣ a
  · right
    have large : 37 < s := good.2.1
    have prime : s.Prime := good.1
    obtain ⟨r,rp,eight,le,old,ro⟩ := successor apos four prime (prime.odd_of_ne_two (by omega)) hs
    have lr : 37 < r := by omega
    have r8 : r%8=1 := by
      have d : 8 ∣ r-1 := (dvd_mul_right 8 s).trans eight
      omega
    have bal := balance r rp lr
    have even : n.factorization r % 2 = 0 := by
      by_contra! no
      have odd : n.factorization r % 2 = 1 := by omega
      have r3 := three r rp lr odd
      have enough : eligible r := ⟨rp,lr,by omega,odd,by omega⟩
      exact (Nat.not_le_of_lt le) (maxed r enough)
    exact ⟨hs,r,rp,le,eight,r8,old,ro,by omega,even,by omega⟩
  · exact Or.inl hs

end PQOrder

/- Terminal odd binary suppliers and the nonbinary square charge. -/
namespace PQTerminal

theorem cubic_charge {a q : ℕ} (ha : 0 < a) (hp : q.Prime) (hq : 2 < q)
    (hc : q^3 ∣ 2^a+1) (hu : ¬ q^2 ∣ a) : q^2 ∣ 2^(q-1)-1 := by
  let _ : Fact q.Prime := ⟨hp⟩
  have hnot : ¬ q ∣ 2 := fun e => (not_le_of_gt hq) (Nat.le_of_dvd (by decide) e)
  have cop : Nat.Coprime 2 q := (hp.coprime_iff_not_dvd.mpr hnot).symm
  have bpos : 1 < 2^(q-1) := Nat.one_lt_pow (by omega) (by decide)
  have hfer : q ∣ 2^(q-1)-1 := Nat.dvd_of_mod_eq_zero (Nat.pow_card_sub_one_sub_one_mod_card hp cop)
  have hpow : ¬ q ∣ 2^(q-1) := fun e => hnot (hp.dvd_of_dvd_pow e)
  have v := padicValNat.pow_sub_pow (hp.odd_of_ne_two (by omega)) bpos hfer hpow (n := 2*a) (by omega)
  rw [one_pow] at v
  have hz : 1 < (2^(q-1))^(2*a) := Nat.one_lt_pow (by omega) bpos
  have t : 2^a+1 ∣ 2^(2*a)-1 := by
    rw [mul_comm 2, pow_mul]
    refine ⟨2^a-1, ?_⟩
    have hh : 1 ≤ (2:ℕ)^a := pow_pos (by decide : 0 < (2:ℕ)) a
    rw [Nat.mul_sub_left_distrib, mul_one]
    have he : (2^a+1)*(2^a) = (2^a)^2+2^a := by ring
    rw [he]
    omega
  have tl : 2^(2*a)-1 ∣ (2^(q-1))^(2*a)-1 := by
    rw [← pow_mul, mul_comm (q-1) (2*a)]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 (dvd_mul_right _ _)
  have ge := (hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hz)).mp (hc.trans (t.trans tl))
  rw [Nat.factorization_def _ hp, v, padicValNat.mul (by decide : (2:ℕ) ≠ 0) ha.ne',
    padicValNat.eq_zero_of_not_dvd hnot, zero_add] at ge
  have hi : padicValNat q a < 2 := by
    by_contra! bad
    apply hu
    exact (hp.pow_dvd_iff_le_factorization ha.ne').mpr (by rwa [Nat.factorization_def _ hp])
  apply (hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt bpos)).mpr
  rw [Nat.factorization_def _ hp]
  omega

theorem binary_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 0 < padicValNat 2 n)
    (hq : 2 < q) :
    (2^(padicValNat 2 n)+1).factorization q +
      (∏ p ∈ n.primeFactors.erase 2, (1 + p^n.factorization p)).factorization q = n.factorization q := by
  have hv := Nat.factorization_def n Nat.prime_two
  have hmem : 2 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2 ≠ 0)
  let f := fun p : ℕ => 1 + p^n.factorization p
  have nonzero (p : ℕ) : f p ≠ 0 := by dsimp [f]; positivity
  have tot : (∑ p ∈ n.primeFactors, (f p).factorization q) = n.factorization q := by
    rw [← Nat.factorization_prod_apply (fun p _ => nonzero p)]
    change (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization q = _
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply]
    simp [Nat.prime_two.factorization, show 2 ≠ q by omega]
  rw [← Finset.add_sum_erase _ _ hmem] at tot
  rw [Nat.factorization_prod_apply (fun p _ => nonzero p)]
  simpa only [f, hv, add_comm 1 (2^padicValNat 2 n)] using tot

theorem terminal_alternatives {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : 24 ≤ padicValNat 2 n) (hq : q.Prime) (h37 : 37 < q)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (hodd : n.factorization q % 2 = 1)
    (hs : (∏ p ∈ n.primeFactors.erase 2, (1 + p^n.factorization p)).factorization q % 2 = 0)
    (ht : ¬ q^2 ∣ padicValNat 2 n) :
    q^2 ∣ 2^(q-1)-1 ∨
      (2^(padicValNat 2 n)+1).factorization q = 1 ∧
      q^2 ∣ ∏ p ∈ n.primeFactors.erase 2, (1 + p^n.factorization p) := by
  have hb := binary_balance hn (by omega) (q:=q) (by omega)
  by_cases h3 : 3 ≤ (2^(padicValNat 2 n)+1).factorization q
  · left
    exact cubic_charge (by omega) hq (by omega)
      ((hq.pow_dvd_iff_le_factorization (by positivity)).mpr h3) ht
  have ne : n.factorization q ≠ 1 := by
    intro he
    have inS := (simple q).mp ⟨hq,by omega,he⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at inS
    omega
  refine Or.inr ⟨by omega, ?_⟩
  exact (hq.pow_dvd_iff_le_factorization
    (Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity)).mpr (by omega)

end PQTerminal

namespace PQSuccessor

theorem cover_prime_powers {u C L : ℕ} (hu : u ≠ 0) (hc : C ≠ 0)
    (h : ∀ r ∈ u.primeFactors, r ^ u.factorization r ∣ C ∨ r ^ u.factorization r ≤ L) :
    u ∣ C * L.factorial := by
  have hprod := mul_ne_zero hc (Nat.factorial_ne_zero L)
  apply (Nat.factorization_le_iff_dvd hu hprod).mp
  intro r
  by_cases he : u.factorization r = 0
  · simp [he]
  have hr : r ∈ u.primeFactors := Finsupp.mem_support_iff.mpr he
  have hp := Nat.prime_of_mem_primeFactors hr
  apply (hp.pow_dvd_iff_le_factorization hprod).mp
  rcases h r hr with hd | hb
  · exact hd.trans (dvd_mul_right C L.factorial)
  · exact (Nat.dvd_factorial (pow_pos hp.pos _) hb).trans (dvd_mul_left L.factorial C)

theorem no_saturated_shift {n p r q u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hpq : p ≠ q)
    (vpr : n.factorization p = 1) (vrr : n.factorization r = 1)
    (hpr : r ∣ 1 + p) (hrq : 0 < n.factorization q)
    (hs : u ∣ 1 + q^n.factorization q) : ¬ r ∣ u := by
  intro hd
  have one : r^2 ∣ (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) := by
    rw [vpr, pow_one, pow_two]
    exact Nat.mul_dvd_mul hpr (hd.trans hs)
  have ch := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1.component_charge
    hn hr hr2 ({p,q} : Finset ℕ) (fun x => n.factorization x) (by
      intro x hx
      refine ⟨rfl, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | h
      · omega
      · simpa [Finset.mem_singleton.mp h] using hrq) (k := 2) (by
        simpa [Finset.prod_insert, hpq] using one)
  omega

/-- Bound the original anomalous prime by genuinely smaller repeated prime powers.
All possible factors at most 37 divide the displayed fixed charge. -/
theorem successor_bound {n q L : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h29 : n.factorization 29 = 2)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (hq : 37 < q) (hm : q % 24 = 1) (ho : n.factorization q % 2 = 1)
    (h : ∀ r : ℕ, r.Prime → 37 < r → r < q → 2 ≤ n.factorization r →
      r ∣ (q+1)/2 → r ^ ((q+1)/2).factorization r ≤ L) :
    q ≤ 2 * (29^2 * 11 * 13 * 17 * 23 * 31 * 37) * L.factorial := by
  let u := (q+1)/2
  have htw : 2*u = q+1 := by dsimp [u]; omega
  have hu : 0 < u := by omega
  have huq : u < q := by omega
  have hu2 : ¬ 2 ∣ u := by dsimp [u]; omega
  have hu3 : ¬ 3 ∣ u := by dsimp [u]; omega
  have he : 0 < n.factorization q := by omega
  have hmQ : q ∈ n.primeFactors := Finsupp.mem_support_iff.mpr he.ne'
  have hadd : q+1 ∣ 1 + q^n.factorization q := by
    simpa only [one_pow, add_comm 1] using
      (Nat.odd_iff.mpr ho).nat_add_dvd_pow_add_pow q 1
  have hus : u ∣ 1 + q^n.factorization q := (htw ▸ dvd_mul_left u 2).trans hadd
  have prod := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) hmQ
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at prod
  have hun : u ∣ n := by
    apply (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp
    rw [htw]
    exact hadd.trans prod
  have hval (p) (hp : p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) := ((simple p).mpr hp).2.2
  have hu5 := no_saturated_shift (p:=19) (r:=5) hn (by decide) (by decide) (by omega)
    (hval 19 (by decide)) (hval 5 (by decide)) (by decide) he hus
  have hu7 := no_saturated_shift (p:=13) (r:=7) hn (by decide) (by decide) (by omega)
    (hval 13 (by decide)) (hval 7 (by decide)) (by decide) he hus
  have hu19 := no_saturated_shift (p:=37) (r:=19) hn (by decide) (by decide) (by omega)
    (hval 37 (by decide)) (hval 19 (by decide)) (by decide) he hus
  have small : ∀ r : Fin 38, r.val.Prime →
      r.val ∈ ({2,3,5,7,11,13,17,19,23,29,31,37} : Finset ℕ) := by decide
  have covered := cover_prime_powers (C:=29^2*11*13*17*23*31*37) (L:=L) hu.ne' (by decide) (by
    intro r hr
    have hprime := Nat.prime_of_mem_primeFactors hr
    have hdiv := Nat.dvd_of_mem_primeFactors hr
    have hle := (Nat.factorization_le_iff_dvd hu.ne' hn.2.ne').mpr hun r
    by_cases hsmall : r ≤ 37
    · left
      have hlist := small ⟨r, by omega⟩ hprime
      change r ∈ ({2,3,5,7,11,13,17,19,23,29,31,37} : Finset ℕ) at hlist
      simp only [Finset.mem_insert, Finset.mem_singleton] at hlist
      rcases hlist with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      any_goals contradiction
      all_goals
        first
        | exact (pow_dvd_pow 29 (hle.trans h29.le)).trans (by decide)
        | exact (pow_dvd_pow _ (hle.trans (hval _ (by decide)).le)).trans (by decide)
    · right
      have nr : r ∣ n := hdiv.trans hun
      have pos := hprime.factorization_pos_of_dvd hn.2.ne' nr
      have n1 : n.factorization r ≠ 1 := by
        intro e
        have ms := (simple r).mp ⟨hprime,by omega,e⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ms
        omega
      exact h r hprime (by omega) ((Nat.le_of_dvd hu hdiv).trans_lt huq) (by omega) hdiv)
  have final := Nat.le_of_dvd (mul_pos (by decide : 0 < 29^2*11*13*17*23*31*37) (Nat.factorial_pos L)) covered
  omega

end PQSuccessor

/- The incoming valuation from an odd component exceeds the valuation of its exponent. -/

namespace PQCharge

/-- Every odd prime which divides a shift supplies at least one copy beyond the copies
in the exponent. This applies even when the component exponent is even. -/
theorem exponent_charge {s p e : ℕ} (hs : s.Prime) (so : Odd s) (he : 0<e)
    (supply : s∣1+p^e) :
    e.factorization s < (1+p^e).factorization s := by
  let : Fact s.Prime := ⟨hs⟩
  let t := e.factorization s
  obtain ⟨m,h⟩ := (hs.pow_dvd_iff_le_factorization he.ne').mpr (le_refl t)
  have ep : e=m*s^t := h.trans (Nat.mul_comm _ _)
  let b := p^m
  have ex : p^e=b^(s^t) := by rw [ep,pow_mul]
  have frob : (b:ZMod s)^(s^t)=(b:ZMod s) := by
    simpa only [ZMod.card] using FiniteField.pow_card_pow t (b:ZMod s)
  have base : s∣b+1 := by
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr supply
    rw [ex] at zero
    push_cast at zero
    rw [frob] at zero
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast
    simpa only [add_comm] using zero
  have nb : ¬s∣b := fun hb => hs.not_dvd_one ((Nat.dvd_add_right hb).mp base)
  have lift := padicValNat.pow_add_pow (x:=b) (y:=1) so base nb (so.pow : Odd (s^t))
  rw [one_pow,padicValNat.prime_pow] at lift
  have positive := hs.factorization_pos_of_dvd (Nat.succ_ne_zero b) base
  rw [Nat.factorization_def _ hs] at positive
  change 0 < padicValNat s (b+1) at positive
  rw [Nat.factorization_def (1+p^e) hs,add_comm,ex,lift]
  change t < padicValNat s (b+1)+t
  omega

theorem avoids_exponent {q p e : ℕ} (hp : q.Prime) (odd : Odd q) (he : 0<e)
    (one : (1+p^e).factorization q=1) : ¬ q∣e := by
  have shift : q∣1+p^e := (hp.dvd_iff_one_le_factorization (by positivity)).mpr one.ge
  have low := exponent_charge hp odd he shift
  intro h
  have positive := hp.factorization_pos_of_dvd he.ne' h
  omega

theorem donor_unit {q p e : ℕ} (hp : q.Prime) (odd : Odd q) (he : 0<e)
    (d : q∣1+p^e) (nd : ¬ q^2∣1+p^e) : (1+p^e).factorization q=1 ∧ ¬q∣e := by
  have pos := hp.factorization_pos_of_dvd (by positivity : 1+p^e≠0) d
  have upper : ¬2≤(1+p^e).factorization q :=
    fun h => nd ((hp.pow_dvd_iff_le_factorization (by positivity)).mpr h)
  have one : (1+p^e).factorization q=1 := by omega
  exact ⟨one,avoids_exponent hp odd he one⟩

end PQCharge

/- Abundance and the forced square of 29 for the exact nine simple primes. -/

namespace PQAbundance
open Finset

theorem excess {α : Type*} (T : Finset α) (x : α → ℚ) (hx : ∀ i ∈ T, 0 ≤ x i) :
    (∏ i ∈ T, (1+x i))*(1-∑ i ∈ T, x i) ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    have hT : ∀ j ∈ T, 0 ≤ x j := fun j hj => hx j (mem_insert_of_mem hj)
    have hsum := sum_nonneg hT
    have hxi := hx i (mem_insert_self ..)
    have hp : 0 ≤ ∏ j ∈ T, (1+x j) := prod_nonneg fun j hj => by linarith [hT j hj]
    have step : (1+x i)*(1-(x i+∑ j ∈ T,x j)) ≤ 1-∑ j ∈ T,x j := by
      nlinarith only [mul_nonneg hxi hsum, sq_nonneg (x i)]
    rw [prod_insert hi,sum_insert hi]
    calc _ = (∏ j ∈ T,(1+x j))*((1+x i)*(1-(x i+∑ j ∈ T,x j))) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left step hp).trans (ih hT)

private theorem reciprocal_step (x : ℚ) (hx : 2≤x) :
    (x^2)⁻¹ + x⁻¹ ≤ (x-1)⁻¹ := by
  have hp : 0<x := by linarith
  have hq : 0<x-1 := by linarith
  field_simp
  nlinarith

theorem interval_square (k m : ℕ) (hk : 2≤k) :
    (∑ i ∈ range m, ((((k+i:ℕ):ℚ))^2)⁻¹) + ((k:ℚ)+m-1)⁻¹ ≤ ((k:ℚ)-1)⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    have kh : (2:ℚ) ≤ (k:ℚ)+m := by
      have c : (2:ℚ) ≤ k := by exact_mod_cast hk
      linarith [Nat.cast_nonneg (α:=ℚ) m]
    have st := reciprocal_step ((k:ℚ)+m) kh
    rw [sum_range_succ, Nat.cast_add,Nat.cast_succ, ←add_assoc,add_sub_cancel_right]
    linarith only [ih,st]

theorem square_tail (T : Finset ℕ) (k : ℕ) (hk : 2≤k)
    (low : ∀ p ∈ T, k≤p) : (∑ p ∈ T, ((p:ℚ)^2)⁻¹) ≤ ((k:ℚ)-1)⁻¹ := by
  let m := T.sup id+1
  let f := fun i : ℕ => k+i
  have sub : T ⊆ (range m).image f := by
    intro p hp
    have c := low p hp
    have d : p≤T.sup id := Finset.le_sup (f:=id) hp
    exact mem_image.mpr ⟨p-k,mem_range.mpr (by dsimp [m]; omega), by dsimp [f]; omega⟩
  have bound := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => ((p:ℚ)^2)⁻¹) sub
    (fun p _ _ => by positivity)
  rw [sum_image (by intro i _ j _ e; exact Nat.add_left_cancel e : Set.InjOn f (range m))] at bound
  apply bound.trans
  have aux := interval_square k m hk
  have non : 0 ≤ ((k:ℚ)+m-1)⁻¹ := by
    apply inv_nonneg.mpr
    have c : (2:ℚ)≤k := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α:=ℚ) m]
  dsimp only [f]
  linarith only [aux,non]

private theorem class_tail (T : Finset ℕ) (a : ℕ) (low : ∀ p ∈ T, 4096≤p)
    (same : ∀ p ∈ T, p%10=a) : (∑ p ∈ T, ((p:ℚ)^2)⁻¹) ≤ 1/40800 := by
  let f (p : ℕ) := p/10
  let U := T.image f
  have fi : Set.InjOn f (T : Set ℕ) := by
    intro p hp q hq e
    have pmod := same p hp
    have qmod := same q hq
    change p/10=q/10 at e
    omega
  have loU : ∀ i ∈ U, 409 ≤ i := by
    rintro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    have := low p hp
    dsimp [f]
    omega
  have pt (p) (hp : p∈T) : ((p:ℚ)^2)⁻¹ ≤ (1/100)*((f p:ℚ)^2)⁻¹ := by
    have lc := low p hp
    have a : 10*(f p)≤p := Nat.mul_div_le p 10
    have b : 0<f p := by dsimp [f]; omega
    have r : (10:ℚ)*(f p) ≤ p := by exact_mod_cast a
    have br : (0:ℚ)<f p := by exact_mod_cast b
    calc
      _ ≤ ((10*(f p:ℚ))^2)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) r 2)
      _ = _ := by rw [mul_pow,mul_inv_rev]; ring
  calc
    _ ≤ ∑ p∈T, (1/100:ℚ)*((f p:ℚ)^2)⁻¹ := sum_le_sum pt
    _ = (1/100:ℚ)*(∑ i∈U,((i:ℚ)^2)⁻¹) := by
      dsimp only [U]
      rw [sum_image fi,mul_sum]
    _ ≤ (1/100:ℚ)*((409:ℚ)-1)⁻¹ :=
      mul_le_mul_of_nonneg_left (square_tail U 409 (by decide) loU) (by norm_num)
    _ = _ := by norm_num

theorem sifted_tail (T : Finset ℕ) (v : ℕ → ℚ) (low : ∀ p ∈ T, 4096≤p)
    (square : ∀ p ∈ T, v p ≤ ((p:ℚ)^2)⁻¹)
    (cube : ∀ p ∈ T, p%10≠1 → p%10≠9 → v p ≤ ((p:ℚ)^3)⁻¹) :
    (∑ p∈T, v p) ≤ 2/40800 + 1/(4096*4095) := by
  let A (p : ℕ) := ((p:ℚ)^2)⁻¹
  let B (p : ℕ) := ((p:ℚ)^3)⁻¹
  have upper (p) (hp : p∈T) :
      v p ≤ (if p%10=1 then A p else 0)+(if p%10=9 then A p else 0)+B p := by
    have sq := square p hp
    have az : 0≤A p := by dsimp [A]; positivity
    have bz : 0≤B p := by dsimp [B]; positivity
    change v p ≤ A p at sq
    split_ifs with h h' h' <;> first | linarith only [sq,az,bz] | simpa using cube p hp h h'
  have ap (a : ℕ) : (∑ p∈T, if p%10=a then A p else 0) ≤ 1/40800 := by
    rw [←sum_filter]
    exact class_tail _ a (fun p hp => low p (mem_filter.mp hp).1) (fun p hp => (mem_filter.mp hp).2)
  have cubic : (∑ p∈T,B p) ≤ 1/(4096*4095) := by
    calc
      _ ≤ ∑ p∈T, (1/4096:ℚ)*A p := by
        refine sum_le_sum fun p hp => ?_
        have l : (4096:ℚ)≤p := by exact_mod_cast low p hp
        have anti := inv_anti₀ (by norm_num : (0:ℚ)<4096) l
        change ((p:ℚ)^3)⁻¹ ≤ (1/4096)*((p:ℚ)^2)⁻¹
        rw [pow_succ,mul_inv_rev]
        exact mul_le_mul_of_nonneg_right (by simpa using anti) (by positivity)
      _ = _ := (mul_sum ..).symm
      _ ≤ (1/4096:ℚ)*((4096:ℚ)-1)⁻¹ :=
        mul_le_mul_of_nonneg_left (square_tail _ 4096 (by decide) low) (by norm_num)
      _ = _ := by norm_num
  have total := sum_le_sum upper
  rw [sum_add_distrib, sum_add_distrib] at total
  linarith only [total,ap 1,ap 9,cubic]

end PQAbundance

namespace PQAbundance
open Finset


private theorem join (f : ℕ → ℕ) (k a b u v : ℕ)
    (l : (∑ i ∈ range a, f (k+i))=u)
    (r : (∑ i ∈ range b, f ((k+a)+i))=v) :
    (∑ i ∈ range (a+b), f (k+i))=u+v := by
  rw [sum_range_add,l,←r]
  simp only [Nat.add_assoc]

private theorem piece_128_0 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (0+i)) = 1899532158 := by
  decide +kernel

private theorem piece_128_128 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (128+i)) = 407264933 := by
  decide +kernel

private theorem piece_128_256 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (256+i)) = 82971292 := by
  decide +kernel

private theorem piece_128_384 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (384+i)) = 66850127 := by
  decide +kernel

private theorem piece_128_512 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (512+i)) = 23986060 := by
  decide +kernel

private theorem piece_128_640 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (640+i)) = 20439711 := by
  decide +kernel

private theorem piece_128_768 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (768+i)) = 13175019 := by
  decide +kernel

private theorem piece_128_896 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (896+i)) = 11990686 := by
  decide +kernel

private theorem piece_128_1024 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1024+i)) = 8644844 := by
  decide +kernel

private theorem piece_128_1152 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1152+i)) = 6676755 := by
  decide +kernel

private theorem piece_128_1280 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1280+i)) = 5053076 := by
  decide +kernel

private theorem piece_128_1408 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1408+i)) = 5103345 := by
  decide +kernel

private theorem piece_128_1536 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1536+i)) = 3571202 := by
  decide +kernel

private theorem piece_128_1664 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1664+i)) = 3698811 := by
  decide +kernel

private theorem piece_128_1792 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1792+i)) = 3198241 := by
  decide +kernel

private theorem piece_128_1920 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1920+i)) = 2536619 := by
  decide +kernel

private theorem piece_128_2048 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2048+i)) = 2255230 := by
  decide +kernel

private theorem piece_128_2176 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2176+i)) = 1992176 := by
  decide +kernel

private theorem piece_128_2304 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2304+i)) = 1967833 := by
  decide +kernel

private theorem piece_128_2432 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2432+i)) = 1760433 := by
  decide +kernel

private theorem piece_128_2560 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2560+i)) = 1024168 := by
  decide +kernel

private theorem piece_128_2688 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2688+i)) = 1860790 := by
  decide +kernel

private theorem piece_128_2816 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2816+i)) = 1081148 := by
  decide +kernel

private theorem piece_128_2944 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2944+i)) = 1097816 := by
  decide +kernel

private theorem piece_128_3072 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3072+i)) = 1220496 := by
  decide +kernel

private theorem piece_128_3200 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3200+i)) = 941718 := by
  decide +kernel

private theorem piece_128_3328 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3328+i)) = 876386 := by
  decide +kernel

private theorem piece_128_3456 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3456+i)) = 1127258 := by
  decide +kernel

private theorem piece_128_3584 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3584+i)) = 674026 := by
  decide +kernel

private theorem piece_128_3712 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3712+i)) = 634037 := by
  decide +kernel

private theorem piece_128_3840 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3840+i)) = 656451 := by
  decide +kernel

private theorem piece_128_3968 : (∑ i ∈ range 128, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3968+i)) = 613215 := by
  decide +kernel

private theorem piece_256_0 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (0+i)) = 2306797091 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 0 128 128 1899532158 407264933 piece_128_0 piece_128_128

private theorem piece_256_256 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (256+i)) = 149821419 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 256 128 128 82971292 66850127 piece_128_256 piece_128_384

private theorem piece_256_512 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (512+i)) = 44425771 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 512 128 128 23986060 20439711 piece_128_512 piece_128_640

private theorem piece_256_768 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (768+i)) = 25165705 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 768 128 128 13175019 11990686 piece_128_768 piece_128_896

private theorem piece_256_1024 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1024+i)) = 15321599 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 1024 128 128 8644844 6676755 piece_128_1024 piece_128_1152

private theorem piece_256_1280 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1280+i)) = 10156421 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 1280 128 128 5053076 5103345 piece_128_1280 piece_128_1408

private theorem piece_256_1536 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1536+i)) = 7270013 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 1536 128 128 3571202 3698811 piece_128_1536 piece_128_1664

private theorem piece_256_1792 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1792+i)) = 5734860 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 1792 128 128 3198241 2536619 piece_128_1792 piece_128_1920

private theorem piece_256_2048 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2048+i)) = 4247406 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2048 128 128 2255230 1992176 piece_128_2048 piece_128_2176

private theorem piece_256_2304 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2304+i)) = 3728266 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2304 128 128 1967833 1760433 piece_128_2304 piece_128_2432

private theorem piece_256_2560 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2560+i)) = 2884958 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2560 128 128 1024168 1860790 piece_128_2560 piece_128_2688

private theorem piece_256_2816 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2816+i)) = 2178964 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2816 128 128 1081148 1097816 piece_128_2816 piece_128_2944

private theorem piece_256_3072 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3072+i)) = 2162214 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 3072 128 128 1220496 941718 piece_128_3072 piece_128_3200

private theorem piece_256_3328 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3328+i)) = 2003644 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 3328 128 128 876386 1127258 piece_128_3328 piece_128_3456

private theorem piece_256_3584 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3584+i)) = 1308063 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 3584 128 128 674026 634037 piece_128_3584 piece_128_3712

private theorem piece_256_3840 : (∑ i ∈ range 256, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3840+i)) = 1269666 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 3840 128 128 656451 613215 piece_128_3840 piece_128_3968

private theorem piece_512_0 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (0+i)) = 2456618510 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 0 256 256 2306797091 149821419 piece_256_0 piece_256_256

private theorem piece_512_512 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (512+i)) = 69591476 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 512 256 256 44425771 25165705 piece_256_512 piece_256_768

private theorem piece_512_1024 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1024+i)) = 25478020 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 1024 256 256 15321599 10156421 piece_256_1024 piece_256_1280

private theorem piece_512_1536 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1536+i)) = 13004873 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 1536 256 256 7270013 5734860 piece_256_1536 piece_256_1792

private theorem piece_512_2048 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2048+i)) = 7975672 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2048 256 256 4247406 3728266 piece_256_2048 piece_256_2304

private theorem piece_512_2560 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2560+i)) = 5063922 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2560 256 256 2884958 2178964 piece_256_2560 piece_256_2816

private theorem piece_512_3072 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3072+i)) = 4165858 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 3072 256 256 2162214 2003644 piece_256_3072 piece_256_3328

private theorem piece_512_3584 : (∑ i ∈ range 512, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3584+i)) = 2577729 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 3584 256 256 1308063 1269666 piece_256_3584 piece_256_3840

private theorem piece_1024_0 : (∑ i ∈ range 1024, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (0+i)) = 2526209986 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 0 512 512 2456618510 69591476 piece_512_0 piece_512_512

private theorem piece_1024_1024 : (∑ i ∈ range 1024, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (1024+i)) = 38482893 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 1024 512 512 25478020 13004873 piece_512_1024 piece_512_1536

private theorem piece_1024_2048 : (∑ i ∈ range 1024, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2048+i)) = 13039594 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2048 512 512 7975672 5063922 piece_512_2048 piece_512_2560

private theorem piece_1024_3072 : (∑ i ∈ range 1024, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (3072+i)) = 6743587 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 3072 512 512 4165858 2577729 piece_512_3072 piece_512_3584

private theorem piece_2048_0 : (∑ i ∈ range 2048, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (0+i)) = 2564692879 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 0 1024 1024 2526209986 38482893 piece_1024_0 piece_1024_1024

private theorem piece_2048_2048 : (∑ i ∈ range 2048, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (2048+i)) = 19783181 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 2048 1024 1024 13039594 6743587 piece_1024_2048 piece_1024_3072

private theorem piece_4096_0 : (∑ i ∈ range 4096, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) (0+i)) = 2584476060 := by
  exact join (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) 0 2048 2048 2564692879 19783181 piece_2048_0 piece_2048_2048

theorem head_bound : (∑ i ∈ range 4096, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) i) = 2584476060 := by
  simpa only [Nat.zero_add] using piece_4096_0

end PQAbundance

namespace PQAbundance
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.SimpleSupport
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1




private theorem wheel {p : ℕ} (h : p.Prime) (hp : 29≤p) : Nat.gcd p 223092870=1 := by
  apply h.coprime_iff_not_dvd.mpr
  intro hdiv
  have mem : p ∈ Nat.primeFactors 223092870 := (Nat.mem_primeFactors (n:=223092870)).mpr ⟨h,hdiv,by decide⟩
  have cert : Nat.primeFactors 223092870 = ({2,3,5,7,11,13,17,19,23} : Finset ℕ) := by decide +kernel
  rw [cert] at mem
  simp only [mem_insert,mem_singleton] at mem
  omega

private theorem rounded (d : ℕ) (hd : 0<d) :
    (d:ℚ)⁻¹ ≤ ((1000000000000/d+1:ℕ):ℚ)/1000000000000 := by
  have hmod := Nat.mod_lt 1000000000000 hd
  have hparts := Nat.mod_add_div 1000000000000 d
  have lb : 1000000000000 ≤ d*(1000000000000/d+1) := by
    rw [Nat.mul_add,Nat.mul_one]
    omega
  have dq : 0<(d:ℚ) := by exact_mod_cast hd
  apply (le_div_iff₀ (by norm_num : (0:ℚ)<1000000000000)).mpr
  rw [inv_mul_eq_div]
  apply (div_le_iff₀ dq).mpr
  exact_mod_cast (show 1000000000000 ≤ (1000000000000/d+1)*d by simpa [Nat.mul_comm] using lb)

theorem force_square_29 (head : (∑ p ∈ range 4096, (fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) p) = 2584476060)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : 24≤padicValNat 2 n)
    (h3 : n.factorization 3=5)
    (hs : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔ p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ)) :
    n.factorization 29=2 ∧ 421^2 ∣ n := by
  classical
  have h2 : 24≤n.factorization 2 := by simpa only [Nat.factorization_def _ Nat.prime_two] using ha
  have simple (p) (hp : p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ)) : n.factorization p=1 := ((hs p).mpr hp).2.2
  have core (p : ℕ) (hp : p∈({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ)) :
      0<n.factorization p ∧ (if p=2 then 24 else if p=3 then 5 else 1) ≤ n.factorization p := by
    by_cases h : p=2
    · subst p; simp; omega
    by_cases t : p=3
    · subst p; simp [h3]
    have hN : p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ) := by
      exact (mem_insert.mp ((mem_insert.mp hp).resolve_left h)).resolve_left t
    simp [h,t,simple p hN]
  have sub : ({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ) ⊆ n.primeFactors := fun p hp => Finsupp.mem_support_iff.mpr (core p hp).1.ne'
  let R := n.primeFactors \ ({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ)
  let A (p : ℕ) := ((p:ℚ)^n.factorization p)⁻¹
  have info (p) (hp : p∈R) : p.Prime ∧ 29≤p ∧ p≠31 ∧ p≠37 ∧ 2≤n.factorization p := by
    obtain ⟨pf,out⟩ := mem_sdiff.mp hp
    have pr := Nat.prime_of_mem_primeFactors pf
    have cert : ∀ a : Fin 29, a.val.Prime → a.val∈({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ) := by decide
    have lo : 29≤p := by
      by_contra! small
      exact out (cert ⟨p,small⟩ pr)
    have n31 : p≠31 := by rintro rfl; exact out (by decide)
    have n37 : p≠37 := by rintro rfl; exact out (by decide)
    have n1 : n.factorization p≠1 := by
      intro eqn
      have m := (hs p).mp ⟨pr,by omega,eqn⟩
      apply out
      exact (by decide : ({5,7,11,13,17,19,23,31,37} : Finset ℕ) ⊆ ({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ)) m
    have pos : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp pf
    exact ⟨pr,lo,n31,n37,by omega⟩
  have nonA (p : ℕ) : 0 ≤ A p := inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg p) _)
  have apos (p : ℕ) : 0 ≤ 1+A p := add_nonneg zero_le_one (nonA p)
  have coreprod : (∏ p ∈ ({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ), (1+A p)) ≤ (1+((2:ℚ)^24)⁻¹)*(1+((3:ℚ)^5)⁻¹)*
      (∏ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ), (1+(p:ℚ)⁻¹)) := by
    calc
      _ ≤ ∏ p ∈ ({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ), (1+((p:ℚ)^(if p=2 then 24 else if p=3 then 5 else 1))⁻¹) := by
        refine prod_le_prod (fun p _ => apos p) fun p hp => ?_
        exact ratio_exponent_le_explicit (Nat.prime_of_mem_primeFactors (sub hp)).one_le (core p hp).2
      _ = _ := by decide +kernel
  have total : (∏ p ∈ ({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ), (1+A p))*(∏ p ∈ R, (1+A p))=2 := by
    rw [mul_comm,prod_sdiff sub]
    exact ratio_product_explicit hn
  have special : n.factorization 29=2 := by
    by_contra h29
    have ecut (p) (hp : p∈R) :
        (if p=29 ∨ (p*p+1)%5=0 then 3 else 2) ≤ n.factorization p := by
      have i := info p hp
      split_ifs with b
      · rcases b with rfl | mod
        · omega
        have ns := blocked_square hn (simple 5 (by decide)) (simple 19 (by decide))
          (r:=p) (by omega) (show 5∣1+p^2 by
            simpa only [pow_two,Nat.add_comm 1] using Nat.dvd_of_mod_eq_zero mod)
        omega
      · exact i.2.2.2.2
    have upper_weight (p) (hp : p∈R) : A p ≤ ((fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) p:ℚ)/1000000000000 := by
      obtain ⟨pr,pl,p31,p37,_⟩ := info p hp
      let e := if p=29 ∨ (p*p+1)%5=0 then 3 else 2
      have compare : A p ≤ ((p:ℚ)^e)⁻¹ := by
        have h := ratio_exponent_le_explicit (n:=n) pr.one_le (ecut p hp)
        simpa only [add_le_add_iff_left] using h
      change _ ≤ ((ite _ _ 0:ℕ):ℚ)/1000000000000
      rw [if_pos ⟨pl,p31,p37,wheel pr pl⟩]
      apply compare.trans
      simpa only [Nat.cast_pow] using rounded (p^e) (Nat.pow_pos pr.pos)
    have low : (∑ p ∈ R.filter (·<4096), A p) ≤ 2584476060/1000000000000 := by
      calc
        _ ≤ ∑ p ∈ R.filter (·<4096), ((fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) p:ℚ)/1000000000000 :=
          sum_le_sum fun p hp => upper_weight p (mem_filter.mp hp).1
        _ ≤ ∑ p ∈ range 4096, ((fun p : ℕ => ite (29 ≤ p ∧ p≠31 ∧ p≠37 ∧ Nat.gcd p 223092870 = 1) (1000000000000 / (p ^ (ite (p=29 ∨ (p*p+1)%5=0) (3:ℕ) 2)) + 1) 0) p:ℚ)/1000000000000 :=
          sum_le_sum_of_subset_of_nonneg
            (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
            (fun p _ _ => div_nonneg (Nat.cast_nonneg _) (by norm_num))
        _ = _ := by
          rw [←sum_div,←Nat.cast_sum,head]
          norm_num
    have high : (∑ p ∈ R.filter (fun p => ¬p<4096), A p) ≤ (2/40800+1/(4096*4095)) := by
      apply sifted_tail _ A (fun p hp => Nat.le_of_not_gt (mem_filter.mp hp).2)
      · intro p hp
        have i := info p (mem_filter.mp hp).1
        have h := ratio_exponent_le_explicit (n:=n) i.1.one_le i.2.2.2.2
        simpa only [add_le_add_iff_left] using h
      · intro p hp m₁ m₉
        have pp := (info p (mem_filter.mp hp).1).1
        have lo : 4096≤p := Nat.le_of_not_gt (mem_filter.mp hp).2
        have pd : p%5≠0 := by
          intro eqn
          have t := (Nat.dvd_prime pp).mp (Nat.dvd_of_mod_eq_zero eqn)
          omega
        have odd := pp.eq_two_or_odd
        have hm : p%10 ≡ p [MOD 5] := (Nat.mod_modEq p 10).of_dvd (by decide)
        have hm2 : (p%10)%2=p%2 := (Nat.mod_modEq p 10).of_dvd (by decide : 2∣10)
        have hlo : p%10<10 := Nat.mod_lt p (by decide)
        have ht : ∀ b : Fin 10, b.val%2=1 → b.val%5≠0 → b.val≠1 → b.val≠9 →
            (b.val*b.val+1)%5=0 := by decide
        have hmv : (p%10)%5=p%5 := hm
        have nz : (p%10)%5 ≠ 0 := fun h => pd (hmv.symm.trans h)
        have v := ht ⟨p%10,hlo⟩ (by change (p%10)%2=1; omega) nz m₁ m₉
        have eqmod : ((p%10)*(p%10)+1)%5=(p*p+1)%5 := (hm.mul hm).add_right 1
        have z : (p*p+1)%5=0 := eqmod.symm.trans v
        have exp := ecut p (mem_filter.mp hp).1
        rw [if_pos (Or.inr z)] at exp
        simpa only [add_le_add_iff_left] using ratio_exponent_le_explicit (n:=n) pp.one_le exp
    have sum : (∑ p ∈ R, A p) ≤ 2584476060/1000000000000+(2/40800+1/(4096*4095)) := by
      rw [← Finset.sum_filter_add_sum_filter_not R (fun p => p<4096)]
      exact add_le_add low high
    have pos : 0≤∏ p ∈ ({2,3,5,7,11,13,17,19,23,31,37} : Finset ℕ),(1+A p) := prod_nonneg fun p _ => apos p
    have bound := mul_le_mul_of_nonneg_left (excess R A (fun p _ => nonA p)) pos
    have charge : 2*(1-∑p∈R,A p) ≤ (1+((2:ℚ)^24)⁻¹)*(1+((3:ℚ)^5)⁻¹)*
        (∏p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ), (1+(p:ℚ)⁻¹)) := by
      apply le_trans _ coreprod
      conv_lhs => rw [←total]
      simpa only [mul_assoc,mul_one] using bound
    have strict : (1+((2:ℚ)^24)⁻¹)*(1+((3:ℚ)^5)⁻¹)*(∏p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ),(1+(p:ℚ)⁻¹)) <
        2*(1-(2584476060/1000000000000+(2/40800+1/(4096*4095)))) := by decide +kernel
    linarith only [sum,charge,strict]
  refine ⟨special,?_⟩
  have prime421 : Nat.Prime 421 := by norm_num
  have c := component_charge hn (q:=421) (k:=1) prime421 (by decide) {29} (fun _ => 2)
    (by intro p hp; have eq := mem_singleton.mp hp; subst p; exact ⟨special,Nat.zero_lt_succ 1⟩)
    (by decide)
  have two : 2≤n.factorization 421 := by
    have no : n.factorization 421≠1 := fun e =>
      (by decide : 421∉({5,7,11,13,17,19,23,31,37} : Finset ℕ)) ((hs 421).mp ⟨prime421,by decide,e⟩)
    omega
  exact (prime421.pow_dvd_iff_le_factorization hn.2.ne').mpr two

end PQAbundance

/- Residues of the odd components and the possible sources of a square in their product. -/

namespace PQCharge
open Finset

/-- Once a subset has filled a receiving valuation, every other component misses that prime. -/
theorem saturated {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (q2 : q≠2)
    (T : Finset ℕ) (g : ℕ→ℕ) (members : T ⊆ n.primeFactors)
    (cert : ∀ p∈T,q^(g p)∣p^n.factorization p+1) (full : ∑p∈T,g p=n.factorization q)
    {r : ℕ} (hr : r∈n.primeFactors) (fresh : r∉T) : ¬q∣r^n.factorization r+1 := by
  intro hd
  let f (p : ℕ) := if p=r then 1 else g p
  have total := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2.odd_charge_le
    hn hq q2 (insert r T) (insert_subset hr members) f (by
      intro p hp
      rcases mem_insert.mp hp with h|h
      · subst p; simpa [f] using hd
      · have diff : p≠r := by rintro rfl; exact fresh h
        simpa [f,diff] using cert p h)
  have old : ∑p∈T,f p=∑p∈T,g p := sum_congr rfl fun p hp => by
    have diff : p≠r := by rintro rfl; exact fresh hp
    simp [f,diff]
  rw [sum_insert fresh,old,full] at total
  simp [f] at total

theorem three_closed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
        p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    {r : ℕ} (hr : r∈n.primeFactors) (large : 37<r) : ¬3∣r^n.factorization r+1 := by
  let T : Finset ℕ := {5,11,17,23}
  let g (p : ℕ) := if p=17 then 2 else 1
  have sub : T⊆({5,7,11,13,17,19,23,31,37}:Finset ℕ) := by decide
  have one (p) (hp : p∈T) : n.factorization p=1 := ((simple p).mpr (sub hp)).2.2
  apply saturated hn Nat.prime_three (by decide) T g
  · intro p hp
    exact Finsupp.mem_support_iff.mpr (show n.factorization p≠0 by rw [one p hp]; decide)
  · intro p hp
    rw [one p hp,pow_one]
    simp only [T,mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> decide
  · rw [h3]
    decide
  · exact hr
  · simp only [T,mem_insert,mem_singleton]
    omega

theorem odd_prime_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3=5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
        p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    {r : ℕ} (pr : r.Prime) (large : 37<r) (odd : n.factorization r%2=1) : r%3=1 := by
  have present : r∈n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization r≠0 by omega)
  have misses := three_closed hn h3 simple present large
  have nr : r%3≠0 := by
    intro hz
    have eq := (Nat.dvd_prime pr).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  by_contra! bad
  have step : 3∣r+1 := by omega
  exact misses (step.trans (by simpa only [one_pow] using (Nat.odd_iff.mpr odd).nat_add_dvd_pow_add_pow r 1))

private theorem one_or_two {q : ℕ} (hq : q.Prime) (T : Finset ℕ) (v : ℕ→ℕ)
    (vz : ∀ b∈T, v b≠0) (square : q^2∣∏b∈T,v b) :
    (∃ b∈T, q^2∣v b) ∨ ∃b∈T,∃c∈T,b<c ∧ q∣v b ∧ q∣v c := by
  classical
  by_cases full : ∃ b∈T,q^2∣v b
  · exact Or.inl full
  right
  let S := T.filter fun p => q∣v p
  have total := (hq.pow_dvd_iff_le_factorization (Finset.prod_ne_zero_iff.mpr vz)).mp square
  rw [Nat.factorization_prod_apply vz] at total
  have many : 1<S.card := by
    have bound : ∑p∈T,(v p).factorization q ≤ S.card := by
      calc
        _ ≤ ∑ p∈T,if q∣v p then 1 else 0 := by
          apply sum_le_sum
          intro p hp
          split_ifs with hd
          · have upper : ¬2 ≤ (v p).factorization q :=
              fun high => full ⟨p,hp,(hq.pow_dvd_iff_le_factorization (vz p hp)).mpr high⟩
            omega
          · exact (Nat.factorization_eq_zero_of_not_dvd hd).le
        _ = S.card := (Finset.card_filter ..).symm
    omega
  obtain ⟨b,hb,c,hc,ne⟩ := Finset.one_lt_card.mp many
  obtain ⟨bt,bd⟩ := Finset.mem_filter.mp hb
  obtain ⟨ct,cd⟩ := Finset.mem_filter.mp hc
  rcases lt_or_gt_of_ne ne with order|order
  · exact ⟨b,bt,c,ct,order,bd,cd⟩
  · exact ⟨c,ct,b,bt,order,cd,bd⟩

/-- Any square of the target prime in the odd shifts needs one full repeated supplier or
two distinct repeated suppliers. The known shifts at 3 and 29 have no such prime factor. -/
theorem target_donors {n q : ℕ} (h3 : n.factorization 3=5)
    (simple : ∀ p : ℕ, (p.Prime ∧ 5≤p ∧ n.factorization p=1) ↔
        p∈({5,7,11,13,17,19,23,31,37} : Finset ℕ))
    (h29 : n.factorization 29=2) (hq : q.Prime) (large : 37<q) (res : q%24=1)
    (square : q^2∣∏p∈n.primeFactors.erase 2,(1+p^n.factorization p)) :
    (∃ b, b.Prime ∧ 37<b ∧ b≠q ∧ 2≤n.factorization b ∧ q^2∣1+b^n.factorization b) ∨
    ∃ b c, b.Prime ∧ c.Prime ∧ 37<b ∧ b<c ∧ b≠q ∧ c≠q ∧
      2≤n.factorization b ∧ 2≤n.factorization c ∧ q∣1+b^n.factorization b ∧ q∣1+c^n.factorization c := by
  have eligible (b) (hb : b∈n.primeFactors.erase 2) (hd : q∣1+b^n.factorization b) :
      b.Prime ∧ 37<b ∧ b≠q ∧ 2≤n.factorization b := by
    obtain ⟨nottwo,present⟩ := mem_erase.mp hb
    have pr := Nat.prime_of_mem_primeFactors present
    have positive : n.factorization b≠0 := Finsupp.mem_support_iff.mp present
    have diff : b≠q := by
      rintro rfl
      have hpow := dvd_pow_self b (show n.factorization b≠0 from positive)
      exact hq.not_dvd_one ((Nat.dvd_add_left hpow).mp hd)
    have small (p : ℕ) (val : n.factorization b=p) (prod : 1+b^p=4*61 ∨ 1+b^p=2*421) : False := by
      rw [val] at hd
      rcases prod with h|h
      · rcases hq.dvd_mul.mp (h ▸ hd) with t|t
        · have := Nat.le_of_dvd (by decide : 0<4) t; omega
        · have e := (Nat.dvd_prime (by decide : Nat.Prime 61)).mp t
          omega
      · rcases hq.dvd_mul.mp (h ▸ hd) with t|t
        · have := Nat.le_of_dvd (by decide : 0<2) t; omega
        · have e := (Nat.dvd_prime (by norm_num : Nat.Prime 421)).mp t
          omega
    have no3 : b≠3 := by rintro rfl; exact small 5 h3 (by decide)
    have no29 : b≠29 := by rintro rfl; exact small 2 h29 (by decide)
    have min5 : 5≤b := by
      have := pr.two_le
      have nf : b≠4 := fun eqn => (by decide : ¬Nat.Prime 4) (eqn ▸ pr)
      omega
    have big : 37<b := by
      by_contra! sm
      have classify : ∀ k : Fin 38, (k:ℕ).Prime → 5≤(k:ℕ) → (k:ℕ)≠29 →
          (k:ℕ)∈({5,7,11,13,17,19,23,31,37}:Finset ℕ) := by decide
      have one := ((simple b).mpr (classify ⟨b,by omega⟩ pr min5 no29)).2.2
      rw [one,pow_one] at hd
      have := Nat.le_of_dvd (by omega : 0<1+b) hd
      omega
    have notone : n.factorization b≠1 := by
      intro eqn
      have member := (simple b).mp ⟨pr,min5,eqn⟩
      simp only [mem_insert,mem_singleton] at member
      omega
    exact ⟨pr,big,diff,by omega⟩
  rcases one_or_two hq (n.primeFactors.erase 2) (fun p => 1+p^n.factorization p)
      (fun _ _ => by positivity) square with ⟨b,hb,high⟩|⟨b,hb,c,hc,lt,bd,cd⟩
  · have low : q∣1+b^n.factorization b := (dvd_pow_self q (by decide : 2≠0)).trans high
    obtain ⟨pr,big,ne,repeated⟩ := eligible b hb low
    exact Or.inl ⟨b,pr,big,ne,repeated,high⟩
  · obtain ⟨bp,big,bq,br⟩ := eligible b hb bd
    obtain ⟨cp,_,cq,cr⟩ := eligible c hc cd
    exact Or.inr ⟨b,c,bp,cp,big,lt,bq,cq,br,cr,bd,cd⟩

end PQCharge

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1

/-- Bound the prime powers in the half-successor at a base-two Wieferich prime. -/
def H1 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n → 24 ≤ a → e 3 = 5 → 61^2 ∣ n → 4 ∣ a →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    e 29 = 2 → 421^2 ∣ n →
    ∀ q : ℕ, q.Prime → 37 < q → q % 24 = 1 → e q % 2 = 1 →
    (2^a+1).factorization q % 2 = 1 → ¬ q^2 ∣ a → q^2 ∣ 2^(q-1)-1 →
    ∀ r : ℕ, r.Prime → 37 < r → r < q → 2 ≤ e r → r ∣ (q+1)/2 →
      r ^ ((q+1)/2).factorization r ≤ L

/-- One repeated odd component supplies a full square at a non-Wieferich prime. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n → 24 ≤ a → e 3 = 5 → 61^2 ∣ n → 4 ∣ a →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    e 29 = 2 → 421^2 ∣ n →
    ∀ q : ℕ, q.Prime → 37 < q → q % 24 = 1 → e q % 2 = 1 →
    (2^a+1).factorization q = 1 → ¬ q ∣ a → ¬ q^2 ∣ 2^(q-1)-1 →
    (∃ b : ℕ, b.Prime ∧ 37 < b ∧ b ≠ q ∧ 2 ≤ e b ∧ q^2 ∣ 1+b^e b) →
    ∀ r : ℕ, r.Prime → 37 < r → r < q → 2 ≤ e r → r ∣ (q+1)/2 →
      r ^ ((q+1)/2).factorization r ≤ L

/-- Two distinct odd components supply a non-Wieferich prime without a square supplier. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n → 24 ≤ a → e 3 = 5 → 61^2 ∣ n → 4 ∣ a →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    e 29 = 2 → 421^2 ∣ n →
    ∀ q : ℕ, q.Prime → 37 < q → q % 24 = 1 → e q % 2 = 1 →
    (2^a+1).factorization q = 1 → ¬ q ∣ a → ¬ q^2 ∣ 2^(q-1)-1 →
    (¬ (∃ b : ℕ, b.Prime ∧ 37 < b ∧ b ≠ q ∧ 2 ≤ e b ∧ q^2 ∣ 1+b^e b)) →
    (∃ b c : ℕ, b.Prime ∧ c.Prime ∧ 37 < b ∧ b < c ∧ b ≠ q ∧ c ≠ q ∧
        2 ≤ e b ∧ 2 ≤ e c ∧ (1+b^e b).factorization q = 1 ∧ (1+c^e c).factorization q = 1 ∧
        ¬ q ∣ e b ∧ ¬ q ∣ e c) →
    ∀ r : ℕ, r.Prime → 37 < r → r < q → 2 ≤ e r → r ∣ (q+1)/2 →
      r ^ ((q+1)/2).factorization r ≤ L

/-- At a prime-square divisor of the binary exponent, a larger prime changes valuation parity. -/
def H4 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization
    Erdos1052.IsUnitaryPerfect n → 24 ≤ a → e 3 = 5 → 61^2 ∣ n → 4 ∣ a →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    e 29 = 2 → 421^2 ∣ n →
    ∀ q : ℕ, q.Prime → 37 < q → q % 24 = 1 → e q % 2 = 1 →
    (2^a+1).factorization q % 2 = 1 → q^2 ∣ a →
    (∃ s : ℕ, s.Prime ∧ q < s ∧ 8*q ∣ s-1 ∧ s%8 = 1 ∧ ¬ s ∣ 2^(a/q^2)+1 ∧
      (2^a+1).factorization s % 2 = 1 ∧ 2 ≤ e s ∧ e s % 2 = 0 ∧
      (∏ p ∈ n.primeFactors.erase 2, (1+p^e p)).factorization s % 2 = 1) →
    ∀ r : ℕ, r.Prime → 37 < r → r < q → 2 ≤ e r → r ∣ (q+1)/2 →
      r ^ ((q+1)/2).factorization r ≤ L

/-- A common maximum of the original eligible primes supplies the four cases. -/
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1 := by
  rintro ⟨L₁,h₁⟩ ⟨L₂,h₂⟩ ⟨L₃,h₃⟩ ⟨L₄,h₄⟩
  let L := max (max L₁ L₂) (max L₃ L₄)
  have l₁ : L₁ ≤ L := (le_max_left ..).trans (le_max_left ..)
  have l₂ : L₂ ≤ L := (le_max_right ..).trans (le_max_left ..)
  have l₃ : L₃ ≤ L := (le_max_left ..).trans (le_max_right ..)
  have l₄ : L₄ ≤ L := (le_max_right ..).trans (le_max_right ..)
  refine ⟨2*(29^2*11*13*17*23*31*37)*L.factorial, ?_⟩
  intro n hn ha h3 h61 h4 hs q hq hl qm qo os
  let a := padicValNat 2 n
  let M := ∏ p ∈ n.primeFactors.erase 2, (1+p^n.factorization p)
  have bal (r : ℕ) (_ : r.Prime) (lr : 37 < r) :
      (2^a+1).factorization r + M.factorization r = n.factorization r :=
    PQTerminal.binary_balance hn (by omega) (by omega)
  have three (r : ℕ) (rp : r.Prime) (lr : 37 < r) (ro : n.factorization r % 2 = 1) :
      r%3=1 := PQCharge.odd_prime_residue hn h3 hs rp lr ro
  obtain ⟨t,qt,ht,_,case_t⟩ := PQOrder.maximal_candidate (n:=n) (a:=a) (M:=M)
    (by dsimp [a]; omega) h4 bal three q ⟨hq,hl,qm,qo,os⟩
  obtain ⟨tp,lt37,tm,todd,ts⟩ := ht
  have bt : (2^a+1).factorization t % 2 = 1 := by have hb := bal t tp lt37; omega
  obtain ⟨h29,h421⟩ := PQAbundance.force_square_29 PQAbundance.head_bound hn ha h3 hs
  apply qt.trans (PQSuccessor.successor_bound hn h29 hs lt37 tm todd ?_)
  intro r rp rl rt re rd
  rcases case_t with terminal | ⟨lift,edge⟩
  · by_cases w : t^2 ∣ 2^(t-1)-1
    · exact (h₁ n hn ha h3 h61 h4 hs h29 h421 t tp lt37 tm todd bt terminal w
        r rp rl rt re rd).trans l₁
    obtain ⟨one,square⟩ := (PQTerminal.terminal_alternatives hn ha tp lt37 hs todd ts terminal).resolve_left w
    have tOdd := tp.odd_of_ne_two (by omega : t ≠ 2)
    have primeToExponent : ¬ t ∣ a := PQCharge.avoids_exponent (p:=2) tp tOdd
      (by dsimp [a]; omega) (by simpa only [add_comm 1] using one)
    by_cases heavy : ∃ b : ℕ, b.Prime ∧ 37 < b ∧ b ≠ t ∧ 2 ≤ n.factorization b ∧
        t^2 ∣ 1+b^n.factorization b
    · exact (h₂ n hn ha h3 h61 h4 hs h29 h421 t tp lt37 tm todd one primeToExponent w heavy
        r rp rl rt re rd).trans l₂
    obtain ⟨b,c,bp,cp,lb,bc,bne,cne,be,ce,bd,cd⟩ :=
      (PQCharge.target_donors h3 hs h29 tp lt37 tm square).resolve_left heavy
    have bu := PQCharge.donor_unit tp tOdd (by omega : 0 < n.factorization b) bd
      (fun sq => heavy ⟨b,bp,lb,bne,be,sq⟩)
    have cu := PQCharge.donor_unit tp tOdd (by omega : 0 < n.factorization c) cd
      (fun sq => heavy ⟨c,cp,by omega,cne,ce,sq⟩)
    exact (h₃ n hn ha h3 h61 h4 hs h29 h421 t tp lt37 tm todd one primeToExponent w heavy
      ⟨b,c,bp,cp,lb,bc,bne,cne,be,ce,bu.1,cu.1,bu.2,cu.2⟩ r rp rl rt re rd).trans l₃
  · exact (h₄ n hn ha h3 h61 h4 hs h29 h421 t tp lt37 tm todd bt lift edge r rp rl rt re rd).trans l₄

/-- All four bounds follow from the parent, with its original constant. -/
theorem residuals_of_parent (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1.H1) : H1 ∧ H2 ∧ H3 ∧ H4 := by
  obtain ⟨B,hB⟩ := h
  have lift (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (ha : 24 ≤ padicValNat 2 n)
      (h3 : n.factorization 3 = 5) (h61 : 61^2 ∣ n) (h4 : 4 ∣ padicValNat 2 n)
      (hs : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
        p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ))
      (q : ℕ) (hq : q.Prime) (hl : 37 < q) (qm : q%24=1) (qo : n.factorization q%2=1)
      (bin : (2^padicValNat 2 n+1).factorization q%2=1) (r : ℕ) :
      r^((q+1)/2).factorization r ≤ B := by
    have balance := PQTerminal.binary_balance hn (by omega) (q:=q) (by omega)
    have bound := hB n hn ha h3 h61 h4 hs q hq hl qm qo (by omega)
    exact (Nat.le_of_dvd (by omega : 0 < (q+1)/2) (Nat.ordProj_dvd ((q+1)/2) r)).trans (by omega)
  refine ⟨⟨B,?_⟩,⟨B,?_⟩,⟨B,?_⟩,⟨B,?_⟩⟩
  · intro n
    dsimp only
    intro hn ha h3 h61 h4 hs _ _ q hp hl hm ho hb _ _ r
    exact fun _ _ _ _ _ => lift n hn ha h3 h61 h4 hs q hp hl hm ho hb r
  · intro n
    dsimp only
    intro hn ha h3 h61 h4 hs _ _ q hp hl hm ho hb _ _ _ r
    exact fun _ _ _ _ _ => lift n hn ha h3 h61 h4 hs q hp hl hm ho (by omega) r
  · intro n
    dsimp only
    intro hn ha h3 h61 h4 hs _ _ q hp hl hm ho hb _ _ _ _ r
    exact fun _ _ _ _ _ => lift n hn ha h3 h61 h4 hs q hp hl hm ho (by omega) r
  · intro n
    dsimp only
    intro hn ha h3 h61 h4 hs _ _ q hp hl hm ho hb _ _ r
    exact fun _ _ _ _ _ => lift n hn ha h3 h61 h4 hs q hp hl hm ho hb r

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H1_R1
