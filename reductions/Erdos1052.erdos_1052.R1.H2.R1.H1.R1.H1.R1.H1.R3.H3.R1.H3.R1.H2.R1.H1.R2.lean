import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Factorization.Basic

/-!
A marked successor-product ledger leaves an odd integer quotient W. Its large
prime divisors generate the entire support along strictly decreasing
prime-divisor paths through successors. The gap between 3W and the adjacent
power of two is odd, and a gap of three is impossible. The two remaining
integer problems both begin at binary level 93. At every larger gap, the binary
sum excludes squares of primes above three, common prime divisors along any
successor edge, and squares in the successors of its prime factors.
    
For a unit gap, every prime above three dividing W is coprime to the binary
exponent, by Fermat and lifting the exponent. A short list of explicit
successor paths also rules out every odd exponent divisible by 25, 27, 33,
35, 59, 65, 83, 85, or 91.
    
This is an independent inverse construction for jacklarmer's marked ledger
in #69061, building on MacChan1203, drdedge, and NonEstSpes. It complements
the forward fixed-prime-prefix route in #82823.
-/
namespace DyadicForest
open Finset
theorem reverse_reach {Q S : Finset ℕ} {edge : ℕ → ℕ → Prop}
    (root : S ⊆ Q) (closed : ∀ p ∈ Q, ∀ r, edge p r → r ∈ Q)
    (below : ∀ p r, edge p r → r < p)
    (origin : ∀ r ∈ Q, r ∈ S ∨ ∃ p ∈ Q, edge p r) (x : ℕ) :
    x ∈ Q ↔ ∃ z ∈ S, Relation.ReflTransGen edge z x := by
  classical
  constructor
  · intro hx
    let reached := fun t => ∃ z ∈ S, Relation.ReflTransGen edge z t
    change reached x
    by_contra missing
    let B := Q.filter fun t => ¬reached t
    have nonempty : B.Nonempty := ⟨x,mem_filter.mpr ⟨hx,missing⟩⟩
    let m := B.max' nonempty
    have inB : m ∈ B := max'_mem _ _
    obtain ⟨mQ,notm⟩ := mem_filter.mp inB
    rcases origin m mQ with ms | ⟨p,pQ,ep⟩
    · exact notm ⟨m,ms,.refl⟩
    · have notp : ¬reached p := by
        rintro ⟨z,zS,path⟩
        exact notm ⟨z,zS,path.tail ep⟩
      have bound : p ≤ m := le_max' _ _ (mem_filter.mpr ⟨pQ,notp⟩ : p ∈ B)
      exact (Nat.not_lt_of_ge bound) (below p m ep)
  · rintro ⟨z,zs,h⟩
    induction h with
    | refl => exact root zs
    | tail path step ih => exact closed _ ih _ step

theorem child_of_dvd {p r : ℕ} (pp : p.Prime) (hp : 3 < p) (pr : r.Prime) (hr : 3 < r)
    (hdiv : r ∣ p+1) : r < p := by
  have le := Nat.le_of_dvd (Nat.succ_pos p) hdiv
  have rp : r ≠ p := by
    intro eq
    subst r
    have : p ∣ 1 := by simpa using (Nat.dvd_sub hdiv (dvd_refl p))
    have := Nat.le_of_dvd (by decide : 0 < 1) this
    omega
  have rs : r ≠ p+1 := by
    rintro rfl
    have even : Even (p+1) := (pp.odd_of_ne_two (by omega)).add_one
    obtain ⟨a,ha⟩ := pr.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := even
    omega
  omega

theorem forest_from_ledger {Q : Finset ℕ} {k w : ℕ}
    (prime : ∀ q ∈ Q, q.Prime ∧ 3 < q) (wn : w ≠ 0)
    (eqn : w * (∏ p ∈ Q, (p+1)) = 2^k*81*(∏ p ∈ Q, p)) :
    ∀ x, x ∈ Q ↔ ∃ z ∈ w.primeFactors.filter (3 < ·),
      Relation.ReflTransGen (fun p r : ℕ => r.Prime ∧ 3 < r ∧ r < p ∧ r ∣ p+1) z x := by
  classical
  have back {r : ℕ} (pr : r.Prime) (hr : 3 < r)
      (h : r ∣ w * (∏ p ∈ Q, (p+1))) : r ∈ Q := by
    rw [eqn] at h
    have n2 : ¬ r ∣ 2^k := by
      intro hh
      have dd := pr.dvd_of_dvd_pow hh
      have := Nat.le_of_dvd (by decide : 0 < 2) dd
      omega
    have n3 : ¬ r ∣ 81 := by
      intro hh
      change r ∣ 3^4 at hh
      have dd := pr.dvd_of_dvd_pow hh
      have := Nat.le_of_dvd (by decide : 0 < 3) dd
      omega
    have inprod := (pr.dvd_mul.mp h).resolve_left (by
      intro bad
      exact (pr.dvd_mul.mp bad).elim n2 n3)
    obtain ⟨a,ha,dvd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff.mp pr) id).mp inprod
    exact ((Nat.prime_dvd_prime_iff_eq pr (prime a ha).1).mp dvd).symm ▸ ha
  apply reverse_reach
  · intro p hp
    obtain ⟨mem,large⟩ := mem_filter.mp hp
    obtain ⟨pp,div,_⟩ := Nat.mem_primeFactors.mp mem
    exact back pp large (div.trans (dvd_mul_right _ _))
  · intro p hp r hr
    obtain ⟨pr,large,_,rd⟩ := hr
    exact back pr large ((rd.trans (Finset.dvd_prod_of_mem (fun t : ℕ => t+1) hp)).trans
      (dvd_mul_left (∏ p ∈ Q,(p+1)) w))
  · intro p r h
    exact h.2.2.1
  · intro p hp
    obtain ⟨pp,big⟩ := prime p hp
    have dl := (Finset.dvd_prod_of_mem id hp).trans (dvd_mul_left (∏ q ∈ Q,q) (2^k*81))
    rw [← eqn] at dl
    rcases pp.dvd_mul.mp dl with dw | ds
    · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,dw,wn⟩,big⟩)
    · obtain ⟨q,hq,dq⟩ := (Prime.dvd_finsetProd_iff (S:=Q) (Nat.prime_iff.mp pp) (fun t : ℕ => t+1)).mp ds
      exact Or.inr ⟨q,hq,pp,big,child_of_dvd (prime q hq).1 (prime q hq).2 pp big dq,dq⟩

theorem normalize {d N A B : ℕ} (hA : Odd A) (hd : Odd d)
    (ledger : d*B ∣ 2^N*81*A) :
    ∃ w : ℕ, Odd w ∧ d ∣ w ∧ w * B = 2^(B.factorization 2)*81*A := by
  have ac : ordCompl[2] A = A :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd A Nat.prime_two).mpr (Or.inr (by obtain ⟨u,hu⟩ := hA; omega))
  have dc : ordCompl[2] d = d :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd d Nat.prime_two).mpr (Or.inr (by obtain ⟨u,hu⟩ := hd; omega))
  have div := Nat.ordCompl_dvd_ordCompl_of_dvd ledger 2
  rw [Nat.ordCompl_mul,dc,Nat.ordCompl_mul,Nat.ordCompl_mul,
      Nat.ordCompl_self_pow Nat.prime_two,one_mul,ac] at div
  have h81 : ordCompl[2] 81 = 81 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd 81 Nat.prime_two).mpr (Or.inr (by decide))
  rw [h81] at div
  obtain ⟨v,hv⟩ := div
  have direct : 81*A = (d*v)*ordCompl[2] B := by rw [hv]; ring
  have wa : Odd (d*v) := by
    have odd_left : Odd (81*A) := (by decide : Odd 81).mul hA
    rw [direct,Nat.odd_mul] at odd_left
    exact odd_left.1
  refine ⟨d*v,wa,dvd_mul_right d v,?_⟩
  calc (d*v)*B = (d*v)*(2^(B.factorization 2)*ordCompl[2] B) := by
         rw [Nat.ordProj_mul_ordCompl_eq_self]
       _ = 2^(B.factorization 2)* (81*A) := by rw [direct]; ring
       _ = _ := by ring
end DyadicForest

namespace DyadicForest
open Finset

theorem integral_window {k w A B : ℕ} (Apos : 0 < A) (wpos : 0 < w)
    (balance : w * B = 2^k*81*A)
    (lower : (243/128:ℚ)*((2^90:ℚ)/(2^90+1)) ≤ (B:ℚ)/A)
    (upper : (B:ℚ)/A < 243/128) :
    2^(k+7) < 3*w ∧ 2^90*(3*w-2^(k+7)) ≤ 2^(k+7) := by
  have ra : (0:ℚ) < A := by exact_mod_cast Apos
  have rwpos : (0:ℚ) < w := by exact_mod_cast wpos
  have rb : (w:ℚ)*B = (2:ℚ)^k*81*A := by exact_mod_cast balance
  have rat : (B:ℚ)/A = (2:ℚ)^k*81/w := by
    field_simp
    linarith
  rw [rat] at lower upper
  have up := (div_lt_iff₀ rwpos).mp upper
  have lo := (le_div_iff₀ rwpos).mp lower
  have lt : 2^k*128 < 3*w := by
    exact_mod_cast (show (2:ℚ)^k*128 < 3*w by linarith)
  have le : 2^90*(3*w) ≤ (2^90+1)*(2^k*128) := by
    exact_mod_cast (show (2:ℚ)^90*(3*w) ≤ ((2:ℚ)^90+1)*((2:ℚ)^k*128) by linarith)
  rw [pow_add]
  change 2^k*128 < 3*w ∧ 2^90*(3*w-2^k*128) ≤ 2^k*128
  constructor
  · exact lt
  · have split := Nat.sub_add_cancel lt.le
    omega

theorem eliminate_rational_product {Q : Finset ℕ} :
    (∏ p ∈ Q, (((p:ℚ)+1)/p)) = ((∏ p ∈ Q,(p+1):ℕ):ℚ)/(∏ p ∈ Q,p:ℕ) := by
  push_cast
  rw [Finset.prod_div_distrib]

theorem parity_gap {k w : ℕ} (ow : Odd w) (lt : 2^(k+7) < 3*w) :
    Odd (3*w-2^(k+7)) := by
  obtain ⟨a,ha⟩ := ow
  have power : 2^(k+7) = 2*(2^(k+6)) := by rw [show k+7=k+6+1 by omega,pow_succ]; ring
  rw [power] at lt ⊢
  exact Nat.odd_iff.mpr (by omega)

end DyadicForest

namespace DyadicForest
open Finset
/-- Away from 2 and 3 a supplier is available only once.
The product valuation calculation is also used in jacklarmer's PR 81962. -/
theorem square_test {Q : Finset ℕ} {r k w : ℕ}
    (qp : ∀ p ∈ Q, p.Prime) (pr : r.Prime) (large : 3 < r)
    (eqn : w*(∏ p ∈ Q,(p+1)) = 2^k*81*(∏ p ∈ Q,p)) :
    ¬r^2 ∣ w*(∏ p ∈ Q,(p+1)) := by
  classical
  rw [eqn]
  have nz : 0 < ∏ p ∈ Q,p := prod_pos fun p hp => (qp p hp).pos
  have count : (∏ p ∈ Q,p).factorization r = if r ∈ Q then 1 else 0 := by
    rw [Nat.factorization_prod_apply (fun p hp => (qp p hp).ne_zero)]
    calc
      _ = ∑ p ∈ Q,(if p=r then 1 else 0) := by
        apply sum_congr rfl
        intro p hp
        rw [(qp p hp).factorization,Finsupp.single_apply]
      _ = _ := by simp
  change ¬r^2 ∣ 2^k*3^4*(∏ p ∈ Q,p)
  intro h
  have v := (pr.pow_dvd_iff_le_factorization (show 2^k*3^4*(∏ p ∈ Q,p) ≠ 0 by positivity)).mp h
  rw [Nat.factorization_mul (by positivity) nz.ne',Finsupp.add_apply,
      Nat.factorization_mul (by positivity) (by decide),Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
      Finsupp.single_apply,Finsupp.single_apply,count] at v
  split_ifs at v <;> omega

theorem no_bad_successor {Q : Finset ℕ} {q r k w : ℕ} (qp : ∀ p ∈ Q,p.Prime)
    (hq : q ∈ Q) (pr : r.Prime) (large : 3 < r) (bad : r^2 ∣ q+1)
    (eqn : w*(∏ p ∈ Q,(p+1)) = 2^k*81*(∏ p ∈ Q,p)) : False := by
  exact square_test qp pr large eqn ((bad.trans (dvd_prod_of_mem (fun t : ℕ => t+1) hq)).trans
    (dvd_mul_left (∏ p ∈ Q,(p+1)) w))

theorem seed_divides {m a w : ℕ} (unit : 3*w = 2^m+1)
    (oddMult : ∃ j, Odd j ∧ m=a*j)
    {q : ℕ} (pr : q.Prime) (large : 3 < q) (localFactor : q ∣ 2^a+1) : q ∣ w := by
  obtain ⟨j,oj,rfl⟩ := oddMult
  have fac : 2^a+1 ∣ 2^(a*j)+1 := by
    simpa only [pow_mul,one_pow] using oj.nat_add_dvd_pow_add_pow (2^a) 1
  have div := localFactor.trans fac
  rw [← unit] at div
  exact (pr.dvd_mul.mp div).resolve_left (fun h => by have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)

end DyadicForest
namespace DyadicForest
/-- An odd prime dividing both the binary exponent and its successor supplies
two copies in the successor. This is Fermat's theorem followed by LTE. -/
theorem square_of_exponent {m p : ℕ} (pp : p.Prime) (three : 3 < p)
    (expdiv : p ∣ m) (succdiv : p ∣ 2^m+1) : p^2 ∣ 2^m+1 := by
  obtain ⟨t,eq⟩ := expdiv
  let _ : Fact p.Prime := ⟨pp⟩
  let x := 2^t
  have decomp : (2:ℕ)^m = x^p := by dsimp [x]; rw [eq,mul_comm,pow_mul]
  rw [decomp] at succdiv ⊢
  have castzero := (ZMod.natCast_eq_zero_iff (x^p+1) p).mpr succdiv
  push_cast at castzero
  rw [ZMod.pow_card] at castzero
  have div : p ∣ x+1 := (ZMod.natCast_eq_zero_iff (x+1) p).mp (by simpa only [Nat.cast_add,Nat.cast_one] using castzero)
  have nondiv : ¬p ∣ x := by
    intro bad
    have one : p ∣ 1 := by simpa using Nat.dvd_sub div bad
    have := Nat.le_of_dvd (by decide : 0 < 1) one
    omega
  have odd := pp.odd_of_ne_two (by omega)
  have lifting := padicValNat.pow_add_pow odd div nondiv odd
  rw [one_pow,padicValNat_self] at lifting
  have one := one_le_padicValNat_of_dvd (Nat.succ_ne_zero x) div
  have one' : 1 ≤ padicValNat p (x+1) := one
  apply (padicValNat_dvd_iff_le (show x^p+1 ≠ 0 by omega)).mpr
  rw [lifting]
  omega
end DyadicForest

namespace DyadicForest
open Finset
/-- Factor paths starting at small divisors of 2^a+1 rule out whole
families of odd exponents, even when the rest of W is arbitrarily large. -/
theorem period_sieve {Q : Finset ℕ} {k w m : ℕ}
    (prime : ∀ p ∈ Q,p.Prime ∧ 3 < p) (wn : w ≠ 0)
    (eqn : w*(∏ p ∈ Q,(p+1)) = 2^k*81*(∏ p ∈ Q,p)) (unit : 3*w = 2^m+1)
    (exclude : ∀ p ∈ Q,p ∉ ({23,137,547}:Finset ℕ)) (odd : Odd m) :
    ∀ a ∈ ({25,27,33,35,59,65,83,85,91}:Finset ℕ), ¬ a ∣ m := by
  intro a ha div
  have mult : ∃ j, Odd j ∧ m=a*j := by
    obtain ⟨j,h⟩ := div
    exact ⟨j,(Nat.odd_mul.mp (h ▸ odd)).2,h⟩
  have recover := forest_from_ledger prime wn eqn
  have seed {q : ℕ} (pq : q.Prime) (big : 3 < q) (dv : q ∣ w) : q ∈ Q :=
    (recover q).mpr ⟨q,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pq,dv,wn⟩,big⟩,.refl⟩
  have down {u v : ℕ} (uq : u ∈ Q) (pv : v.Prime) (big : 3<v) (less : v<u)
      (dv : v ∣ u+1) : v ∈ Q := by
    obtain ⟨z,zs,path⟩ := (recover u).mp uq
    exact (recover v).mpr ⟨z,zs,path.tail ⟨pv,big,less,dv⟩⟩
  have conflict {u p : ℕ} (uq : u ∈ Q) (pp : p.Prime) (big : 3<p)
      (dv : p ∣ w) (du : p ∣ u+1) : False := by
    have two := Nat.mul_dvd_mul dv (du.trans (dvd_prod_of_mem (fun x : ℕ => x+1) uq))
    exact square_test (fun p h => (prime p h).1) pp big eqn (by simpa only [pow_two] using two)
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have base : 4051 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 4051 ∈ Q := seed (by norm_num) (by decide) base
    have child1 : 1013 ∈ Q := down root (by norm_num) (by decide) (by decide) (by decide)
    exact no_bad_successor (fun p h => (prime p h).1) child1 (r:=13) (by decide) (by decide) (by decide) eqn
  · have base : 87211 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 87211 ∈ Q := seed (by norm_num) (by decide) base
    have child1 : 21803 ∈ Q := down root (by norm_num) (by decide) (by decide) (by decide)
    have child2 : 23 ∈ Q := down child1 (by norm_num) (by decide) (by decide) (by decide)
    exact exclude 23 child2 (by decide)
  · have base : 20857 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 20857 ∈ Q := seed (by norm_num) (by decide) base
    have child1 : 10429 ∈ Q := down root (by norm_num) (by decide) (by decide) (by decide)
    have child2 : 149 ∈ Q := down child1 (by norm_num) (by decide) (by decide) (by decide)
    exact no_bad_successor (fun p h => (prime p h).1) child2 (r:=5) (by decide) (by decide) (by decide) eqn
  · have base : 43 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 43 ∈ Q := seed (by norm_num) (by decide) base
    have other : 11 ∣ w := seed_divides unit mult (by decide) (by decide) (by decide)
    exact conflict root (by decide) (by decide) other (by decide)
  · have base : 37171 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 37171 ∈ Q := seed (by norm_num) (by decide) base
    have child1 : 9293 ∈ Q := down root (by norm_num) (by decide) (by decide) (by decide)
    have child2 : 1549 ∈ Q := down child1 (by norm_num) (by decide) (by decide) (by decide)
    exact no_bad_successor (fun p h => (prime p h).1) child2 (r:=5) (by decide) (by decide) (by decide) eqn
  · have base : 131 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 131 ∈ Q := seed (by norm_num) (by decide) base
    have other : 11 ∣ w := seed_divides unit mult (by decide) (by decide) (by decide)
    exact conflict root (by decide) (by decide) other (by decide)
  · have base : 499 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 499 ∈ Q := seed (by norm_num) (by decide) base
    exact no_bad_successor (fun p h => (prime p h).1) root (r:=5) (by decide) (by decide) (by decide) eqn
  · have base : 43691 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 43691 ∈ Q := seed (by norm_num) (by decide) base
    have other : 11 ∣ w := seed_divides unit mult (by decide) (by decide) (by decide)
    exact conflict root (by decide) (by decide) other (by decide)
  · have base : 1210483 ∣ w := seed_divides unit mult (by norm_num) (by decide) (by decide)
    have root : 1210483 ∈ Q := seed (by norm_num) (by decide) base
    exact no_bad_successor (fun p h => (prime p h).1) root (r:=11) (by decide) (by decide) (by decide) eqn

theorem exponent_filter {Q : Finset ℕ} {k w m : ℕ}
    (prime : ∀ p ∈ Q,p.Prime ∧ 3 < p)
    (eqn : w*(∏ p ∈ Q,(p+1)) = 2^k*81*(∏ p ∈ Q,p)) (unit : 3*w=2^m+1) :
    ∀ p : ℕ, p.Prime → 3<p → p ∣ w → ¬p ∣ m := by
  intro p pp large dw dm
  have du : p ∣ 2^m+1 := by rw [← unit]; exact dw.trans (dvd_mul_left w 3)
  have sq := square_of_exponent pp large dm du
  rw [← unit] at sq
  have pc : p.Coprime 3 := pp.coprime_iff_not_dvd.mpr (fun h => by
    have := Nat.le_of_dvd (by decide : 0 < 3) h; omega)
  have cut : p^2 ∣ w := (pc.pow_left 2).dvd_of_dvd_mul_left sq
  exact square_test (fun p h => (prime p h).1) pp large eqn
    (cut.trans (dvd_mul_right w (∏ p ∈ Q,(p+1))))
end DyadicForest


namespace DyadicForest
open Finset
/-- Local obstructions that depend only on the binary sum. No enumeration of the recovered
support is needed. Two different roots cannot share a successor prime with the binary sum. -/
theorem gap_filter {Q : Finset ℕ} {k w n : ℕ}
    (primes : ∀ q ∈ Q, q.Prime ∧ 3 < q) (nz : w ≠ 0)
    (ledger : w*(∏ q ∈ Q,(q+1)) = 2^k*81*(∏ q ∈ Q,q)) (eq : n=3*w) :
    ∀ p : ℕ, p.Prime → 3<p → p ∣ n →
      ¬p^2 ∣ n ∧ ∀ r : ℕ, r.Prime → 3<r → r ∣ p+1 → ¬r ∣ n ∧ ¬r^2 ∣ p+1 := by
  have root {p : ℕ} (pp : p.Prime) (hp : 3<p) (dv : p ∣ n) : p ∣ w := by
    rw [eq] at dv
    exact (pp.dvd_mul.mp dv).resolve_left (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega)
  have qprime := fun q h => (primes q h).1
  intro p pp hp pn
  have pw := root pp hp pn
  have pm : p ∈ Q := (forest_from_ledger primes nz ledger p).mpr
    ⟨p,mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨pp,pw,nz⟩,hp⟩,.refl⟩
  constructor
  · intro sq
    have co : p.Coprime 3 := pp.coprime_iff_not_dvd.mpr (fun h => by
      have := Nat.le_of_dvd (by decide : 0 < 3) h
      omega)
    rw [eq] at sq
    have ww := (co.pow_left 2).dvd_of_dvd_mul_left sq
    exact square_test qprime pp hp ledger (ww.trans (dvd_mul_right w _))
  · intro r rr hr edge
    constructor
    · intro rn
      have two := Nat.mul_dvd_mul (root rr hr rn) (edge.trans (dvd_prod_of_mem (fun q : ℕ => q+1) pm))
      exact square_test qprime rr hr ledger (by simpa only [pow_two] using two)
    · exact fun sq => no_bad_successor qprime pm rr hr sq ledger
end DyadicForest

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2
open Finset DyadicForest

/-- A unit gap has an odd binary exponent and avoids nine divisibility classes.
Every prime factor of the quotient above three is coprime to that exponent. The support can be reconstructed from the quotient. -/
def H1 : Prop :=
  ∀ k w : ℕ, 93 ≤ k+7 → Odd (k+7) → 3*w=2^(k+7)+1 →
    (∀ a ∈ ({25,27,33,35,59,65,83,85,91}:Finset ℕ), ¬a ∣ k+7) →
    (∀ p : ℕ, p.Prime → 3<p → p ∣ w → ¬p ∣ k+7) →
    ∀ Q : Finset ℕ,
    (∀ x, x ∈ Q ↔ ∃ z ∈ w.primeFactors.filter (3 < ·),
      Relation.ReflTransGen (fun p r : ℕ => r.Prime ∧ 3 < r ∧ r < p ∧ r ∣ p+1) z x) →
    (∀ p ∈ Q, p ∉ ({23,137,547}:Finset ℕ)) →
    (∃ d ∈ Q, d ∣ w ∧ d%3=2 ∧ (d+1).factorization 3=1) →
    w*(∏ p ∈ Q,(p+1)) ≠ 2^k*81*(∏ p ∈ Q,p)

/-- All remaining gaps are positive odd integers at least five. -/
def H2 : Prop :=
  ∀ k w gap : ℕ, 93 ≤ k+7 → 5 ≤ gap → Odd gap →
    3*w=2^(k+7)+gap → 2^90*gap ≤ 2^(k+7) →
    (∀ p : ℕ, p.Prime → 3<p → p ∣ 2^(k+7)+gap →
       ¬p^2 ∣ 2^(k+7)+gap ∧ ∀ r : ℕ, r.Prime → 3<r → r ∣ p+1 →
         ¬r ∣ 2^(k+7)+gap ∧ ¬r^2 ∣ p+1) →
    ∀ Q : Finset ℕ,
    (∀ x, x ∈ Q ↔ ∃ z ∈ w.primeFactors.filter (3 < ·),
      Relation.ReflTransGen (fun p r : ℕ => r.Prime ∧ 3 < r ∧ r < p ∧ r ∣ p+1) z x) →
    (∀ p ∈ Q, p ∉ ({23,137,547}:Finset ℕ)) →
    (∃ d ∈ Q, d ∣ w ∧ d%3=2 ∧ (d+1).factorization 3=1) →
    w*(∏ p ∈ Q,(p+1)) ≠ 2^k*81*(∏ p ∈ Q,p)

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1.H1 := by
  classical
  intro unit larger Q d N allowed hd res charge ledger lower upper
  let A := ∏ p ∈ Q,p
  let B := ∏ p ∈ Q,(p+1)
  let k := B.factorization 2
  have pQ : ∀ q ∈ Q, q.Prime ∧ 3<q := fun q h => ⟨(allowed _ h).1,(allowed _ h).2.1⟩
  have ap : 0 < A := prod_pos fun q h => (pQ _ h).1.pos
  have odds (p) (hp : p∈Q) : Odd p := (pQ p hp).1.odd_of_ne_two (by have := (pQ p hp).2; omega)
  have oddA : Odd A := by
    have no : ¬ 2 ∣ A := by
      intro h
      obtain ⟨q,hq,dv⟩ := (Prime.dvd_finsetProd_iff (S:=Q) (Nat.prime_iff.mp Nat.prime_two) id).mp h
      change 2 ∣ q at dv
      obtain ⟨a,ha⟩ := odds q hq
      omega
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨w,ow,dw,eqn⟩ := normalize oddA (odds _ hd) ledger
  have wn : w ≠ 0 := by obtain ⟨a,ha⟩ := ow; omega
  have recov := forest_from_ledger pQ wn eqn
  have excl : ∀ p ∈ Q, p ∉ ({23,137,547}:Finset ℕ) := fun p h => (allowed p h).2.2
  have mark : ∃ d ∈ Q, d ∣ w ∧ d%3=2 ∧ (d+1).factorization 3=1 := ⟨d,hd,dw,res,charge⟩
  rw [eliminate_rational_product] at lower upper
  obtain ⟨lt,near⟩ := integral_window (k:=k) ap (Nat.pos_of_ne_zero wn) eqn lower upper
  let g := 3*w-2^(k+7)
  have ex : 3*w = 2^(k+7)+g := by dsimp [g]; omega
  have og : Odd g := parity_gap ow lt
  have gp : 0<g := by dsimp [g]; omega
  by_cases one : g=1
  · have ex1 : 3*w=2^(k+7)+1 := by simpa only [one] using ex
    have oddExp : Odd (k+7) := by
      by_contra h
      have even : Even (k+7) := Nat.not_odd_iff_even.mp h
      obtain ⟨a,ha⟩ := even
      have hm : 2^(k+7)%3=1 := by
        rw [show k+7=2*a by omega,pow_mul,Nat.pow_mod]
        norm_num
      omega
    have skip := period_sieve pQ wn eqn ex1 excl oddExp
    have hi : 93 ≤ k+7 := by
      by_contra! small
      have ew : (k+7)=91 := by
        have weak : 2^90 ≤ 2^(k+7) := by
          change 2^90*g ≤ 2^(k+7) at near
          simpa only [one,Nat.mul_one] using near
        have lowerExp : 90 ≤ k+7 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp weak
        obtain ⟨a,ha⟩ := oddExp
        omega
      exact skip 91 (by decide) (ew ▸ dvd_refl _)
    exact unit k w hi oddExp ex1 skip (exponent_filter pQ eqn ex1) Q recov excl mark eqn
  · have n3 : g ≠ 3 := by
      intro h
      have dv : 3 ∣ 2^(k+7) := by omega
      have := Nat.prime_three.dvd_of_dvd_pow dv
      norm_num at this
    have big : 5 ≤ g := by obtain ⟨a,ha⟩ := og; omega
    have hh : 2^92 < 2^(k+7) := by
      change 2^90*g ≤ 2^(k+7) at near
      omega
    have hi := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
    exact larger k w g (by omega) big og ex near (gap_filter pQ wn eqn ex.symm) Q recov excl mark eqn

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R3_H3_R1_H3_R1_H2_R1_H1_R2
