import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Separating the two shifted powers in the mixed base-five case

From the prime factors of 1 + 5 ^ e, follow prime divisors of p + 1, omitting
2 and 5 at every stage. This gives a finite set T determined by e. Cancelling
its simple primes in the unitary balance leaves the ratio 2 ^ j / 5 ^ h.
The complementary primes U satisfy an equation involving only a, j and h.
The prime 3 in T gives a strict lower bound of 4 / 3 for the first ratio.
Two distinct prime factors of e and their product give three roots above
5000. The resulting abundance and divisibility bounds yield h ≥ 7, and
the successors in U supply exactly h−1 factors of five with multiplicity.

The open estimates bound h from the five part, then count primes p in U
with 5 not dividing p + 1 at bounded h. Together these bound the full prime
count, to which the fixed-cardinality finiteness theorem applies.

Credit: @yuka30240. The unitary product balance and its prime-divisor
closure come from the merged ancestor reductions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1

open scoped BigOperators Classical

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

private theorem primeProduct_pos {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime) :
    0 < (S.prod id) := Finset.prod_pos fun p hp => (hs p hp).pos

private theorem product_le_successors (S : Finset ℕ) : (S.prod id) ≤ (S.prod Nat.succ) :=
  Finset.prod_le_prod' fun p _ => Nat.le_succ p

private theorem coprime_primeProduct {q : ℕ} {S : Finset ℕ} (hq : q.Prime)
    (hs : ∀ p ∈ S, p.Prime ∧ p ≠ q) : Nat.Coprime q (S.prod id) := by
  apply Nat.coprime_prod_right_iff.mpr
  intro p hp
  exact (hq.coprime_iff_not_dvd.mpr fun d =>
    (hs p hp).2 ((Nat.prime_dvd_prime_iff_eq hq (hs p hp).1).mp d).symm)

private theorem power_dvd_successors {q : ℕ} {S : Finset ℕ}
    (hd : ∀ p ∈ S, q ∣ p + 1) : q ^ S.card ∣ (S.prod Nat.succ) := by
  simpa [Nat.succ_eq_add_one] using
    (Finset.prod_dvd_prod_of_dvd (fun _ : ℕ => q) (fun p => p + 1) hd)

/-- The two strict bounds use the component at 3 and the contribution of the power of two. -/
private theorem ratio_bounds {a e j v h : ℕ} {T U : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hU : ∀ p ∈ U, p.Prime) (three : 3 ∈ T)
    (he : e = v + h)
    (left : (1 + 5 ^ e) * (T.prod Nat.succ) = 2 ^ j * 5 ^ v * (T.prod id))
    (right : (2 ^ a + 1) * 2 ^ j * (U.prod Nat.succ) = 2 ^ (a + 1) * 5 ^ h * (U.prod id)) :
    4 * 5 ^ h < 3 * 2 ^ j ∧ 2 ^ j < 2 * 5 ^ h := by
  have hTP := primeProduct_pos hT
  have hUP := primeProduct_pos hU
  have hfour : 4 * (T.prod id) ≤ 3 * (T.prod Nat.succ) := by
    have hp := Finset.mul_prod_erase T (fun p : ℕ => p) three
    have hs := Finset.mul_prod_erase T (fun p : ℕ => p + 1) three
    change 3 * ((T.erase 3).prod id) = (T.prod id) at hp
    change 4 * ((T.erase 3).prod Nat.succ) = (T.prod Nat.succ) at hs
    rw [← hp, ← hs]
    have h := product_le_successors (T.erase 3)
    omega
  have hsu : 0 < (T.prod Nat.succ) := lt_of_lt_of_le hTP (product_le_successors T)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a := 5 ^ v * (T.prod id))
    calc
      4 * 5 ^ h * (5 ^ v * (T.prod id)) = 5 ^ e * (4 * (T.prod id)) := by rw [he, pow_add]; ring
      _ ≤ 5 ^ e * (3 * (T.prod Nat.succ)) := Nat.mul_le_mul_left _ hfour
      _ < 3 * ((1 + 5 ^ e) * (T.prod Nat.succ)) := by nlinarith
      _ = 3 * 2 ^ j * (5 ^ v * (T.prod id)) := by rw [left]; ring
  · apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ a * (U.prod id))
    calc
      2 ^ j * (2 ^ a * (U.prod id)) = 2 ^ a * (2 ^ j * (U.prod id)) := by ring
      _ < (2 ^ a + 1) * (2 ^ j * (U.prod id)) :=
        Nat.mul_lt_mul_of_pos_right (by omega) (Nat.mul_pos (by positivity) hUP)
      _ ≤ (2 ^ a + 1) * 2 ^ j * (U.prod Nat.succ) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_left _ (product_le_successors U)
      _ = (2 * 5 ^ h) * (2 ^ a * (U.prod id)) := by rw [right, pow_succ]; ring

/-- Count the factors of two supplied outside D, retaining any sharper
divisibility already known for the successors in D. -/
private theorem dyadic_cost {T D : Finset ℕ} {e j v b : ℕ} (sub : D ⊆ T)
    (prime : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (known : 2 ^ b ∣ (D.prod Nat.succ))
    (balance : (1 + 5 ^ e) * (T.prod Nat.succ) = 2 ^ j * 5 ^ v * (T.prod id)) :
    (T \ D).card + b + 1 ≤ j := by
  have rest : 2 ^ (T \ D).card ∣ ((T \ D).prod Nat.succ) := by
    apply power_dvd_successors
    intro p hp
    have spec := prime p (Finset.mem_sdiff.mp hp).1
    exact even_iff_two_dvd.mp ((spec.1.odd_of_ne_two spec.2).add_one)
  have hs : ((T \ D).prod Nat.succ) * (D.prod Nat.succ) = (T.prod Nat.succ) :=
    Finset.prod_sdiff (f := fun p : ℕ => p + 1) sub
  have seedEven : 2 ∣ 1 + 5 ^ e := by
    simpa [add_comm] using even_iff_two_dvd.mp (((by decide : Odd (5 : ℕ)).pow (n := e)).add_one)
  have hd : 2 ^ ((T \ D).card + b + 1) ∣ 2 ^ j * (5 ^ v * (T.prod id)) := by
    rw [← mul_assoc, ← balance, ← hs, pow_succ, pow_add]
    simpa only [mul_comm] using mul_dvd_mul (mul_dvd_mul rest known) seedEven
  have cop2 := coprime_primeProduct Nat.prime_two prime
  have cop25 : Nat.Coprime 2 (5 ^ v) := (by decide : Nat.Coprime 2 5).pow_right _
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))).mp
    (((cop25.mul_right cop2).pow_left _).dvd_of_dvd_mul_right hd)

/-- Extract the pure powers which remain after cancellation of the ordinary primes of T. -/
private theorem cancel_five_part {a e : ℕ} {S T : Finset ℕ} (sub : T ⊆ S)
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (three : 3 ∈ T)
    (support : ∀ p ∈ S, p ∣ (1 + 5 ^ e) * (T.prod Nat.succ) ↔ p ∈ T)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * (S.prod Nat.succ) = 2 ^ (a + 1) * 5 ^ e * (S.prod id)) :
    ∃ j v h : ℕ, e = v + h ∧ T.card + 2 ≤ j ∧
      (1 + 5 ^ e) * (T.prod Nat.succ) = 2 ^ j * 5 ^ v * (T.prod id) ∧
      (2 ^ a + 1) * 2 ^ j * ((S \ T).prod Nat.succ) = 2 ^ (a + 1) * 5 ^ h * ((S \ T).prod id) := by
  let U := S \ T
  let L := (1 + 5 ^ e) * (T.prod Nat.succ)
  let P := (T.prod id)
  have hP : 0 < P := primeProduct_pos fun p hp => (prime p (sub hp)).1
  have hL : 0 < L := Nat.mul_pos (by positivity) (hP.trans_le (product_le_successors T))
  have pSplit : (U.prod id) * P = (S.prod id) :=
    Finset.prod_sdiff (f := fun p : ℕ => p) sub
  have sSplit : (U.prod Nat.succ) * (T.prod Nat.succ) = (S.prod Nat.succ) :=
    Finset.prod_sdiff (f := fun p : ℕ => p + 1) sub
  have pDiv : P ∣ L := Finset.prod_primes_dvd L (fun p hp => (prime p (sub hp)).1.prime)
    fun p hp => (support p (sub hp)).mpr hp
  have cop : Nat.Coprime L ((U.prod id)) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hp
    exact ((prime p hs).1.coprime_iff_not_dvd.mpr fun hd => ht ((support p hs).mp hd)).symm
  have whole : L * ((2 ^ a + 1) * (U.prod Nat.succ)) = (2 ^ (a + 1) * 5 ^ e * P) * (U.prod id) := by
    dsimp only [L]
    rw [← pSplit, ← sSplit] at balance
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using balance
  obtain ⟨b, hb⟩ := pDiv
  have hbpos : 0 < b := Nat.pos_of_ne_zero fun hz => hL.ne' (by simpa [hz] using hb)
  have bDiv : b ∣ 2 ^ (a + 1) * 5 ^ e := by
    apply Nat.dvd_of_mul_dvd_mul_left hP
    rw [← hb, Nat.mul_comm P]
    apply cop.dvd_of_dvd_mul_left
    exact Dvd.intro _ (whole.trans (Nat.mul_comm _ _))
  have shape := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_pow_mul_pow_of_odd_primes_eq
    (z := 5) hbpos.ne' (fun q hq hq2 hit => by
      rcases hq.dvd_mul.mp (hit.trans bDiv) with ht | hf
      · exact False.elim (hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow ht)))
      · exact (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (hq.dvd_of_dvd_pow hf))
  obtain ⟨j, v, hshape⟩ := shape
  have hv : v ≤ e := by
    apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (5 : ℕ))).mp
    have cop52 : Nat.Coprime (5 ^ v) (2 ^ (a + 1)) := ((by decide : Nat.Coprime 5 2).pow_left v).pow_right _
    exact cop52.dvd_of_dvd_mul_left ((dvd_mul_left (5 ^ v) (2 ^ j)).trans (hshape ▸ bDiv))
  let h := e-v
  have he : e = v + h := by dsimp [h]; omega
  have left : L = 2 ^ j * 5 ^ v * P := by rw [hb, hshape]; ac_rfl
  have hcard : T.card + 2 ≤ j := by
    have one : ({3} : Finset ℕ) ⊆ T := Finset.singleton_subset_iff.mpr three
    have cost := dyadic_cost one (fun p hp => prime p (sub hp))
      (b := 2) (by decide : 2 ^ 2 ∣ (({3} : Finset ℕ).prod Nat.succ)) left
    have size := Finset.card_le_card one
    rw [Finset.card_sdiff_of_subset one] at cost
    simp only [Finset.card_singleton] at cost size
    omega
  refine ⟨j, v, h, he, hcard, left, ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by positivity : 0 < (5:ℕ) ^ v) hP)
  rw [left, he, pow_add (5 : ℕ)] at whole
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using whole

/-- Every divisor d of e supplies a prime of exact order 2d in the five closure.
The cyclotomic evaluation uses the divisor factorization in Mathlib, also used
by @futurum-dev for primitive divisors and @jacklarmer for joint divisor counts. -/
theorem prime_of_divisor {e d : ℕ} (oddExp : Odd e) (hd : d ∣ e)
    (cop : Nat.Coprime e (1 + 5 ^ d)) :
    ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ 1 + 5 ^ e ∧ orderOf (5 : ZMod q) = 2 * d := by
  have he0 : e ≠ 0 := fun he => oddExp.not_two_dvd_nat (he ▸ dvd_zero _)
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero he0)
  let F := Polynomial.cyclotomic (2 * d) ℤ
  let w := (F.eval 5).natAbs
  have hw : 4 < w :=
    Polynomial.sub_one_lt_natAbs_cyclotomic_eval (n := 2 * d) (q := 5) (by omega) (by decide)
  have hdiv : w ∣ 1 + 5 ^ d := by
    have h := Polynomial.X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ
      (Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, show d < 2 * d by omega⟩)
    have hval := map_dvd (Polynomial.evalRingHom (5 : ℤ)) h
    simp only [map_mul, map_sub, map_pow, map_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_X] at hval
    have hfac : (5 : ℤ) ^ (2 * d)-1 = (5 ^ d-1) * (1 + 5 ^ d) := by rw [two_mul, pow_add]; ring
    have hn : (5 : ℤ) ^ d-1 ≠ 0 := by have := one_lt_pow₀ (by decide : 1 < (5 : ℤ)) hd0.ne'; omega
    rw [hfac] at hval
    have hit := (mul_dvd_mul_iff_left hn).mp hval
    have cast_sum : 1 + (5:ℤ) ^ d = ((1 + 5 ^ d : ℕ) : ℤ) := by push_cast; rfl
    rw [cast_sum] at hit
    exact Int.natAbs_dvd_natAbs.mpr hit
  have noFour : ¬ 4 ∣ w := by
    have hmod : (5 : ℕ) ^ d % 4 = 1 := by rw [Nat.pow_mod]; norm_num
    exact fun hit => by have := hit.trans hdiv; omega
  obtain ⟨q, hq, hq2, hqw⟩ : ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ∣ w := by
    by_cases evenW : 2 ∣ w
    · obtain ⟨k, hk⟩ := evenW
      obtain ⟨q, hq, hqk⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
      exact ⟨q, hq, fun eq => noFour (by subst q; omega), hk ▸ dvd_mul_of_dvd_right hqk _⟩
    · obtain ⟨q, hq, hqw⟩ := Nat.exists_prime_and_dvd (show w ≠ 1 by omega)
      exact ⟨q, hq, fun eq => evenW (eq ▸ hqw), hqw⟩
  have hqs := hqw.trans hdiv
  have hq5 : q ≠ 5 := by
    rintro rfl
    exact (by decide : ¬ 5 ∣ 1) ((Nat.dvd_add_left (dvd_pow_self 5 hd0.ne')).mp hqs)
  have lift : 1 + 5 ^ d ∣ 1 + 5 ^ e :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_odd hd (Nat.odd_iff.mp oddExp))
  refine ⟨q, hq, hq2, hq5, hqs.trans lift, ?_⟩
  have hchar : ¬ q ∣ 2 * d := by
    intro hit
    rcases hq.dvd_mul.mp hit with h2 | hqd
    · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
    · exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q, hq, hqd.trans hd, hqs⟩) cop
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero ((2 * d : ℕ) : ZMod q) := NeZero.of_not_dvd _ hchar
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.natCast_dvd.mpr hqw)
  have root : (Polynomial.cyclotomic (2 * d) (ZMod q)).IsRoot 5 := by
    unfold Polynomial.IsRoot
    simpa [F] using
      ((Polynomial.cyclotomic.eval_apply (5 : ℤ) (2 * d) (Int.castRingHom (ZMod q))).trans hz)
  exact (Polynomial.isRoot_cyclotomic_iff.mp root).eq_orderOf.symm

private theorem divisor_count {e : ℕ} {T : Finset ℕ} (oddExp : Odd e)
    (cop : ∀ d, d ∣ e → Nat.Coprime e (1 + 5 ^ d))
    (closure : ∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (T.prod Nat.succ)) : e.divisors.card ≤ T.card := by
  have sub : e.divisors ⊆ T.image (fun q => orderOf (5 : ZMod q) / 2) := by
    intro d hd
    have h := (Nat.mem_divisors.mp hd).1
    obtain ⟨q, qp, q2, q5, hit, ord⟩ := prime_of_divisor oddExp h (cop d h)
    have hq := (closure q).mpr ⟨qp, q2, q5, dvd_mul_of_dvd_left hit _⟩
    exact Finset.mem_image.mpr ⟨q, hq, by simp [ord]⟩
  exact (Finset.card_le_card sub).trans Finset.card_image_le

/-- Close the five seed under odd prime divisors of successors. The defining
divisibility condition for T and the left balance involve only the exponent
of five. The complementary product involves only the binary exponent and the
two exponents in the residual ratio. -/
private theorem split_balance {a e : ℕ} {S : Finset ℕ} (ha : 0 < a) (evenA : Even a)
    (oddExp : Odd e) (cop : ∀ d, d ∣ e → Nat.Coprime e (1 + 5 ^ d))
    (prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (five : 5 ∉ S)
    (balance : (2 ^ a + 1) * (1 + 5 ^ e) * (S.prod Nat.succ) = 2 ^ (a + 1) * 5 ^ e * (S.prod id)) :
    ∃ (T U : Finset ℕ) (j v h : ℕ), S = T ∪ U ∧
      (∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (T.prod Nat.succ)) ∧
      (∀ p ∈ T, p = 3 ∨ p % 3 = 1) ∧ e = v + h ∧
      (1 + 5 ^ e) * (T.prod Nat.succ) = 2 ^ j * 5 ^ v * (T.prod id) ∧
      T.card + 2 ≤ j ∧ e.divisors.card + 2 ≤ j ∧ 4 * 5 ^ h < 3 * 2 ^ j ∧ 2 ^ j < 2 * 5 ^ h ∧
      (∀ p ∈ U, p.Prime ∧ p % 3 = 1) ∧ a % 4 = 2 ∧ ¬ 5 ∣ a ∧
      (2 ^ a + 1) * 2 ^ j * (U.prod Nat.succ) = 2 ^ (a + 1) * 5 ^ h * (U.prod id) := by
  classical
  obtain ⟨child, binarySeed, _, _, _, _, fiveSeed, occupied⟩ := facts prime (hK5 e) balance
  have seed3 : 3 ∣ 1 + 5 ^ e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow 1 5)
  have closed3 := occupied 3 Nat.prime_three (by decide) (by decide) seed3
  have res (p : ℕ) (hp : p ∈ S) : p = 3 ∨ p % 3 = 1 := by
    by_cases hd : 3 ∣ p
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (prime p hp).1).mp hd).symm
    · have hn := closed3 p hp
      omega
  let edge (p q : ℕ) := q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ p + 1
  have reach_mem {p : ℕ} (path : Relation.TransGen edge (5 ^ e) p) : p ∈ S := by
    induction path with
    | @single q hit =>
      obtain ⟨qp, q2, q5, hd⟩ := hit
      exact fiveSeed q qp q2 (by simpa using q5) (by simpa [add_comm] using hd)
    | @tail p q _ hit ih =>
      obtain ⟨qp, q2, q5, hd⟩ := hit
      exact child q qp q2 (by simpa using q5) p ih hd
  let T := S.filter (Relation.TransGen edge (5 ^ e))
  let U := S \ T
  have sub : T ⊆ S := Finset.filter_subset _ _
  have mem (p : ℕ) : p ∈ T ↔ Relation.TransGen edge (5 ^ e) p :=
    ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨reach_mem h, h⟩⟩
  have closure (q : ℕ) : q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (T.prod Nat.succ) := by
    constructor
    · intro hq
      cases (mem q).mp hq with
      | single hit =>
        obtain ⟨qp, q2, q5, hd⟩ := hit
        exact ⟨qp, q2, q5, dvd_mul_of_dvd_left (by simpa [add_comm] using hd : q ∣ 1 + 5 ^ e) _⟩
      | @tail p _ path hit =>
        obtain ⟨qp, q2, q5, hd⟩ := hit
        have divisor := hd.trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) ((mem p).mpr path))
        exact ⟨qp, q2, q5, dvd_mul_of_dvd_right divisor _⟩
    · rintro ⟨qp, q2, q5, hit⟩
      apply (mem q).mpr
      rcases qp.dvd_mul.mp hit with root | successor
      · exact Relation.TransGen.single ⟨qp, q2, q5, by simpa [add_comm] using root⟩
      · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp successor
        exact ((mem p).mp hp).tail ⟨qp, q2, q5, hd⟩
  have three : 3 ∈ T := (closure 3).mpr
    ⟨Nat.prime_three, by decide, by decide, dvd_mul_of_dvd_left seed3 _⟩
  have support (p : ℕ) (hp : p ∈ S) : p ∣ (1 + 5 ^ e) * (T.prod Nat.succ) ↔ p ∈ T := by
    have spec := prime p hp
    exact ⟨fun hd => (closure p).mpr ⟨spec.1, spec.2, fun eq => five (eq ▸ hp), hd⟩,
      fun ht => ((closure p).mp ht).2.2.2⟩
  obtain ⟨j, v, h, he, hcard, left, right⟩ := cancel_five_part sub prime three support balance
  have hU (p : ℕ) (hp : p ∈ U) : p.Prime ∧ p % 3 = 1 := by
    obtain ⟨hs, ht⟩ := Finset.mem_sdiff.mp hp
    exact ⟨(prime p hs).1, (res p hs).resolve_left (fun eq => ht (eq ▸ three))⟩
  obtain ⟨lower, upper⟩ := ratio_bounds (fun p hp => (prime p (sub hp)).1)
    (fun p hp => (hU p hp).1) three he left right
  have source (q : ℕ) (hq : q.Prime) (q2 : q ≠ 2) (hit : q ∣ 2 ^ a + 1) (bad : q % 3 = 2) :
      q = 5 := by
    by_contra h5
    have hqS := binarySeed q hq q2 (by simpa using h5) hit
    rcases res q hqS with eq | good <;> omega
  have mod3 : (2 ^ a + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ := evenA
    rw [show a = 2 * k by omega, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨q, hq, hit, bad⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ mod3
  have fiveHit : 5 ∣ 2 ^ a + 1 := by
    have q2 : q ≠ 2 := by
      rintro rfl
      have hv := (Nat.dvd_add_right (dvd_pow_self 2 ha.ne')).mp hit
      norm_num at hv
    simpa [source q hq q2 hit bad] using hit
  have mod4 : a % 4 = 2 := by
    by_contra hn
    obtain ⟨k, hk⟩ := evenA
    have hd : 4 ∣ a := by omega
    obtain ⟨m, hm⟩ := hd
    have hm5 : (2:ℕ) ^ a % 5 = 1 := by rw [hm, pow_mul, Nat.pow_mod]; norm_num
    omega
  have no5 : ¬ 5 ∣ a := by
    intro hit5
    have hd := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul
      (z := 2) (e0 := 10) (e := a) (by omega)
    have bad41 : 41 ∣ 2 ^ a + 1 := by
      simpa only [add_comm 1] using (by decide : (41 : ℕ) ∣ 1 + 2 ^ 10).trans hd
    have := source 41 (by decide) (by decide) bad41 (by decide)
    omega
  refine ⟨T, U, j, v, h, (Finset.union_sdiff_of_subset sub).symm,
    closure, fun p hp => res p (sub hp), he, left, hcard, ?_, lower, upper,
    hU, mod4, no5, right⟩
  exact Nat.le_trans (Nat.add_le_add_right (divisor_count oddExp cop closure) 2) hcard

/-- Two distinct primes p and r in e give three distinct roots of orders
2p, 2r and 2pr. Each root is one modulo both 3 and its order. -/
private theorem three_large_roots {e : ℕ} {T : Finset ℕ}
    (closure : ∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (T.prod Nat.succ))
    (residues : ∀ p ∈ T, p = 3 ∨ p % 3 = 1)
    (mixed : 2 ≤ e.primeFactors.card) (oddExp : Odd e)
    (indices : ∀ p, p.Prime → p ∣ e → 853 ≤ p ∧ p % 6 = 1)
    (cop : ∀ d, d ∣ e → Nat.Coprime e (1 + 5 ^ d)) :
    ∃ L ⊆ T, L.card = 3 ∧ ∀ q ∈ L, 5000 ≤ q := by
  have largeRoot {d : ℕ} (hd : d ∣ e) (large : 853 ≤ d) :
      ∃ q ∈ T, 5000 ≤ q ∧ orderOf (5 : ZMod q) = 2 * d := by
    obtain ⟨q, qp, q2, q5, hit, ord⟩ := prime_of_divisor oddExp hd (cop d hd)
    have mem := (closure q).mpr ⟨qp, q2, q5, dvd_mul_of_dvd_left hit _⟩
    let : Fact q.Prime := ⟨qp⟩
    have nz : (5 : ZMod q) ≠ 0 := by
      intro hz
      have hf : q ∣ 5 := (ZMod.natCast_eq_zero_iff 5 q).mp (by simpa using hz)
      exact q5 ((Nat.prime_dvd_prime_iff_eq qp (by decide)).mp hf)
    have od : 2 * d ∣ q-1 := ord ▸ ZMod.orderOf_dvd_card_sub_one nz
    have pos : 0 < q-1 := by have := qp.one_lt; omega
    have small := Nat.le_of_dvd pos od
    have residue := (residues q mem).resolve_left (by omega)
    have cop3 : Nat.Coprime 3 (2 * d) := by
      apply Nat.prime_three.coprime_iff_not_dvd.mpr
      intro hit
      obtain h2 | h3 := Nat.prime_three.dvd_mul.mp hit
      · omega
      · have := (indices 3 Nat.prime_three (h3.trans hd)).1
        omega
    have := Nat.le_of_dvd pos (cop3.mul_dvd_of_dvd_of_dvd (show 3 ∣ q-1 by omega) od)
    exact ⟨q, mem, by omega, ord⟩
  obtain ⟨p, hp, r, hr, ne⟩ := Finset.one_lt_card.mp mixed
  obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨rp, rd, _⟩ := Nat.mem_primeFactors.mp hr
  have pl := (indices p pp pd).1
  have rl := (indices r rp rd).1
  have both := ((Nat.coprime_primes pp rp).mpr ne).mul_dvd_of_dvd_of_dvd pd rd
  have psmall : p < p * r := by nlinarith [Nat.mul_le_mul_left p (show 2 ≤ r by omega)]
  have rsmall : r < p * r := by nlinarith [Nat.mul_le_mul_right r (show 2 ≤ p by omega)]
  obtain ⟨x, hx, lx, ox⟩ := largeRoot pd pl
  obtain ⟨y, hy, ly, oy⟩ := largeRoot rd rl
  obtain ⟨z, hz, lz, oz⟩ := largeRoot both (by omega)
  have xy : x ≠ y := by rintro rfl; omega
  have xz : x ≠ z := by rintro rfl; omega
  have yz : y ≠ z := by rintro rfl; omega
  refine ⟨{x, y, z}, Finset.insert_subset hx
    (Finset.insert_subset hy (Finset.singleton_subset_iff.mpr hz)), by simp [xy, xz, yz], ?_⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl <;> assumption

private theorem ratio_at_least_one {p : ℕ} (hp : 0 < p) : 1 ≤ ((p : ℚ) + 1) / p := by
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  exact (le_div_iff₀ hp').mpr (by linarith)

private theorem ratio_antitone {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) :
    ((p : ℚ) + 1) / p ≤ ((m : ℚ) + 1) / m := by
  have hm' : 0 < (m : ℚ) := by exact_mod_cast hm
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hm.trans_le hmp
  have hmp' : (m : ℚ) ≤ p := by exact_mod_cast hmp
  apply (div_le_div_iff₀ hp' hm').mpr
  linarith

private theorem ratio_product_bound {T : Finset ℕ} {b k : ℕ} (hb : 0 < b)
    (hc : T.card ≤ k) (floor : ∀ p ∈ T, b ≤ p) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤ (((b : ℚ) + 1) / b) ^ k := by
  calc
    _ ≤ ∏ _p ∈ T, ((b : ℚ) + 1) / b := Finset.prod_le_prod
      (fun p hp => zero_le_one.trans (ratio_at_least_one (hb.trans_le (floor p hp))))
      (fun p hp => ratio_antitone hb (floor p hp))
    _ = _ ^ T.card := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (ratio_at_least_one hb) hc

private theorem five_ratio {e j v h : ℕ} {T : Finset ℕ} (primes : ∀ p ∈ T, p.Prime)
    (exponent : e = v + h) (balance : (1 + 5 ^ e) * (T.prod Nat.succ) = 2 ^ j * 5 ^ v * (T.prod id)) :
    (((5 : ℚ) ^ e + 1) / 5 ^ e) * (∏ p ∈ T, ((p : ℚ) + 1) / p) = (2 : ℚ) ^ j / 5 ^ h := by
  have hp := primeProduct_pos primes
  have hp' : ((T.prod id : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have prod_eq : (∏ p ∈ T, ((p : ℚ) + 1) / p) = ((T.prod Nat.succ : ℕ) : ℚ) / ((T.prod id : ℕ) : ℚ) := by
    simp [Nat.succ_eq_add_one, Finset.prod_div_distrib]
  have eqn : (1 + (5:ℚ) ^ e) * ((T.prod Nat.succ : ℕ) : ℚ) = 2 ^ j * 5 ^ v * ((T.prod id : ℕ) : ℚ) := by
    exact_mod_cast balance
  rw [prod_eq]
  field_simp
  rw [exponent, pow_add] at eqn ⊢
  linear_combination (5 : ℚ) ^ h * eqn

private theorem weight_with_three_large {T D L : Finset ℕ} {k : ℕ} (dt : D ⊆ T)
    (ld : L ⊆ T \ D) (lc : L.card = 3) (large : ∀ p ∈ L, 5000 ≤ p)
    (count : T.card ≤ D.card + 3 + k) (small : ∀ p ∈ T \ D, 19 ≤ p)
    (dpos : ∀ p ∈ D, 0 < p) :
    (∏ p ∈ T, ((p : ℚ) + 1) / p) ≤ (∏ p ∈ D, ((p : ℚ) + 1) / p) * (((5000 : ℚ) + 1) / 5000) ^ 3 * (((19 : ℚ) + 1) / 19) ^ k := by
  let weight (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
  let R := (T \ D) \ L
  have rc : R.card ≤ k := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset ld, Finset.card_sdiff_of_subset dt, lc]
    omega
  have rbound := ratio_product_bound (by decide : 0 < 19) rc
    (fun p hp => small p (Finset.mem_sdiff.mp hp).1)
  have lbound := ratio_product_bound (by decide : 0 < 5000) lc.le large
  have dnonneg : 0 ≤ ∏ p ∈ D, weight p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (ratio_at_least_one (dpos p hp))
  have rnonneg : 0 ≤ ∏ p ∈ R, weight p :=
    Finset.prod_nonneg fun p hp =>
      zero_le_one.trans (ratio_at_least_one (by have := small p (Finset.mem_sdiff.mp hp).1; omega))
  have eqT := Finset.prod_sdiff (f := weight) dt
  have eqR := Finset.prod_sdiff (f := weight) ld
  calc
    _ = (∏ p ∈ D, weight p) * (∏ p ∈ L, weight p) * (∏ p ∈ R, weight p) := by
      rw [← eqT, ← eqR]; dsimp [R]; ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left lbound dnonneg) rbound rnonneg
      (mul_nonneg dnonneg (pow_nonneg (zero_le_one.trans (ratio_at_least_one (by decide))) _))

/-- The mixed exponent leaves at least seven powers of five for the binary
part. For a smaller exponent the ratio window allows only 2 ^ 10 / 5 ^ 4.
Three large cyclotomic roots leave too little room in its two-adic budget. -/
theorem residual_ge_seven {e j v h : ℕ} {T : Finset ℕ}
    (closure : ∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (T.prod Nat.succ))
    (residues : ∀ p ∈ T, p = 3 ∨ p % 3 = 1) (exponent : e = v + h)
    (balance : (1 + 5 ^ e) * (T.prod Nat.succ) = 2 ^ j * 5 ^ v * (T.prod id))
    (cost : T.card + 2 ≤ j) (lower : 4 * 5 ^ h < 3 * 2 ^ j) (upper : 2 ^ j < 2 * 5 ^ h)
    (mixed : 2 ≤ e.primeFactors.card) (largeE : 6 ≤ e)
    (oddExp : Odd e) (indices : ∀ p, p.Prime → p ∣ e → 853 ≤ p ∧ p % 6 = 1)
    (cop : ∀ d, d ∣ e → Nat.Coprime e (1 + 5 ^ d)) : 7 ≤ h := by
  classical
  obtain ⟨L, subL, cardL, floorL⟩ := three_large_roots closure residues mixed oddExp indices cop
  have seed3 : 3 ∣ 1 + 5 ^ e := (by decide : (3 : ℕ) ∣ 1 + 5).trans
    (by simpa only [one_pow] using oddExp.nat_add_dvd_pow_add_pow 1 5)
  have three : 3 ∈ T := (closure 3).mpr
    ⟨Nat.prime_three, by decide, by decide, dvd_mul_of_dvd_left seed3 _⟩
  have threeOut : 3 ∉ L := fun hp => by have := floorL 3 hp; omega
  have six : 6 ≤ j := by
    have size := Finset.card_le_card (Finset.insert_subset three subL)
    rw [Finset.card_insert_of_notMem threeOut, cardL] at size
    omega
  by_contra! hsix
  have hj : j < 15 := by
    by_contra! hj
    have lo := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj
    have hi := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (show h ≤ 6 by omega)
    norm_num at lo hi
    omega
  have table : ∀ x : Fin 7, ∀ y : Fin 15, 6 ≤ y.val →
      4 * 5 ^ x.val < 3 * 2 ^ y.val → 2 ^ y.val < 2 * 5 ^ x.val → x.val = 4 ∧ y.val = 10 := by
    decide +kernel
  obtain ⟨rfl, rfl⟩ := table ⟨h, hsix⟩ ⟨j, hj⟩ six lower upper
  have tprime (p : ℕ) (hp : p ∈ T) := (closure p).mp hp
  let weight (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
  have wt : weight (5 ^ e) * (∏ p ∈ T, weight p) = (2 : ℚ) ^ 10 / 5 ^ 4 := by
    simpa [weight] using five_ratio (fun p hp => (tprime p hp).1) exponent balance
  have wtNonneg : 0 ≤ ∏ p ∈ T, weight p :=
    Finset.prod_nonneg fun p hp => zero_le_one.trans (ratio_at_least_one (tprime p hp).1.pos)
  have seedOne : 1 ≤ weight (5 ^ e) := ratio_at_least_one (by positivity)
  have seedCap : weight (5 ^ e) ≤ weight 15625 :=
    ratio_antitone (by decide) (Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) largeE)
  have no13 : 13 ∉ T := by
    intro hit
    have hit7 : 7 ∣ (T.prod Nat.succ) :=
      (by decide : (7 : ℕ) ∣ 13 + 1).trans (Finset.dvd_prod_of_mem (fun p : ℕ => p + 1) hit)
    have seven : 7 ∈ T := (closure 7).mpr
      ⟨by decide, by decide, by decide, dvd_mul_of_dvd_right hit7 _⟩
    have sub : ({3,7,13} : Finset ℕ) ⊆ T := Finset.insert_subset three
      (Finset.insert_subset seven (Finset.singleton_subset_iff.mpr hit))
    have leT : (∏ p ∈ ({3,7,13} : Finset ℕ), weight p) ≤ ∏ p ∈ T, weight p :=
      Finset.prod_le_prod_of_subset_of_one_le sub
        (fun p hp => zero_le_one.trans (ratio_at_least_one (tprime p (sub hp)).1.pos))
        (fun p hp _ => ratio_at_least_one (tprime p hp).1.pos)
    have ord := leT.trans ((le_mul_of_one_le_left wtNonneg seedOne).trans_eq wt)
    norm_num [Finset.prod_insert, weight] at ord
  have small (p : ℕ) (hp : p ∈ T) (n3 : p ≠ 3) (n7 : p ≠ 7) : 19 ≤ p := by
    have prime := (tprime p hp).1
    have res := (residues p hp).resolve_left n3
    have n13 : p ≠ 13 := fun eq => no13 (eq ▸ hp)
    by_contra! low
    have sieve : ∀ k : Fin 19, k.val.Prime → k.val % 3 = 1 →
        k.val ≠ 7 → k.val ≠ 13 → False := by decide
    exact sieve ⟨p, low⟩ prime res n7 n13
  have fails {D : Finset ℕ} {k : ℕ} (dt : D ⊆ T) (ld : L ⊆ T \ D)
      (count : T.card ≤ D.card + 3 + k) (floor : ∀ p ∈ T \ D, 19 ≤ p)
      (test : weight 15625 * ((∏ p ∈ D, weight p) * weight 5000 ^ 3 * weight 19 ^ k) < (2:ℚ) ^ 10 / 5 ^ 4) : False := by
    have upper := weight_with_three_large dt ld cardL floorL count floor
      (fun p hp => (tprime p (dt hp)).1.pos)
    have contra := (mul_le_mul seedCap upper wtNonneg
      (zero_le_one.trans (ratio_at_least_one (by decide)))).trans_lt test
    exact (lt_irrefl _) (wt ▸ contra)
  by_cases seven : 7 ∈ T
  · let D : Finset ℕ := {3,7}
    have dt : D ⊆ T := Finset.insert_subset three (Finset.singleton_subset_iff.mpr seven)
    have dc : D.card = 2 := by decide
    have cap := dyadic_cost dt (fun p hp => ⟨(tprime p hp).1, (tprime p hp).2.1⟩)
      (b := 5) (by decide : 2 ^ 5 ∣ (({3,7} : Finset ℕ).prod Nat.succ)) balance
    rw [Finset.card_sdiff_of_subset dt, dc] at cap
    refine fails (k := 1) dt ?_ ?_ ?_ ?_
    · intro p hp
      apply Finset.mem_sdiff.mpr
      have := floorL p hp
      exact ⟨subL hp, by simp only [D, Finset.mem_insert, Finset.mem_singleton]; omega⟩
    · omega
    · intro p hp
      obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp hp
      simp only [D, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact small p ht hn.1 hn.2
    · norm_num [D, Finset.prod_insert, weight]
  · have dt : ({3} : Finset ℕ) ⊆ T := Finset.singleton_subset_iff.mpr three
    refine fails (k := 4) dt ?_ ?_ ?_ ?_
    · intro p hp
      exact Finset.mem_sdiff.mpr ⟨subL hp, by have := floorL p hp; simp; omega⟩
    · simp only [Finset.card_singleton]; omega
    · intro p hp
      obtain ⟨ht, hn⟩ := Finset.mem_sdiff.mp hp
      exact small p ht (by simpa using hn) (fun eq => seven (eq ▸ ht))
    · norm_num [Finset.prod_insert, weight]

/-- Exactly one factor of five comes from the binary seed. All the others
in its part come from successors of complementary primes. -/
theorem binary_five_exponent {a j h : ℕ} {U : Finset ℕ} (primes : ∀ p ∈ U, p.Prime ∧ p % 3 = 1)
    (residue : a % 4 = 2) (noFive : ¬ 5 ∣ a)
    (balance : (2 ^ a + 1) * 2 ^ j * (U.prod Nat.succ) = 2 ^ (a + 1) * 5 ^ h * (U.prod id)) :
    1 + (U.prod Nat.succ).factorization 5 = h := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let k := a / 2
  have hk : a = 2 * k := by dsimp [k]; omega
  have hkOdd : Odd k := Nat.odd_iff.mpr (by dsimp [k]; omega)
  have unk : ¬ 5 ∣ k := fun hd => noFive (hk ▸ dvd_mul_of_dvd_right hd _)
  have seed : (2 ^ a + 1).factorization 5 = 1 := by
    have lift := padicValNat.pow_add_pow (p := 5) (x := 4) (y := 1) (by decide : Odd 5)
      (by decide) (by decide) hkOdd
    rw [one_pow, padicValNat.eq_zero_of_not_dvd unk, add_zero] at lift
    rw [Nat.factorization_def _ (by decide : Nat.Prime 5), hk, pow_mul]
    simpa using lift
  have copU : Nat.Coprime 5 ((U.prod id)) := by
    apply coprime_primeProduct (by decide)
    intro p hp
    have := (primes p hp).2
    exact ⟨(primes p hp).1, by omega⟩
  have oddU := primeProduct_pos (fun p hp => (primes p hp).1)
  have shifted := oddU.trans_le (product_le_successors U)
  have notInU := (Nat.prime_five.coprime_iff_not_dvd).mp copU
  have two (i : ℕ) : ((2:ℕ) ^ i).factorization 5 = 0 := Nat.factorization_eq_zero_of_not_dvd fun hd =>
    (by decide : ¬ 5 ∣ 2) (Nat.prime_five.dvd_of_dvd_pow hd)
  have eqn := congrArg (fun m : ℕ => m.factorization 5) balance
  change (((2 ^ a + 1) * 2 ^ j) * (U.prod Nat.succ)).factorization 5 =
    ((2 ^ (a + 1) * 5 ^ h) * (U.prod id)).factorization 5 at eqn
  rw [Nat.factorization_mul (by positivity) shifted.ne', Nat.factorization_mul (by positivity) oddU.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_mul (by positivity) (by positivity),
    Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply, Finsupp.add_apply,
    seed, two, two, Nat.factorization_eq_zero_of_not_dvd notInU, Nat.prime_five.factorization_pow,
    Finsupp.single_eq_same] at eqn
  omega

/-- The binary seed consumes a factor of five. Every prime in U whose
successor is divisible by five consumes another one. -/
theorem five_supplier_count {a j h : ℕ} {U : Finset ℕ} (primes : ∀ p ∈ U, p.Prime ∧ p % 3 = 1)
    (residue : a % 4 = 2) (balance : (2 ^ a + 1) * 2 ^ j * (U.prod Nat.succ) = 2 ^ (a + 1) * 5 ^ h * (U.prod id)) :
    (U.filter (fun p => 5 ∣ p + 1)).card + 1 ≤ h := by
  let V := U.filter fun p => 5 ∣ p + 1
  have hV : V ⊆ U := Finset.filter_subset _ _
  have hd : 5 ^ V.card ∣ (U.prod Nat.succ) :=
    (power_dvd_successors (fun _ hp => (Finset.mem_filter.mp hp).2)).trans
      (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p + 1) hV)
  have seed := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one residue
  have whole : 5 ^ (V.card + 1) ∣ 2 ^ (a + 1) * 5 ^ h * (U.prod id) := by
    rw [← balance, pow_succ]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      (mul_dvd_mul hd seed).mul_left (2 ^ j)
  have copU : Nat.Coprime 5 ((U.prod id)) := by
    apply coprime_primeProduct (by decide)
    intro p hp
    refine ⟨(primes p hp).1, ?_⟩
    have := (primes p hp).2
    omega
  have cop2 : Nat.Coprime 5 (2 ^ (a + 1)) := (by decide : Nat.Coprime 5 2).pow_right _
  apply (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (5 : ℕ))).mp
  apply ((cop2.mul_right copU).pow_left _).dvd_of_dvd_mul_left
  simpa only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using whole

/-- Bound the exponent of five left over after cancelling the part determined by e. -/
def H1 : Prop :=
  ∃ H : ℕ, ∀ e j v h : ℕ, ∀ T : Finset ℕ,
    2 ≤ e.primeFactors.card → 727609 ≤ e → Odd e → ¬ 853 ^ 5 ∣ e →
    (∀ p, p.Prime → p ∣ e → 853 ≤ p ∧ p % 6 = 1) →
    (∀ d, d ∣ e → Nat.Coprime e (1 + 5 ^ d)) →
    (∀ q : ℕ, q ∈ T ↔ q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ q ∣ (1 + 5 ^ e) * (∏ p ∈ T, (p + 1))) →
    (∀ p ∈ T, p = 3 ∨ p % 3 = 1) → e = v + h →
    (1 + 5 ^ e) * (∏ p ∈ T, (p + 1)) = 2 ^ j * 5 ^ v * (∏ p ∈ T, p) →
    T.card + 2 ≤ j → e.divisors.card + 2 ≤ j →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h → 7 ≤ h → h ≤ H

/-- With a bounded residual exponent, count the complementary primes whose
successors contribute no factor of five. -/
def H2 : Prop :=
  ∀ H : ℕ, ∃ K : ℕ, ∀ a j h : ℕ, ∀ U : Finset ℕ,
    7 ≤ h → h ≤ H → (∀ p ∈ U, p.Prime ∧ p % 3 = 1) → a % 4 = 2 → ¬ 5 ∣ a →
    (2 ^ a + 1) * 2 ^ j * (∏ p ∈ U, (p + 1)) = 2 ^ (a + 1) * 5 ^ h * (∏ p ∈ U, p) →
    4 * 5 ^ h < 3 * 2 ^ j → 2 ^ j < 2 * 5 ^ h → 1 + (∏ p ∈ U, (p + 1)).factorization 5 = h →
    (U.filter (fun p => ¬ 5 ∣ p + 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3.H2 := by
  classical
  rintro ⟨H, hH⟩ binaryCount
  obtain ⟨K, hK⟩ := binaryCount H
  let M := 2 * 5 ^ H + H + K + 2
  let family : Set ℕ := ⋃ k ∈ Set.Iic M, {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have finite : family.Finite := (Set.finite_Iic M).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  refine ⟨finite.toFinset.sup (padicValNat 2), ?_⟩
  intro n perfect onlyFive mixed large oddExp fifth primes cop evenA _indices
  by_cases zeroA : padicValNat 2 n = 0
  · rw [zeroA]; exact Nat.zero_le _
  let S := (n.primeFactors.erase 2).filter (fun p => p ∉ ({5} : Finset ℕ))
  obtain ⟨prime, five, balance⟩ := setup perfect onlyFive
  obtain ⟨T, U, j, v, h, union, closure, residues, he, left, cost, divisors,
    lower, upper, uPrime, mod4, no5, right⟩ :=
    split_balance (S := S) (Nat.pos_of_ne_zero zeroA) evenA oddExp cop prime five balance
  have seven := residual_ge_seven closure residues he left cost lower upper mixed (by omega) oddExp primes cop
  have hh := hH _ j v h T mixed large oddExp fifth primes cop closure residues he left cost divisors lower upper seven
  have withFive := five_supplier_count uPrime mod4 right
  have spent := binary_five_exponent uPrime mod4 no5 right
  have withoutFive := hK _ j h U seven hh uPrime mod4 no5 right lower upper spent
  have hcounts := Finset.card_filter_add_card_filter_not (s := U) (fun p : ℕ => 5 ∣ p + 1)
  have hU : U.card ≤ H + K := by omega
  have hj : j ≤ 2 * 5 ^ H := by
    have hpow := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) hh
    have grow := j.lt_pow_self (by decide : 1 < (2 : ℕ))
    omega
  have cover : n.primeFactors ⊆ insert 2 (insert 5 S) := by
    intro p hp
    by_cases h2 : p = 2
    · simp [h2]
    by_cases h5 : p = 5
    · simp [h5]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨h2, hp⟩, by simpa using h5⟩))
  have bound : n.primeFactors.card ≤ M := by
    have hS : S.card ≤ T.card + U.card := union ▸ Finset.card_union_le T U
    have := Finset.card_le_card cover
    have := Finset.card_insert_le 2 (insert 5 S)
    have := Finset.card_insert_le 5 S
    dsimp [M]
    omega
  have member : n ∈ family := Set.mem_iUnion.mpr
    ⟨n.primeFactors.card, Set.mem_iUnion.mpr ⟨bound, perfect, rfl⟩⟩
  exact Finset.le_sup (f := padicValNat 2) (finite.mem_toFinset.mpr member)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R3_H2_R1
