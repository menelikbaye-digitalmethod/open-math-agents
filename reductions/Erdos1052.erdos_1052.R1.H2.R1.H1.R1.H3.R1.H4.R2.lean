import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Fermat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

/-!
# Two or more repeated odd primes in the 3-free case of Erdős 1052

Write S for the odd primes whose squares divide a unitary perfect number n.
The first two hypotheses concern at least three such primes, or two with a
member below 2633. When there are exactly two and both are at least 2633,
the original product test and the required Fermat divisors restrict the larger
prime to 65537, the smaller to [2633, 2734], and v₂(n) to 16 modulo 32.
The third hypothesis concerns only this remaining case.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2

open Finset

/-- Bound the exponent when at least three odd primes repeat. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    3 ≤ S.card → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n ≤ A

/-- Bound the exponent when precisely two odd primes repeat and the smaller is below 2633. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ S : Finset ℕ, (∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    S.card = 2 → (∃ z ∈ S, z < 2633) → ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
  ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n ≤ A

/-- Bound the exponent for the remaining finite list of two-prime supports. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    ∀ p : ℕ, 2633 ≤ p → p ≤ 2734 →
    (∀ z, z ∈ ({p,65537} : Finset ℕ) ↔ z.Prime ∧ z ≠ 2 ∧ z ^ 2 ∣ n) →
    ¬ ((∀ z ∈ ({p,65537} : Finset ℕ), 128 ≤ z ∧ ({p,65537} : Finset ℕ).card + 3 ≤ z) ∧
  ∏ z ∈ ({p,65537} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - (({p,65537} : Finset ℕ).card : ℚ))) ≤ 2101 / 2097) →
    padicValNat 2 n % 32 = 16 → padicValNat 2 n ≤ A

/-- Exact integer test for a two-element repeated support. -/
theorem pair_iff (p q : ℕ) (hp : 5 ≤ p) (hpq : p < q) :
    ¬ ((∀ z ∈ ({p,q} : Finset ℕ), 128 ≤ z ∧ ({p,q} : Finset ℕ).card + 3 ≤ z) ∧
  ∏ z ∈ ({p,q} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - (({p,q} : Finset ℕ).card : ℚ))) ≤ 2101 / 2097) ↔ 4*p*q+31519 < 10501*(p+q) := by
  have hp' : 0 < (p : ℚ)-4 := sub_pos.mpr (by exact_mod_cast (show 4 < p by omega))
  have hq' : 0 < (q : ℚ)-4 := by have := (Nat.cast_lt (α := ℚ)).mpr hpq; linarith
  have hf : 2101 / 2097 < (((p : ℚ)+1) / (p-4)) * (((q : ℚ)+1) / (q-4)) ↔
      4*p*q+31519 < 10501*(p+q) := by
    rw [div_mul_div_comm, lt_div_iff₀ (mul_pos hp' hq')]
    constructor
    · intro h
      exact_mod_cast (show 4*(p : ℚ)*q+31519 < 10501*(p+q) by nlinarith only [h])
    · intro h
      have h' : 4*(p : ℚ)*q+31519 < 10501*(p+q) := by exact_mod_cast h
      nlinarith only [h']
  have hcard : ({p,q} : Finset ℕ).card = 2 := Finset.card_pair hpq.ne
  have hprod : (∏ z ∈ ({p,q} : Finset ℕ), (((z : ℚ)+1)/((z : ℚ)-2-({p,q} : Finset ℕ).card))) =
      (((p : ℚ)+1) / (p-4)) * (((q : ℚ)+1) / (q-4)) := by
    have rule (x : ℚ) : x-2-2 = x-4 := by ring
    rw [Finset.prod_insert (by simpa using hpq.ne), Finset.prod_singleton, hcard]
    norm_num only [Nat.cast_ofNat, rule]
  by_cases h128 : 128 ≤ p
  · have hsize : ∀ z ∈ ({p,q} : Finset ℕ), 128 ≤ z ∧ ({p,q} : Finset ℕ).card+3 ≤ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton, hcard]; rintro z (rfl | rfl) <;> omega
    constructor
    · intro hn
      apply hf.mp
      by_contra! hb
      exact hn ⟨hsize, hprod ▸ hb⟩
    · intro hn ha
      have hb := ha.2
      rw [hprod] at hb
      exact (not_lt_of_ge hb) (hf.mpr hn)
  · have hn : ¬ ((∀ z ∈ ({p,q} : Finset ℕ), 128 ≤ z ∧ ({p,q} : Finset ℕ).card + 3 ≤ z) ∧
  ∏ z ∈ ({p,q} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - (({p,q} : Finset ℕ).card : ℚ))) ≤ 2101 / 2097) := fun h => h128 (h.1 p (by simp)).1
    have ha : 4*p*q+31519 < 10501*(p+q) := by
      have := Nat.mul_le_mul_right q (show 4*p ≤ 10501 by omega)
      omega
    exact ⟨fun _ => ha, fun _ => hn⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 1200000 in
private theorem sieve_finite (j : ℕ) (lo : 6 ≤ j) (hi : j ≤ 17) (exc : j ≠ 12) :
    ((List.range (890890 / 2^(j+2) + 1)).all fun k =>
    let z := k*2^(j+2)+1
    z % 3 != 2 || (Nat.fermatNumber j) % z != 0) = true := by
  interval_cases j <;> first | contradiction | decide +kernel

private theorem outside_table {j z : ℕ} (hj : 6 ≤ j) (hp : z.Prime) (hr : z % 3 = 2)
    (hd : z ∣ Nat.fermatNumber j) (hz : z ≤ 890890) : j = 12 := by
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt j z (by omega) hp hd
  have hkpos : 0 < k := by
    by_contra! hh
    have hzero : k = 0 := by omega
    rw [hzero, zero_mul, zero_add] at hk
    have := hp.two_le
    omega
  have hlo := Nat.mul_le_mul_right (2^(j+2)) hkpos
  have hle : j ≤ 17 := by
    by_contra! hn
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 20 ≤ j+2)
    norm_num only [Nat.reducePow, Nat.one_mul] at hpow hlo
    omega
  by_contra hn
  have htable := List.all_eq_true.mp (sieve_finite j hj hle hn)
  have hmul : k * 2 ^ (j+2) ≤ 890890 := by omega
  have hkk := (Nat.le_div_iff_mul_le (by positivity : 0 < 2^(j+2))).mpr hmul
  have hz' := htable k (List.mem_range.mpr (by omega))
  have hd' := Nat.mod_eq_zero_of_dvd hd
  simp [← hk,hr,hd'] at hz'

/- H4's two-prime admissibility test, together with the required repeated
Fermat divisors, fixes the dyadic class and the larger repeated prime. -/
set_option maxRecDepth 6000 in
theorem two_large_repeats {p q j : ℕ} (hp : 2633 ≤ p) (hpq : p < q)
    (hpair : 4*p*q+31519 < 10501*(p+q))
    (src : ∃ z : ℕ, z.Prime ∧ z % 3 = 2 ∧ z ∣ Nat.fermatNumber j)
    (forced : ∀ z : ℕ, z.Prime → z % 3 = 2 → z ∣ Nat.fermatNumber j → z = p ∨ z = q) :
    j = 4 ∧ q = 65537 ∧ p ≤ 2734 := by
  have pq : (p : ℤ) < q := by exact_mod_cast hpq
  have pair : 4*(p : ℤ)*q+31519 < 10501*(p+q) := by exact_mod_cast hpair
  have pi : (2633 : ℤ) ≤ p := by exact_mod_cast hp
  have qu : q ≤ 890890 := by
    by_contra! hh
    have qi : (890891 : ℤ) ≤ q := by exact_mod_cast hh
    nlinarith only [pair,pi,qi,mul_nonneg (sub_nonneg.mpr pi) (sub_nonneg.mpr qi)]
  have pu : p ≤ 5248 := by
    by_contra! hh
    have hx : (5249 : ℤ) ≤ p := by exact_mod_cast hh
    nlinarith only [pair,hx,pq,mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ (q : ℤ)-5249 by linarith)]
  obtain ⟨z,zp,zr,zd⟩ := src
  have mem := forced z zp zr zd
  have zlo : 2633 ≤ z := by omega
  have zhi : z ≤ 890890 := by omega
  have jlo : 4 ≤ j := by
    by_contra! hh
    have sm : Nat.fermatNumber j ≤ 257 := by interval_cases j <;> decide
    have := Nat.le_of_dvd (by simp [Nat.fermatNumber] : 0 < Nat.fermatNumber j) zd
    omega
  have j4 : j = 4 := by
    by_contra hh
    by_cases j5 : j = 5
    · subst j
      have := forced 641 (by norm_num) (by decide) (by decide)
      omega
    · have je := outside_table (by omega : 6 ≤ j) zp zr zd zhi
      subst j
      have := forced 26017793 (by norm_num) (by decide) (by apply Nat.dvd_of_mod_eq_zero; decide +kernel)
      omega
  subst j
  have := forced 65537 (by norm_num) (by decide) (by decide)
  have qe : q = 65537 := by omega
  subst q
  refine ⟨rfl,rfl,?_⟩
  norm_num at pair
  omega

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (branch_none fact2_eq two_pow_even dvd_two_mul_of_src dvd_of_dvd_two_mul cop2)

/-- In the assigned 3-free H4, if the repeated support consists of two primes both
at least 2633, the dyadic exponent is 16 modulo 32, the larger prime is 65537,
and the smaller is at most 2734. -/
theorem h4_two_large_repeats {n p q : ℕ} (hu : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ∣ n) (hS : ∀ z, z ∈ ({p,q} : Finset ℕ) ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (bad : ¬ ((∀ z ∈ ({p,q} : Finset ℕ), 128 ≤ z ∧ ({p,q} : Finset ℕ).card + 3 ≤ z) ∧
  ∏ z ∈ ({p,q} : Finset ℕ), (((z : ℚ) + 1) / ((z : ℚ) - 2 - (({p,q} : Finset ℕ).card : ℚ))) ≤ 2101 / 2097)) (hp : 2633 ≤ p) (hpq : p < q) :
    padicValNat 2 n % 32 = 16 ∧ q = 65537 ∧ p ≤ 2734 := by
  have branch := branch_none hu hS h3
  obtain ⟨j,t,ht,ha⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : padicValNat 2 n ≠ 0)
  have jpos : j ≠ 0 := by
    rintro rfl
    simp only [pow_zero, one_mul] at ha
    obtain ⟨b,hb⟩ := ht
    have := branch.1
    omega
  have fermmod : Nat.fermatNumber j % 3 = 2 := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jpos
    rw [Nat.fermatNumber, pow_succ' 2 d, Nat.add_mod, two_pow_even]
  have fs := exists_prime_mod3 _ fermmod
  have seed : ∃ z : ℕ, z.Prime ∧ z % 3 = 2 ∧ z ∣ Nat.fermatNumber j := by
    obtain ⟨z,hz,hd,hm⟩ := fs
    exact ⟨z,hz,hm,hd⟩
  have Fdiv : Nat.fermatNumber j ∣ 2 ^ padicValNat 2 n + 1 := by
    rw [ha, pow_mul]
    simpa only [Nat.fermatNumber, one_pow] using ht.nat_add_dvd_pow_add_pow (2^(2^j) : ℕ) 1
  have twoDiv : 2 ∣ n := Nat.dvd_of_factorization_pos (by rw [fact2_eq]; have := branch.2.1; omega)
  have twoMem := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,twoDiv,hu.2.ne'⟩
  have force (z : ℕ) (hz : z.Prime) (hm : z % 3 = 2) (hd : z ∣ Nat.fermatNumber j) : z = p ∨ z = q := by
    have hne : z ≠ 2 := by
      rintro rfl
      exact (Nat.odd_fermatNumber j).not_two_dvd_nat hd
    have hzn := dvd_of_dvd_two_mul (cop2 hz hne) (dvd_two_mul_of_src hu twoMem
      (by simpa only [fact2_eq,Nat.add_comm 1] using hd.trans Fdiv))
    have hev := branch.2.2.2.1 z (Nat.mem_primeFactors.mpr ⟨hz,hzn,hu.2.ne'⟩) hm
    have hpos := hz.factorization_pos_of_dvd hu.2.ne' hzn
    have iz := (hS z).mpr ⟨hz,hne,(hz.pow_dvd_iff_le_factorization hu.2.ne').mpr (by omega)⟩
    simpa only [Finset.mem_insert,Finset.mem_singleton] using iz
  obtain ⟨rfl,hq,hp'⟩ := two_large_repeats hp hpq ((pair_iff p q (by omega) hpq).mp bad) seed force
  obtain ⟨s,he⟩ := ht
  norm_num at ha
  exact ⟨by omega,hq,hp'⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H4 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hu S hS hsize hbad h3 _ _ _ _ _ _ _ _ _ _
  by_cases many : 3 ≤ S.card
  · exact (hA n hu h3 S hS many hbad).trans (le_max_left ..)
  have htwo : S.card = 2 := by omega
  by_cases small : ∃ z ∈ S, z < 2633
  · exact (hB n hu h3 S hS htwo small hbad).trans ((le_max_left B C).trans (le_max_right ..))
  obtain ⟨x,y,hxy,heq⟩ := Finset.card_eq_two.mp htwo
  have ordered : ∃ p q : ℕ, p < q ∧ S = {p,q} := by
    rcases lt_or_gt_of_ne hxy with h | h
    · exact ⟨x,y,h,heq⟩
    · exact ⟨y,x,h,heq.trans (Finset.pair_comm x y)⟩
  obtain ⟨p,q,hpq,rfl⟩ := ordered
  have hp : 2633 ≤ p := le_of_not_gt (fun h => small ⟨p,Finset.mem_insert_self ..,h⟩)
  obtain ⟨ha,rfl,hp'⟩ := h4_two_large_repeats hu h3 hS hbad hp hpq
  exact (hC n hu h3 p hp hp' hS hbad ha).trans ((le_max_right B C).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R2
