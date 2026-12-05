import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

-- Credit: @MacChan1203
-- A prime-power divisor of the binary valuation a produces a divisor r of
-- both the unitary perfect number and 2^a+1. The order of -2 modulo r
-- recovers that whole prime power, including its multiplicity.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

-- The branch has 9 dividing n, at least one other repeated odd prime, and
-- an odd binary valuation a with 3 not dividing a. U bounds the full part
-- of a supported on primes congruent to 1 modulo 3.
def H1 : Prop :=
  ∃ U : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    let a := padicValNat 2 n
    (∏ p ∈ a.primeFactors.filter (fun p => p % 3 = 1), p ^ a.factorization p) ≤ U

-- B bounds the common prime divisors of n and its binary Euler factor
-- 2^a+1 that are congruent to 2 modulo 3.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 9 ∣ n →
    (∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n) →
    padicValNat 2 n % 2 = 1 → padicValNat 2 n % 3 ≠ 0 →
    ∀ r ∈ n.primeFactors, r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 → r ≤ B

theorem quotientPrime {x d : ℕ} (hx : x % 3 = 2) (hd : d.Prime)
    (ho : Odd d) (hd3 : d % 3 = 2) (hsep : ¬ d ∣ x+1) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ x^d+1 ∧ ¬ r ∣ x+1 := by
  obtain ⟨C, hC, hcong⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z := x) ho
  have hmod : Nat.ModEq (x+1) C d := hcong
  have h3 : 3 ∣ x+1 := by omega
  have hC3 : C % 3 = 2 := (show C % 3 = d % 3 from hmod.of_dvd h3).trans hd3
  obtain ⟨r, hr, hrC, hr3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 C hC3
  refine ⟨r, hr, hr3, ?_, ?_⟩
  · rw [add_comm, hC]
    exact hrC.trans (dvd_mul_left _ _)
  · intro h
    have hrd := (hmod.dvd_iff h).mp hrC
    exact hsep (((Nat.prime_dvd_prime_iff_eq hr hd).mp hrd) ▸ h)

theorem signed_pow_eq_one_iff {r m : ℕ} (hm : Odd m) :
    (-2 : ZMod r)^m = 1 ↔ r ∣ 2^m+1 := by
  rw [hm.neg_pow, ← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [← h, add_neg_cancel]
  · intro h
    exact (neg_eq_iff_add_eq_zero.mpr h)

theorem primePow_dvd_witness {d j r : ℕ} (hd : d.Prime) (hdodd : Odd d) (hr : r.Prime)
    (hr2 : r ≠ 2) (hyes : r ∣ 2^(d^(j+1))+1) (hno : ¬r ∣ 2^(d^j)+1) :
    d^(j+1) ∣ r-1 := by
  letI : Fact d.Prime := ⟨hd⟩
  letI : Fact r.Prime := ⟨hr⟩
  have hlarge := (signed_pow_eq_one_iff (hdodd.pow (n := j+1))).mpr hyes
  have hsmall := mt (signed_pow_eq_one_iff (hdodd.pow (n := j))).mp hno
  have horder := orderOf_eq_prime_pow hsmall hlarge
  have hrnd : ¬ r ∣ 2 := by
    intro h
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h)
  have hnz : (2 : ZMod r) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 2 r).mp hrnd
    simpa using h
  rw [← horder]
  exact ZMod.orderOf_dvd_card_sub_one (neg_ne_zero.mpr hnz)

theorem primePowerWitness {a d j : ℕ} (ha : a % 2 = 1) (hd : d.Prime)
    (hd3 : d % 3 = 2) (hdvd : d ^ j ∣ a) (hj : 0 < j) :
    ∃ r : ℕ, r.Prime ∧ r % 3 = 2 ∧ r ∣ 2^a + 1 ∧ d^j ∣ r - 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  obtain ⟨t, ht⟩ := hdvd
  have haodd : Odd a := Nat.odd_iff.mpr ha
  rw [ht] at haodd
  have htodd : Odd t := Nat.Odd.of_mul_right haodd
  have hdodd : Odd d := by
    have h := Nat.Odd.of_mul_left haodd
    rw [pow_succ] at h
    exact Nat.Odd.of_mul_right h
  have hx : 2 ^ (d^k) % 3 = 2 := by
    have h : (2 : ZMod 3) ^ (d^k) = 2 := by
      calc
        _ = (-1 : ZMod 3) ^ (d^k) := by rw [show (2 : ZMod 3) = -1 by decide]
        _ = -1 := (hdodd.pow (n := k)).neg_one_pow
        _ = 2 := by decide
    exact (ZMod.natCast_eq_natCast_iff' _ 2 3).mp (by simpa using h)
  have havoid : ¬d ∣ 2^(d^k) + 1 := by
    intro h
    haveI : Fact d.Prime := ⟨hd⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at hz
    rw [ZMod.pow_card_pow] at hz
    have h3 : d ∣ 3 := (ZMod.natCast_eq_zero_iff 3 d).mp (by norm_num at hz ⊢; exact hz)
    have := Nat.le_of_dvd (by decide : 0 < 3) h3
    have := hd.two_le
    have := Nat.odd_iff.mp hdodd
    omega
  obtain ⟨r, hr, hr3, hlarge, hfresh⟩ := quotientPrime hx hd hdodd hd3 havoid
  have hlarge' : r ∣ 2^(d^(k+1)) + 1 := by simpa only [pow_succ d k, pow_mul] using hlarge
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hpos : 0 < d^(k+1) := pow_pos hd.pos _
    have hh : 2 ∣ 2^(d^(k+1)) := dvd_pow_self 2 (by omega)
    omega
  have hbound := primePow_dvd_witness hd hdodd hr hr2 hlarge' hfresh
  refine ⟨r, hr, hr3, hlarge'.trans ?_, hbound⟩
  rw [ht, pow_mul]
  simpa only [one_pow] using htodd.nat_add_dvd_pow_add_pow (2^(d^(k+1))) 1

theorem two_component_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    2 ^ padicValNat 2 n + 1 ∣ n := by
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, h.2.ne'⟩
  have ha := Nat.prime_two.factorization_pos_of_dvd h.2.ne' (Nat.dvd_of_mem_primeFactors h2)
  have hf := Nat.factorization_def n Nat.prime_two
  rw [hf] at ha
  have he : 2 ∣ (2 : ℕ) ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
  apply hc.dvd_of_dvd_mul_left
  rw [← prod_eq_two_mul h, ← hf, Nat.add_comm]
  exact Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p ^ n.factorization p) h2

lemma combine_residue_factorial {a U B : ℕ} (ha : a ≠ 0) (hthree : a % 3 ≠ 0)
    (hone : (∏ p ∈ a.primeFactors.filter (fun p => p % 3 = 1), p ^ a.factorization p) ≤ U)
    (htwo : ∀ p ∈ a.primeFactors, p % 3 = 2 → p ^ a.factorization p ≤ B) :
    a ≤ U * B.factorial := by
  let T := a.primeFactors.filter (fun p => ¬ p % 3 = 1)
  have hparts (p : ℕ) (hp : p ∈ T) : p ∈ a.primeFactors ∧ p % 3 = 2 := by
    obtain ⟨hmem, hnot⟩ := Finset.mem_filter.mp hp
    have hnz : p % 3 ≠ 0 := fun h => hthree <| Nat.mod_eq_zero_of_dvd <|
      dvd_trans (Nat.dvd_of_mod_eq_zero h) (Nat.mem_primeFactors.mp hmem).2.1
    exact ⟨hmem, by omega⟩
  have hdiv : (∏ p ∈ T, p ^ a.factorization p) ∣ B.factorial := by
    apply Finset.prod_dvd_of_isRelPrime
    · intro p hp q hq hpq
      exact Nat.coprime_iff_isRelPrime.mp <| Nat.coprime_pow_primes _ _
        (Nat.prime_of_mem_primeFactors (hparts p hp).1)
        (Nat.prime_of_mem_primeFactors (hparts q hq).1) hpq
    · intro p hp
      obtain ⟨hm, hr⟩ := hparts p hp
      exact Nat.dvd_factorial (pow_pos (Nat.prime_of_mem_primeFactors hm).pos _)
        (htwo p hm hr)
  have hprod := Nat.le_of_dvd (Nat.factorial_pos B) hdiv
  calc
    a = ∏ p ∈ a.primeFactors, p ^ a.factorization p := Nat.prod_primeFactors_pow_factorization ha
    _ = _ := (Finset.prod_filter_mul_prod_filter_not a.primeFactors (fun p => p % 3 = 1)
      (fun p => p ^ a.factorization p)).symm
    _ ≤ _ := Nat.mul_le_mul hone hprod

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H2 := by
  rintro ⟨U, oneBound⟩ ⟨B, witnessBound⟩
  refine ⟨U * B.factorial, ?_⟩
  intro n hn S hS hcard _ h3 _ _ _ _ _ _ _ _ ha hthree _ _
  let a := padicValNat 2 n
  have h9 : 9 ∣ n := (hS 3 |>.mp h3).2.2
  obtain ⟨s, hs, hne⟩ := Finset.exists_mem_ne hcard 3
  obtain ⟨hsp, hs2, hsq⟩ := (hS s).mp hs
  have hrep : ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ^ 2 ∣ n :=
    ⟨s, hsp, hs2, hne, hsq⟩
  have ha0 : a ≠ 0 := by dsimp [a]; omega
  apply combine_residue_factorial ha0 hthree (oneBound n hn h9 hrep ha hthree)
  intro d hdmem hd3
  have hd := Nat.prime_of_mem_primeFactors hdmem
  have hdval := hd.factorization_pos_of_dvd ha0 (Nat.dvd_of_mem_primeFactors hdmem)
  obtain ⟨r, hr, hr3, hrdvd, horder⟩ := primePowerWitness ha hd hd3
    (Nat.ordProj_dvd a d) hdval
  have hrmem := Nat.mem_primeFactors.mpr ⟨hr, hrdvd.trans (two_component_dvd hn), hn.2.ne'⟩
  have hsize := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) horder
  exact (hsize.trans (Nat.sub_le r 1)).trans (witnessBound n hn h9 hrep ha hthree r hrmem hr3 hrdvd)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1
