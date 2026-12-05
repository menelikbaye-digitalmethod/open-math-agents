import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

/-!
# Forced 547-137-23 Chain, Primitive Simple Prime Witness, and 17-Split

In `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1.H1.R1.H1` (unique repeated odd
prime `3` with `v_3(n) = 7`, `v_2(n) = 2 ^ 20 * u`, `Odd u`, prime `q > 1373` dividing `u`):
- `1 + 3 ^ 7 = 4 * 547 ∣ 2 * n` forces simple `547 ∣ n`, then `1 + 547 = 4 * 137` forces
  simple `137 ∣ n`, and `1 + 137 = 6 * 23` forces simple `23 ∣ n`.
- Lifting the exponent on `x = 2 ^ 1048576` produces a primitive prime `r ∣ x ^ q + 1` with
  `¬ r ∣ x + 1`. Then `r ∣ 2 ^ (1048576 * u) + 1 ∣ 2 * n`, `n.factorization r = 1`, and
  order computations in `ZMod r` give both `q ∣ r - 1` and `2 ^ 21 ∣ r - 1`, hence
  `2097152 * q ∣ r - 1`.
- Splitting on `17 ∣ n` (`H1`) vs `¬ 17 ∣ n` (`H2`) carries these invariants to both branches.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

private lemma growth_odd {x q : ℕ} (hx : 3 ≤ x) (hq : 3 ≤ q) : q * (x + 1) < x ^ q + 1 := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h1 : 9 ≤ x * x := Nat.mul_le_mul hx hx
    have h2 : 9 * x ≤ (x * x) * x := Nat.mul_le_mul_right x h1
    have h3 : x ^ 3 = (x * x) * x := by ring
    nlinarith
  | succ i hi ih =>
    rw [pow_succ]
    have h1 : 1 * (x + 1) ≤ i * (x + 1) := Nat.mul_le_mul_right (x + 1) (by omega)
    have h2 : (i * (x + 1)) * x ≤ x ^ i * x := Nat.mul_le_mul_right x (by omega)
    nlinarith

private lemma exists_primitive_prime {x q : ℕ} (hx : 3 ≤ x) (he : Even x)
    (hq : q.Prime) (hodd : Odd q) :
    ∃ r : ℕ, r.Prime ∧ r ∣ x ^ q + 1 ∧ ¬ r ∣ x + 1 := by
  have hdvd : x + 1 ∣ x ^ q + 1 := by simpa using hodd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q, hQ⟩ := hdvd
  have hQ0 : Q ≠ 0 := by intro h; simp [h] at hQ
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨k, hk⟩ := hodd
    omega
  have hg := growth_odd hx hq3
  by_contra hall
  push Not at hall
  have hdiv : Q ∣ q := by
    apply (Nat.factorization_le_iff_dvd hQ0 hq.ne_zero).mp
    intro r
    by_cases hr : r.Prime
    · by_cases hrQ : r ∣ Q
      · have hrN : r ∣ x ^ q + 1 := hQ ▸ hrQ.mul_left _
        have hrA : r ∣ x + 1 := hall r hr hrN
        have hrx : ¬ r ∣ x := fun h => hr.not_dvd_one ((Nat.dvd_add_iff_right h).mpr hrA)
        have : Fact r.Prime := ⟨hr⟩
        have hrOdd : Odd r := hr.odd_of_ne_two (by rintro rfl; exact hrx he.two_dvd)
        have hv := padicValNat.pow_add_pow hrOdd hrA hrx hodd
        simp only [one_pow] at hv
        rw [← Nat.factorization_def _ hr, ← Nat.factorization_def _ hr,
          ← Nat.factorization_def _ hr, hQ, Nat.factorization_mul (by omega) hQ0,
          Finsupp.add_apply] at hv
        omega
      · simp [Nat.factorization_eq_zero_of_not_dvd hrQ]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  have hle : Q ≤ q := Nat.le_of_dvd hq.pos hdiv
  nlinarith [Nat.mul_le_mul_left (x + 1) hle]

private lemma primitive_prime_congr {q : ℕ} (hq : q.Prime) (hodd : Odd q) :
    ∃ r : ℕ, r.Prime ∧ r ∣ 2 ^ (1048576 * q) + 1 ∧ 2097152 * q ∣ r - 1 := by
  let x : ℕ := 2 ^ 1048576
  have hx : 3 ≤ x := by
    have h4 : 2 ^ 2 ≤ 2 ^ 1048576 := Nat.pow_le_pow_right (by decide) (by decide)
    exact le_trans (by decide) h4
  have he : Even x := (by decide : Even 2).pow_of_ne_zero (by decide)
  obtain ⟨r, hr, hrd, hrnd⟩ := exists_primitive_prime hx he hq hodd
  have hr2 : r ≠ 2 := by
    rintro rfl
    have h2x : 2 ∣ x ^ q := (he.pow_of_ne_zero hq.ne_zero).two_dvd
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2x).mp hrd
    norm_num at h1
  have : Fact r.Prime := ⟨hr⟩
  have : Fact q.Prime := ⟨hq⟩
  have hneg_ne : (-1 : ZMod r) ≠ 1 := by
    intro heq
    have h2z : ((2 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination -heq
    have h2r : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2z
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2r)
  have hxq_eq : ((x : ZMod r)) ^ q = -1 := by
    have hz : ((x ^ q + 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hrd
    push_cast at hz
    linear_combination hz
  have hnx_q : (-(x : ZMod r)) ^ q = 1 := by
    rw [hodd.neg_pow, hxq_eq]
    ring
  have hnx_ne1 : -(x : ZMod r) ≠ 1 := by
    intro h1
    have hz : ((x + 1 : ℕ) : ZMod r) = 0 := by
      push_cast
      linear_combination -h1
    exact hrnd ((ZMod.natCast_eq_zero_iff _ _).mp hz)
  have hord_q : orderOf (-(x : ZMod r)) = q := orderOf_eq_prime hnx_q hnx_ne1
  have hnx_ne0 : -(x : ZMod r) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hq.ne_zero] at hnx_q
    exact zero_ne_one hnx_q
  have hqdvd : q ∣ r - 1 := hord_q ▸ ZMod.orderOf_dvd_card_sub_one hnx_ne0
  let y : ZMod r := ((2 ^ q : ℕ) : ZMod r)
  have hy20 : y ^ (2 ^ 20) = -1 := by
    have hpow : y ^ (2 ^ 20) = (x : ZMod r) ^ q := by
      dsimp [y, x]
      push_cast
      rw [← pow_mul, ← pow_mul, mul_comm q 1048576]
    rw [hpow, hxq_eq]
  have hy_ne : y ^ (2 ^ 20) ≠ 1 := by rw [hy20]; exact hneg_ne
  have hy_eq : y ^ (2 ^ (20 + 1)) = 1 := by
    rw [pow_succ, pow_mul, hy20]
    norm_num
  have hord_2 : orderOf y = 2 ^ (20 + 1) := orderOf_eq_prime_pow hy_ne hy_eq
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hy_eq
    exact zero_ne_one hy_eq
  have h2dvd : 2097152 ∣ r - 1 := by
    have h := ZMod.orderOf_dvd_card_sub_one hy0
    rw [hord_2] at h
    simpa using h
  have hcop : Nat.Coprime 2097152 q := by
    rw [show (2097152 : ℕ) = 2 ^ 21 by norm_num]
    exact (Nat.coprime_two_left.mpr hodd).pow_left 21
  refine ⟨r, hr, ?_, hcop.mul_dvd_of_dvd_of_dvd h2dvd hqdvd⟩
  dsimp [x] at hrd
  rwa [← pow_mul] at hrd

private lemma ne_two_three_of_congr {r q : ℕ} (hr : r.Prime) (hq : 1373 < q)
    (hd : 2097152 * q ∣ r - 1) : r ≠ 2 ∧ r ≠ 3 := by
  have hge : 2097152 * q ≤ r - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hr.one_lt) hd
  omega

private lemma simple_fac_eq_one {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime) (hpn : p ∣ n)
    (hnsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have h1 : 1 ≤ n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpn
  have h2 : ¬ 2 ≤ n.factorization p := fun hle =>
    hnsq ((hp.pow_dvd_iff_le_factorization hn0).mpr hle)
  omega

def H1 : Prop :=
  ∃ B : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → Odd u → padicValNat 2 n = 1048576 * u →
    547 ∣ n → 137 ∣ n → 23 ∣ n → 17 ∣ n →
    ∀ q : ℕ, q.Prime → 1373 < q → q ∣ u →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization r = 1 ∧ 2097152 * q ∣ r - 1) →
    q ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 → Odd u → padicValNat 2 n = 1048576 * u →
    547 ∣ n → 137 ∣ n → 23 ∣ n → ¬ 17 ∣ n →
    ∀ q : ℕ, q.Prime → 1373 < q → q ∣ u →
    (∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization r = 1 ∧ 2097152 * q ∣ r - 1) →
    q ≤ B

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨max B1 B2, fun n u h h3only h3fac hu ha q hq hqgt hqu => ?_⟩
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect h).1.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have h3sq : 3 ^ 2 ∣ n := ((h3only 3).mpr rfl).2.2
  have h3n : 3 ∣ n := (dvd_pow_self 3 (by norm_num : 2 ≠ 0)).trans h3sq
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3n, hn0⟩
  have hd_3 : 1 + 3 ^ n.factorization 3 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h3mem
  rw [h3fac] at hd_3
  have h547_n : 547 ∣ n :=
    (by norm_num : Nat.Coprime 547 2).dvd_of_dvd_mul_left ((by norm_num : 547 ∣ 1 + 3 ^ 7).trans hd_3)
  have h547_nsq : ¬ 547 ^ 2 ∣ n := fun hsq => by
    have := (h3only 547).mp ⟨by norm_num, by norm_num, hsq⟩
    norm_num at this
  have h547_fac : n.factorization 547 = 1 := simple_fac_eq_one hn0 (by norm_num) h547_n h547_nsq
  have hd_547 : 1 + 547 ^ n.factorization 547 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨by norm_num, h547_n, hn0⟩)
  rw [h547_fac] at hd_547
  have h137_n : 137 ∣ n :=
    (by norm_num : Nat.Coprime 137 2).dvd_of_dvd_mul_left ((by norm_num : 137 ∣ 1 + 547 ^ 1).trans hd_547)
  have h137_nsq : ¬ 137 ^ 2 ∣ n := fun hsq => by
    have := (h3only 137).mp ⟨by norm_num, by norm_num, hsq⟩
    norm_num at this
  have h137_fac : n.factorization 137 = 1 := simple_fac_eq_one hn0 (by norm_num) h137_n h137_nsq
  have hd_137 : 1 + 137 ^ n.factorization 137 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨by norm_num, h137_n, hn0⟩)
  rw [h137_fac] at hd_137
  have h23_n : 23 ∣ n :=
    (by norm_num : Nat.Coprime 23 2).dvd_of_dvd_mul_left ((by norm_num : 23 ∣ 1 + 137 ^ 1).trans hd_137)
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨r, hr, hrd, hrcong⟩ := primitive_prime_congr hq hqodd
  obtain ⟨k, hk⟩ := hqu
  have hkodd : Odd k := by
    rw [hk] at hu
    exact (Nat.odd_mul.mp hu).2
  have hu1 : 1 ≤ u := by
    obtain ⟨m, hm⟩ := hu
    omega
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hn0⟩
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hd_2a : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
    rw [← hprod, ← hfac2]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hd_rq_u : 2 ^ (1048576 * q) + 1 ∣ 2 ^ (1048576 * u) + 1 := by
    have h1 := hkodd.nat_add_dvd_pow_add_pow (2 ^ (1048576 * q)) 1
    rw [one_pow, ← pow_mul, mul_assoc, ← hk] at h1
    exact h1
  have hr_2n : r ∣ 2 * n := by
    have h1 : r ∣ 1 + 2 ^ padicValNat 2 n := by
      rw [ha, add_comm]
      exact hrd.trans hd_rq_u
    exact h1.trans hd_2a
  obtain ⟨hr2, hr3⟩ := ne_two_three_of_congr hr hqgt hrcong
  have hrcop : Nat.Coprime r 2 :=
    hr.coprime_iff_not_dvd.mpr (fun hd2 => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hd2))
  have hrn : r ∣ n := hrcop.dvd_of_dvd_mul_left hr_2n
  have hrnsq : ¬ r ^ 2 ∣ n := fun hsq => hr3 ((h3only r).mp ⟨hr, hr2, hsq⟩)
  have hrfac : n.factorization r = 1 := simple_fac_eq_one hn0 hr hrn hrnsq
  have hwit : ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ n.factorization r = 1 ∧ 2097152 * q ∣ r - 1 :=
    ⟨r, hr, hrn, hrfac, hrcong⟩
  by_cases h17 : 17 ∣ n
  · exact (hB1 n u h h3only h3fac hu ha h547_n h137_n h23_n h17 q hq hqgt ⟨k, hk⟩ hwit).trans
      (le_max_left _ _)
  · exact (hB2 n u h h3only h3fac hu ha h547_n h137_n h23_n h17 q hq hqgt ⟨k, hk⟩ hwit).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R2
