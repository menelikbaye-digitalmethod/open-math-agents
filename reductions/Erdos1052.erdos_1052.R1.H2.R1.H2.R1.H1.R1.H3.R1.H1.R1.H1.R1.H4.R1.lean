import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Odd-Exponent Suppliers for {223, 607, 3967} and Fermat Index Split (t = 7 vs t ≥ 8)

In `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H1.R1.H4`, every prime
`q ∈ {223, 607, 3967}` satisfies `q % 4 = 3` and `q ∣ n`, so `-1` is a quadratic
nonresidue modulo `q`. Hence `q` cannot divide `1 + p ^ e` for any even `e` (including
the binary component `p = 2`, since `128 ∣ v_2(n)`), nor for simple `p ∈ {3, 5}`.
Together with the mod-3 parity invariant (`p % 3 = 2 → Even (n.factorization p)`),
this forces for each `q ∈ {223, 607, 3967}` a prime `p ∈ n.primeFactors` with
`Odd (n.factorization p)`, `p % 3 = 1`, and `q ∣ 1 + p ^ n.factorization p`.
We then split the Fermat witness index `7 ≤ t` into `t = 7` (`v_2(n) % 256 = 128`, `H1`)
and `8 ≤ t` (`256 ∣ v_2(n)`, `H2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main

private lemma not_even_of_dvd_mod4_eq3 {q p e : ℕ} (hq : q.Prime) (hq4 : q % 4 = 3)
    (hd : q ∣ 1 + p ^ e) : ¬ Even e := by
  rintro ⟨k, hk⟩
  have : Fact q.Prime := ⟨hq⟩
  have hsq : q ∣ (p ^ k) ^ 2 + 1 := by
    have hpow : (p ^ k) ^ 2 = p ^ e := by rw [← pow_mul, hk, mul_two]
    rwa [hpow, add_comm]
  have hz : (((p ^ k) ^ 2 + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hsq
  push_cast at hz
  have hne3 : q % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(p : ZMod q) ^ k, by linear_combination -hz⟩
  exact hne3 hq4

private lemma mod256_of_eq7 {a u : ℕ} (hu : Odd u) (ha : a = 2 ^ 7 * u) : a % 256 = 128 := by
  obtain ⟨m, hm⟩ := hu
  omega

private lemma dvd256_of_ge8 {a t u : ℕ} (ht : 8 ≤ t) (ha : a = 2 ^ t * u) : 256 ∣ a := by
  have hd : 2 ^ 8 ∣ 2 ^ t := Nat.pow_dvd_pow 2 ht
  rw [ha]
  exact (show 256 ∣ 2 ^ 8 by norm_num).trans (hd.mul_right u)

private lemma seven_or_ge8 {t : ℕ} (ht : 7 ≤ t) : t = 7 ∨ 8 ≤ t := by
  omega

private lemma even_of_dvd128 {a : ℕ} (h128 : 128 ∣ a) : Even a := by
  obtain ⟨k, hk⟩ := h128
  exact ⟨64 * k, by omega⟩

private lemma mod3_eq1_of_prime {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hnot2 : p % 3 ≠ 2) :
    p % 3 = 1 := by
  have hnot0 : p % 3 ≠ 0 := fun h0 =>
    hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
  omega

private lemma eq_one_of_ge1_not_ge2 {k : ℕ} (h1 : 1 ≤ k) (h2 : ¬ 2 ≤ k) : k = 1 := by
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    padicValNat 2 n % 256 = 128 →
    (∃ u z k : ℕ, Odd u ∧ padicValNat 2 n = 128 * u ∧
      z ∈ S ∧ z % 3 = 2 ∧ Even (n.factorization z) ∧ z ∣ Nat.fermatNumber 7 ∧
      z = k * 512 + 1 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2100 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    n.factorization 3967 = 1 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    (∀ q : ℕ, q.Prime → n.factorization q = 1 →
      q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) → 5057 ≤ q) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n → q ∈ S ∧ Even (n.factorization q)) →
    256 ∣ padicValNat 2 n →
    (∃ t u z k : ℕ, 8 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      z ∈ S ∧ z % 3 = 2 ∧ Even (n.factorization z) ∧ z ∣ Nat.fermatNumber t ∧
      z = k * 2 ^ (t + 2) + 1 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H4 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 h3967 h3967f
    hgap1 hgap2 hmod3 h128 hwit => ?_⟩
  have hn0 : n ≠ 0 := (sum_udiv_of_isUnitaryPerfect h).1.ne'
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h3fac : n.factorization 3 = 1 := by
    have h1 : 1 ≤ n.factorization 3 :=
      (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mp h3
    have h2 : ¬ 2 ≤ n.factorization 3 := fun hle => by
      have hsq3 : 3 ^ 2 ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hn0).mpr hle
      have := (hadm1 3 ((hS 3).mpr ⟨by norm_num, by norm_num, hsq3⟩)).1
      norm_num at this
    exact eq_one_of_ge1_not_ge2 h1 h2
  have h5fac : n.factorization 5 = 1 := by
    have h1 : 1 ≤ n.factorization 5 :=
      (Nat.Prime.dvd_iff_one_le_factorization (by norm_num) hn0).mp h5
    have h2 : ¬ 2 ≤ n.factorization 5 := fun hle => by
      have hsq5 : 5 ^ 2 ∣ n := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num) hn0).mpr hle
      have := (hadm1 5 ((hS 5).mpr ⟨by norm_num, by norm_num, hsq5⟩)).1
      norm_num at this
    exact eq_one_of_ge1_not_ge2 h1 h2
  have hsup : ∀ q ∈ ({223, 607, 3967} : Finset ℕ),
      ∃ p ∈ n.primeFactors, Odd (n.factorization p) ∧ p % 3 = 1 ∧ q ∣ 1 + p ^ n.factorization p := by
    intro q hqmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqmem
    have hqdata : q.Prime ∧ q % 4 = 3 ∧ q ∣ n ∧ ¬ q ∣ 4 ∧ ¬ q ∣ 6 := by
      rcases hqmem with rfl | rfl | rfl
      · exact ⟨by norm_num, by norm_num, h223, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, h607, by norm_num, by norm_num⟩
      · exact ⟨by norm_num, by norm_num, h3967, by norm_num, by norm_num⟩
    obtain ⟨hqp, hq4, hqn, hqn4, hqn6⟩ := hqdata
    have hq_prod : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [hprod]
      exact hqn.mul_left 2
    obtain ⟨p, hpmem, hdp⟩ := (hqp.prime.dvd_finsetProd_iff _).mp hq_prod
    obtain ⟨hp, hpn, -⟩ := Nat.mem_primeFactors.mp hpmem
    have hnoteven : ¬ Even (n.factorization p) := not_even_of_dvd_mod4_eq3 hqp hq4 hdp
    have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp hnoteven
    have hp2 : p ≠ 2 := by
      rintro rfl
      rw [hfac2] at hnoteven
      exact hnoteven (even_of_dvd128 h128)
    have hp3 : p ≠ 3 := by
      rintro rfl
      rw [h3fac] at hdp
      exact hqn4 hdp
    have hp5 : p ≠ 5 := by
      rintro rfl
      rw [h5fac] at hdp
      exact hqn6 hdp
    have hpnot2 : p % 3 ≠ 2 := fun h2mod => hnoteven (hmod3 p hp hp2 hp5 h2mod hpn).2
    exact ⟨p, hpmem, hodd, mod3_eq1_of_prime hp hp3 hpnot2, hdp⟩
  obtain ⟨t, u, z, k, ht7, hu, ha, hzS, hz3, hze, hzf, hzk, hzd⟩ := hwit
  rcases seven_or_ge8 ht7 with rfl | ht8
  · have hmod256 : padicValNat 2 n % 256 = 128 := mod256_of_eq7 hu ha
    exact (hA1 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 h3967 h3967f hgap1 hgap2
      hmod3 hmod256 ⟨u, z, k, hu, ha, hzS, hz3, hze, hzf, hzk, hzd⟩ hsup).trans (le_max_left _ _)
  · have hdvd256 : 256 ∣ padicValNat 2 n := dvd256_of_ge8 ht8 ha
    exact (hA2 n h hsq S hS hadm1 hadm2 h3 h5 h7 h19 h31 h223 h607 h3967 h3967f hgap1 hgap2
      hmod3 hdvd256 ⟨t, u, z, k, ht8, hu, ha, hzS, hz3, hze, hzf, hzk, hzd⟩ hsup).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
