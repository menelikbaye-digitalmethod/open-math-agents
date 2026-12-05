import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R4.H1.R1.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R4.H1.R1.H2.R1.H1

/-!
# Cofactor Trichotomy and Weighted 2-Adic Conservation for Simple-Prime Divisibility Matchings

Reduces `Erdos1052.erdos_1052.R4.H1.R1.H2.R1.H1` (uniformly bounding the size of any
pairwise-disjoint family `F` of pairs `{p, q}` of simple odd prime factors of a unitary perfect
number `n` satisfying `p ∣ 1 + q`) by proving unconditionally:

1. **Canonical orientation and strict descent**: for simple odd primes `p, q ∥ n` with `p ∣ 1 + q`,
   we have `2 * p ∣ 1 + q`, hence `p < q` and `({p, q} : Finset ℕ).card = 2`.
2. **Weighted 2-adic conservation**: from `∏_{r ∣ n} (1 + r ^ v_r(n)) = 2 * n` and
   `(1 + 2 ^ v_2(n)).factorization 2 = 0`, we get the exact identity
   `∑ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r).factorization 2 = n.factorization 2 + 1`.
   Any pairwise-disjoint matching `G` whose edges each contribute at least `w` to this 2-adic sum
   obeys `w * G.card ≤ n.factorization 2 + 1` (giving `2 * G.card ≤ v_2(n) + 1` unconditionally
   and the sharper `3 * G.card ≤ v_2(n) + 1` whenever every upper endpoint satisfies `4 ∣ 1 + q`).
3. **Cofactor trichotomy on `c = (1 + q) / (2 * p)`**:
   - **`c = 1` (Cunningham pairs `1 + q = 2 * p`)**: either `{p, q} = {3, 5}` (absorbed by `+ 1`),
     or `7 ≤ p`, `p % 6 = 1`, and `q % 12 = 1` (`H1`).
   - **`Even c` (`4 * p ∣ 1 + q`)**: forces `q % 4 = 3`, `2 ≤ (1 + q).factorization 2`, and the
     sharper 2-adic conservation bound `3 * F.card ≤ v_2(n) + 1` (`H2`).
   - **`Odd c` with `3 ≤ c`**: forces `q % 4 = 1`, `6 * p ≤ 1 + q`, `p * c ∣ n`, and `¬ p ∣ c`
     (since `p ^ 2 ∣ n` contradicts `n.factorization p = 1`); hence `r = c.minFac` is a third odd
     prime factor `r ∈ n.primeFactors` distinct from `2, p, q` with `2 * p * r ∣ 1 + q` (`H3`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R1

open Finset
open scoped BigOperators

/-- Uniform bound on pairwise-disjoint Cunningham simple-odd-prime pairs `{p, q}` (`1 + q = 2 * p`,
`p % 6 = 1`, `q % 12 = 1`, `7 ≤ p`), carrying `2 * F.card ≤ n.factorization 2 + 1`. -/
def H1 : Prop :=
  ∃ M₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).Pairwise Disjoint →
      2 * F.card ≤ n.factorization 2 + 1 →
      (∀ e ∈ F, ∃ p ∈ S, ∃ q ∈ S,
        p < q ∧ 7 ≤ p ∧ p % 6 = 1 ∧ q % 12 = 1 ∧ 1 + q = 2 * p ∧ e = {p, q}) →
      F.card ≤ M₁

/-- Uniform bound on pairwise-disjoint 4-divisible simple-odd-prime pairs `{p, q}` (`4 * p ∣ 1 + q`,
`q % 4 = 3`, `2 ≤ (1 + q).factorization 2`), carrying the sharper 2-adic bound
`3 * F.card ≤ n.factorization 2 + 1`. -/
def H2 : Prop :=
  ∃ M₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).Pairwise Disjoint →
      3 * F.card ≤ n.factorization 2 + 1 →
      (∀ e ∈ F, ∃ p ∈ S, ∃ q ∈ S,
        p < q ∧ q % 4 = 3 ∧ 4 * p ∣ 1 + q ∧ 2 ≤ (1 + q).factorization 2 ∧ e = {p, q}) →
      F.card ≤ M₂

/-- Uniform bound on pairwise-disjoint odd-cofactor simple-odd-prime pairs `{p, q}` (`q % 4 = 1`,
`6 * p ≤ 1 + q`, with a third odd prime `r ∈ n.primeFactors` distinct from `2, p, q` satisfying
`2 * p * r ∣ 1 + q`), carrying `2 * F.card ≤ n.factorization 2 + 1`. -/
def H3 : Prop :=
  ∃ M₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ F : Finset (Finset ℕ), (F : Set (Finset ℕ)).Pairwise Disjoint →
      2 * F.card ≤ n.factorization 2 + 1 →
      (∀ e ∈ F, ∃ p ∈ S, ∃ q ∈ S,
        p < q ∧ q % 4 = 1 ∧ 6 * p ≤ 1 + q ∧
          (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ p ∧ r ≠ q ∧ 2 * p * r ∣ 1 + q) ∧
          e = {p, q}) →
      F.card ≤ M₃

/- ### Section 1: Orientation, cofactor arithmetic, and mod-12 Cunningham constraints -/

lemma two_mul_dvd_and_lt {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : p ∣ 1 + q) :
    2 * p ∣ 1 + q ∧ p < q := by
  have h2 : 2 ∣ 1 + q := by
    obtain ⟨k, hk⟩ := hq.odd_of_ne_two hq2
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have h2p : 2 * p ∣ 1 + q := hcop.mul_dvd_of_dvd_of_dvd h2 hdvd
  have hle : 2 * p ≤ 1 + q := Nat.le_of_dvd (by omega) h2p
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    omega
  exact ⟨h2p, by omega⟩

lemma cunningham_mod_constraints {p q : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hq : q.Prime) (heq : 1 + q = 2 * p) :
    (p = 3 ∧ q = 5) ∨ (7 ≤ p ∧ p % 6 = 1 ∧ q % 12 = 1) := by
  by_cases hp3 : p = 3
  · left
    exact ⟨hp3, by omega⟩
  · right
    have hp_ndvd3 : ¬ 3 ∣ p := fun h =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
    have hp_mod3_ne0 : p % 3 ≠ 0 := fun h => hp_ndvd3 (Nat.dvd_of_mod_eq_zero h)
    have hp_mod3_ne2 : p % 3 ≠ 2 := by
      intro h2
      have hq3 : 3 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
      have hqeq : q = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hq3).symm
      omega
    have hp_odd : p % 2 = 1 := by
      obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
      omega
    have hp2le : 2 ≤ p := hp.two_le
    refine ⟨by omega, by omega, by omega⟩

lemma one_add_simple_prime_dvd_two_mul {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ n.primeFactors) (hq1 : n.factorization q = 1) :
    1 + q ∣ 2 * n := by
  rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
  have hdvd := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq
  simpa [hq1] using hdvd

lemma even_cofactor_four_dvd {p q : ℕ}
    (h2p : 2 * p ∣ 1 + q) (heven : Even ((1 + q) / (2 * p))) :
    q % 4 = 3 ∧ 4 * p ∣ 1 + q ∧ 2 ≤ (1 + q).factorization 2 := by
  obtain ⟨k, hk⟩ := heven
  have hmul : 2 * p * ((1 + q) / (2 * p)) = 1 + q := Nat.mul_div_cancel' h2p
  have h4p : 4 * p ∣ 1 + q := ⟨k, by rw [hk] at hmul; linarith⟩
  have h4 : 4 ∣ 1 + q := dvd_trans ⟨p, by ring⟩ h4p
  have h2pow : 2 ^ 2 ∣ 1 + q := by simpa using h4
  have hv2 : 2 ≤ (1 + q).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2pow
  exact ⟨by omega, h4p, hv2⟩

lemma odd_cofactor_witness {n p q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hp_mem : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp1 : n.factorization p = 1)
    (hq_mem : q ∈ n.primeFactors) (hq1 : n.factorization q = 1)
    (h2p : 2 * p ∣ 1 + q) (hodd : Odd ((1 + q) / (2 * p)))
    (hge3 : 3 ≤ (1 + q) / (2 * p)) :
    q % 4 = 1 ∧ 6 * p ≤ 1 + q ∧
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ p ∧ r ≠ q ∧ 2 * p * r ∣ 1 + q := by
  set c := (1 + q) / (2 * p)
  have hmul : 2 * p * c = 1 + q := Nat.mul_div_cancel' h2p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hqm4 : q % 4 = 1 := by
    obtain ⟨a, ha⟩ := hp.odd_of_ne_two hp2
    obtain ⟨b, hb⟩ := hodd
    have : 1 + q = 4 * (2 * a * b + a + b) + 2 := by nlinarith
    omega
  have h6p : 6 * p ≤ 1 + q := by nlinarith
  have hdvd2n : 1 + q ∣ 2 * n := one_add_simple_prime_dvd_two_mul hn hq_mem hq1
  have hpc_dvd_n : p * c ∣ n := by
    have h2pc : 2 * (p * c) ∣ 2 * n := by
      have heq : 2 * (p * c) = 1 + q := by linarith
      rw [heq]
      exact hdvd2n
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) h2pc
  have hndvd_p : ¬ p ∣ c := by
    intro hpc
    have hpp : p ^ 2 ∣ n := by
      rw [sq]
      exact dvd_trans (mul_dvd_mul_left p hpc) hpc_dvd_n
    have h2le : 2 ≤ n.factorization p :=
      (hp.pow_dvd_iff_le_factorization hn.2.ne').mp hpp
    omega
  set r := c.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega : c ≠ 1)
  have hrc : r ∣ c := Nat.minFac_dvd c
  have hrn : r ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrc (dvd_trans (dvd_mul_left c p) hpc_dvd_n), hn.2.ne'⟩
  have hr2 : r ≠ 2 := by
    intro h2
    rw [h2] at hrc
    obtain ⟨b, hb⟩ := hodd
    omega
  have hrne_p : r ≠ p := by
    intro heq
    rw [heq] at hrc
    exact hndvd_p hrc
  have hrne_q : r ≠ q := by
    intro heq
    rw [heq] at hrc hrp
    have hq_dvd : q ∣ 1 + q := by
      rw [← hmul]
      exact dvd_trans hrc (dvd_mul_left c (2 * p))
    have hq1_dvd : q ∣ 1 := (Nat.dvd_add_left (dvd_refl q)).mp hq_dvd
    exact hrp.not_dvd_one hq1_dvd
  have h2pr : 2 * p * r ∣ 1 + q := by
    rw [← hmul]
    exact mul_dvd_mul_left (2 * p) hrc
  exact ⟨hqm4, h6p, r, hrn, hr2, hrne_p, hrne_q, h2pr⟩

lemma edge_trichotomy {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {e : Finset ℕ} {p q : ℕ}
    (hp_mem : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp1 : n.factorization p = 1)
    (hq_mem : q ∈ n.primeFactors) (hq2 : q ≠ 2) (hq1 : n.factorization q = 1)
    (hdvd : p ∣ 1 + q) (he : e = {p, q}) :
    (e = {3, 5}) ∨
    (p < q ∧ 7 ≤ p ∧ p % 6 = 1 ∧ q % 12 = 1 ∧ 1 + q = 2 * p ∧ e = {p, q}) ∨
    (p < q ∧ q % 4 = 3 ∧ 4 * p ∣ 1 + q ∧ 2 ≤ (1 + q).factorization 2 ∧ e = {p, q}) ∨
    (p < q ∧ q % 4 = 1 ∧ 6 * p ≤ 1 + q ∧
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ p ∧ r ≠ q ∧ 2 * p * r ∣ 1 + q) ∧ e = {p, q}) := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  obtain ⟨h2p, hlt⟩ := two_mul_dvd_and_lt hp hp2 hq hq2 hdvd
  set c := (1 + q) / (2 * p)
  have hmul : 2 * p * c = 1 + q := Nat.mul_div_cancel' h2p
  have hc_pos : 1 ≤ c :=
    Nat.pos_of_ne_zero fun hc0 => by rw [hc0, mul_zero] at hmul; omega
  by_cases hc1 : c = 1
  · have heq : 1 + q = 2 * p := by
      rw [hc1, mul_one] at hmul
      exact hmul.symm
    rcases cunningham_mod_constraints hp hp2 hq heq with ⟨rfl, rfl⟩ | ⟨h7, h6, h12⟩
    · left; exact he
    · right; left; exact ⟨hlt, h7, h6, h12, heq, he⟩
  · rcases Nat.even_or_odd c with hev | hodd
    · right; right; left
      obtain ⟨hm4, h4p, hv2⟩ := even_cofactor_four_dvd h2p hev
      exact ⟨hlt, hm4, h4p, hv2, he⟩
    · right; right; right
      have hge3 : 3 ≤ c := by
        obtain ⟨b, hb⟩ := hodd
        omega
      obtain ⟨hm4, h6p, hr⟩ :=
        odd_cofactor_witness hn hp_mem hp2 hp1 hq_mem hq1 h2p hodd hge3
      exact ⟨hlt, hm4, h6p, hr, he⟩

/- ### Section 2: Weighted 2-adic conservation on pairwise-disjoint matchings -/

lemma sum_v2_odd_primeFactors_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∑ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r).factorization 2 =
      n.factorization 2 + 1 := by
  have hv2 : 1 ≤ n.factorization 2 := OMA.R_Erdos1052_erdos_1052_R4_H1_R1.even_of_unitary_perfect hn
  have h2dvd : 2 ∣ n := (Nat.prime_two.dvd_iff_one_le_factorization hn.2.ne').mpr hv2
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn.2.ne'⟩
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hfac := congrArg (fun m => m.factorization 2) hbal
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_self,
    ← Finset.add_sum_erase _ (fun r => (1 + r ^ n.factorization r).factorization 2) h2mem] at hfac
  have hnot2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    omega
  have hzero : (1 + 2 ^ n.factorization 2).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnot2
  rw [hzero, zero_add] at hfac
  omega

lemma weight_mul_card_le_v2_add_one {n w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    {G : Finset (Finset ℕ)} (hdis : (G : Set (Finset ℕ)).Pairwise Disjoint)
    (hsub : ∀ e ∈ G, e ⊆ n.primeFactors.erase 2)
    (hw : ∀ e ∈ G, w ≤ ∑ r ∈ e, (1 + r ^ n.factorization r).factorization 2) :
    w * G.card ≤ n.factorization 2 + 1 := by
  have hbi_sub : G.biUnion id ⊆ n.primeFactors.erase 2 := by
    intro r hr
    obtain ⟨e, he, hre⟩ := Finset.mem_biUnion.mp hr
    exact hsub e he hre
  calc
    w * G.card = ∑ _e ∈ G, w := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ e ∈ G, ∑ r ∈ e, (1 + r ^ n.factorization r).factorization 2 := Finset.sum_le_sum hw
    _ = ∑ r ∈ G.biUnion id, (1 + r ^ n.factorization r).factorization 2 :=
      (Finset.sum_biUnion (fun x hx y hy hxy => hdis hx hy hxy)).symm
    _ ≤ ∑ r ∈ n.primeFactors.erase 2, (1 + r ^ n.factorization r).factorization 2 :=
      Finset.sum_le_sum_of_subset hbi_sub
    _ = n.factorization 2 + 1 := sum_v2_odd_primeFactors_eq hn

lemma one_le_v2_of_odd_prime {n p : ℕ}
    (hp_mem : p ∈ n.primeFactors) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
  have hp := Nat.prime_of_mem_primeFactors hp_mem
  have h2dvd : 2 ∣ 1 + p ^ n.factorization p :=
    OMA.R_Erdos1052_erdos_1052_R4_H1_R1.two_dvd_one_add_odd_pow hp hp2
  exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd

/- ### Section 3: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨M1, hM1⟩ ⟨M2, hM2⟩ ⟨M3, hM3⟩
  refine ⟨1 + M1 + M2 + M3, ?_⟩
  intro n hn S F hdis hF
  let F0 := F.filter (fun e => e = {3, 5})
  let F1 := F.filter (fun e => ∃ p ∈ S, ∃ q ∈ S,
    p < q ∧ 7 ≤ p ∧ p % 6 = 1 ∧ q % 12 = 1 ∧ 1 + q = 2 * p ∧ e = {p, q})
  let F2 := F.filter (fun e => ∃ p ∈ S, ∃ q ∈ S,
    p < q ∧ q % 4 = 3 ∧ 4 * p ∣ 1 + q ∧ 2 ≤ (1 + q).factorization 2 ∧ e = {p, q})
  let F3 := F.filter (fun e => ∃ p ∈ S, ∃ q ∈ S,
    p < q ∧ q % 4 = 1 ∧ 6 * p ≤ 1 + q ∧
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ p ∧ r ≠ q ∧ 2 * p * r ∣ 1 + q) ∧ e = {p, q})
  have hcover : F ⊆ F0 ∪ F1 ∪ F2 ∪ F3 := by
    intro e he
    obtain ⟨p, hpS, q, hqS, hdvd, rfl⟩ := hF e he
    obtain ⟨hp_mem, hp2, hp1⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hq_mem, hq2, hq1⟩ := Finset.mem_filter.mp hqS
    rcases edge_trichotomy hn hp_mem hp2 hp1 hq_mem hq2 hq1 hdvd rfl with
      hc0 | hc1 | hc2 | hc3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨he, hc0⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨he, p, hpS, q, hqS, hc1⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨he, p, hpS, q, hqS, hc2⟩))
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨he, p, hpS, q, hqS, hc3⟩)
  have hF0_card : F0.card ≤ 1 := by
    have hsub : F0 ⊆ {{3, 5}} := by
      intro e he
      exact Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hsub_erase : ∀ e ∈ F, e ⊆ n.primeFactors.erase 2 := by
    intro e he r hr
    obtain ⟨p, hpS, q, hqS, -, rfl⟩ := hF e he
    obtain ⟨hp_mem, hp2, -⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hq_mem, hq2, -⟩ := Finset.mem_filter.mp hqS
    rcases Finset.mem_insert.mp hr with rfl | hrq
    · exact Finset.mem_erase.mpr ⟨hp2, hp_mem⟩
    · obtain rfl := Finset.mem_singleton.mp hrq
      exact Finset.mem_erase.mpr ⟨hq2, hq_mem⟩
  have hF1_dis : (F1 : Set (Finset ℕ)).Pairwise Disjoint :=
    hdis.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hF2_dis : (F2 : Set (Finset ℕ)).Pairwise Disjoint :=
    hdis.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hF3_dis : (F3 : Set (Finset ℕ)).Pairwise Disjoint :=
    hdis.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
  have hF1_v2 : 2 * F1.card ≤ n.factorization 2 + 1 := by
    refine weight_mul_card_le_v2_add_one hn hF1_dis
      (fun e he => hsub_erase e (Finset.mem_filter.mp he).1) ?_
    intro e he
    obtain ⟨-, p, hpS, q, hqS, hlt, -, -, -, -, rfl⟩ := Finset.mem_filter.mp he
    obtain ⟨hp_mem, hp2, -⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hq_mem, hq2, -⟩ := Finset.mem_filter.mp hqS
    rw [Finset.sum_pair hlt.ne]
    have h1 := one_le_v2_of_odd_prime hp_mem hp2
    have h2 := one_le_v2_of_odd_prime hq_mem hq2
    omega
  have hF2_v2 : 3 * F2.card ≤ n.factorization 2 + 1 := by
    refine weight_mul_card_le_v2_add_one hn hF2_dis
      (fun e he => hsub_erase e (Finset.mem_filter.mp he).1) ?_
    intro e he
    obtain ⟨-, p, hpS, q, hqS, hlt, -, -, hq_v2, rfl⟩ := Finset.mem_filter.mp he
    obtain ⟨hp_mem, hp2, -⟩ := Finset.mem_filter.mp hpS
    obtain ⟨-, -, hq1⟩ := Finset.mem_filter.mp hqS
    rw [Finset.sum_pair hlt.ne]
    have h1 := one_le_v2_of_odd_prime hp_mem hp2
    have h2 : 2 ≤ (1 + q ^ n.factorization q).factorization 2 := by simpa [hq1] using hq_v2
    omega
  have hF3_v2 : 2 * F3.card ≤ n.factorization 2 + 1 := by
    refine weight_mul_card_le_v2_add_one hn hF3_dis
      (fun e he => hsub_erase e (Finset.mem_filter.mp he).1) ?_
    intro e he
    obtain ⟨-, p, hpS, q, hqS, hlt, -, -, -, rfl⟩ := Finset.mem_filter.mp he
    obtain ⟨hp_mem, hp2, -⟩ := Finset.mem_filter.mp hpS
    obtain ⟨hq_mem, hq2, -⟩ := Finset.mem_filter.mp hqS
    rw [Finset.sum_pair hlt.ne]
    have h1 := one_le_v2_of_odd_prime hp_mem hp2
    have h2 := one_le_v2_of_odd_prime hq_mem hq2
    omega
  have hF1_card : F1.card ≤ M1 := hM1 n hn F1 hF1_dis hF1_v2 (fun e he => (Finset.mem_filter.mp he).2)
  have hF2_card : F2.card ≤ M2 := hM2 n hn F2 hF2_dis hF2_v2 (fun e he => (Finset.mem_filter.mp he).2)
  have hF3_card : F3.card ≤ M3 := hM3 n hn F3 hF3_dis hF3_v2 (fun e he => (Finset.mem_filter.mp he).2)
  have hsum : F.card ≤ F0.card + F1.card + F2.card + F3.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le (F0 ∪ F1 ∪ F2) F3).trans
        (Nat.add_le_add_right
          ((Finset.card_union_le (F0 ∪ F1) F2).trans
            (Nat.add_le_add_right (Finset.card_union_le F0 F1) _)) _))
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R1_H1_R1
