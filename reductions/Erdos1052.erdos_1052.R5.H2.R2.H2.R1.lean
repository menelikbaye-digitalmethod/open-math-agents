import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R2
import Mathlib

/-!
# Odd-Cofactor Prime-Power / Multi-Prime Trichotomy for Even-Exponent Primes (`R5.H2.R2.H2.R1`)

Reduces `Erdos1052.erdos_1052.R5.H2.R2.H2` (bounding even-exponent prime factors `q ∣ n` by
`2 * padicValNat 2 n` for unitary perfect numbers with large `v_2(n)`) by analyzing the odd
cofactor `M := (1 + q ^ n.factorization q) / 2` unconditionally:

1. **Exclusion of `q = 2` and modular rigidity of `M`**:
   for `q = 2`, `2 ≤ 2 * padicValNat 2 n` holds unconditionally. For any odd prime `q ∣ n` with
   even exponent `e = n.factorization q ≥ 2`, `(1 + q ^ e) % 8 = 2`, so `2 * M = 1 + q ^ e`,
   `M % 4 = 1`, `Odd M`, `q < M`, `5 ≤ M`, `M ∣ n / 2 ^ padicValNat 2 n`, and
   `Nat.Coprime M (2 * q)`.
2. **Prime-factor inclusion and 2-adic budget**:
   `M.primeFactors ⊆ (n.primeFactors.erase 2).erase q`, `(n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1`,
   and `1 ≤ M.primeFactors.card ≤ padicValNat 2 n`.
3. **Prime-factorization trichotomy on `M`**:
   - `H1` (prime cofactor): `M = (1 + q ^ e) / 2` is itself a single prime `≡ 1 (mod 4)` dividing
     `n / 2 ^ v_2(n)` with `q < M` and `2 * M = 1 + q ^ e`.
   - `H2` (proper prime-power cofactor): `M = r ^ t` with `r.Prime`, `2 ≤ t`, `r % 4 = 1`,
     `r ≠ q`, `r ^ t ∣ n / 2 ^ v_2(n)`, and the Diophantine equation `2 * r ^ t = 1 + q ^ e`.
   - `H3` (multi-prime composite cofactor): `2 ≤ M.primeFactors.card ≤ padicValNat 2 n`,
     every prime factor `r ∣ M` satisfies `r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2`, and by
     multiplicative pigeonhole some `r ∈ M.primeFactors` satisfies
     `M ≤ (r ^ M.factorization r) ^ M.primeFactors.card` with `r ^ M.factorization r ∣ n / 2 ^ v_2(n)`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1

open Finset
open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R5
open OMA.R_Erdos1052_erdos_1052_R5_H2_R2

/-- Prime cofactor regime: `(1 + q ^ e) / 2` is itself a prime `r ≡ 1 (mod 4)` strictly larger
than `q` dividing the odd part `n / 2 ^ v_2(n)`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ n → Even (n.factorization q) →
      2 ≤ n.factorization q → q ^ 2 ∣ n →
      ((1 + q ^ n.factorization q) / 2).Prime →
      2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q →
      q < (1 + q ^ n.factorization q) / 2 →
      ((1 + q ^ n.factorization q) / 2) % 4 = 1 →
      (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n →
      (1 + q ^ n.factorization q) / 2 ≠ q →
      q ≤ 2 * padicValNat 2 n

/-- Proper prime-power cofactor regime: `(1 + q ^ e) / 2 = r ^ t` with `r` prime `≡ 1 (mod 4)`
and `2 ≤ t`, satisfying `2 * r ^ t = 1 + q ^ e` and `r ^ t ∣ n / 2 ^ v_2(n)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ n → Even (n.factorization q) →
      2 ≤ n.factorization q → q ^ 2 ∣ n →
      (∃ r t : ℕ, r.Prime ∧ 2 ≤ t ∧
        (1 + q ^ n.factorization q) / 2 = r ^ t ∧
        2 * r ^ t = 1 + q ^ n.factorization q ∧
        r ^ t ∣ n / 2 ^ padicValNat 2 n ∧
        r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2) →
      q ≤ 2 * padicValNat 2 n

/-- Multi-prime composite cofactor regime: `(1 + q ^ e) / 2` has at least two distinct prime
factors, at most `v_2(n)` prime factors in total, all `≡ 1 (mod 4)` dividing `n` and distinct
from `2` and `q`, with a dominant prime-power factor via multiplicative pigeonhole. -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₃ < padicValNat 2 n →
    (∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) →
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 3 ≤ q → q ∣ n → Even (n.factorization q) →
      2 ≤ n.factorization q → q ^ 2 ∣ n →
      2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q →
      ((1 + q ^ n.factorization q) / 2) % 4 = 1 →
      (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n →
      2 ≤ ((1 + q ^ n.factorization q) / 2).primeFactors.card →
      ((1 + q ^ n.factorization q) / 2).primeFactors ⊆ (n.primeFactors.erase 2).erase q →
      ((1 + q ^ n.factorization q) / 2).primeFactors.card ≤ padicValNat 2 n →
      (∀ r ∈ ((1 + q ^ n.factorization q) / 2).primeFactors,
        r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2) →
      (∃ r ∈ ((1 + q ^ n.factorization q) / 2).primeFactors,
        (1 + q ^ n.factorization q) / 2 ≤
          (r ^ ((1 + q ^ n.factorization q) / 2).factorization r) ^
            ((1 + q ^ n.factorization q) / 2).primeFactors.card ∧
        r ^ ((1 + q ^ n.factorization q) / 2).factorization r ∣ n / 2 ^ padicValNat 2 n) →
      q ≤ 2 * padicValNat 2 n

/- ### Section 1: Modular arithmetic and odd-part divisibility -/

lemma one_add_even_pow_mod_eight {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e) % 8 = 2 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hsq : (2 * t + 1) ^ 2 % 8 = 1 := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    rw [this]
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self t
    omega
  have hpow : ∀ k : ℕ, (2 * t + 1) ^ (2 * k) % 8 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => simp
    | succ j ih => rw [pow_succ, Nat.mul_mod, ih, hsq]
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma odd_dvd_oddPart_of_dvd {n d : ℕ} (hd : d ∣ n) (hodd : Odd d) :
    d ∣ n / 2 ^ padicValNat 2 n := by
  have h2dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordProj_dvd n 2
  have hmul : 2 ^ padicValNat 2 n * (n / 2 ^ padicValNat 2 n) = n :=
    Nat.mul_div_cancel' h2dvd
  rw [← hmul] at hd
  have hcop : Nat.Coprime d (2 ^ padicValNat 2 n) :=
    (Nat.coprime_two_right.mpr hodd).pow_right _
  exact hcop.dvd_of_dvd_mul_left hd

lemma prod_primeFactors_pow_eq_self {m : ℕ} (hm : m ≠ 0) :
    ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
  have h := Nat.factorization_prod_pow_eq_self hm
  simpa [Finsupp.prod, Nat.support_factorization] using h

lemma card_erase_two_le_v2_add_one {n : ℕ}
    (hsum : ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1) :
    (n.primeFactors.erase 2).card ≤ padicValNat 2 n + 1 := by
  have hle : ∑ _p ∈ n.primeFactors.erase 2, 1 ≤
      ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
    refine Finset.sum_le_sum fun p hp => ?_
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2
    exact one_le_padicValNat_two_of_odd_prime hpp hp2
  simpa [hsum] using hle

/- ### Section 2: Cofactor structure and prime-factorization trichotomy -/

lemma cofactor_basic_props {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q.Prime) (hq2 : q ≠ 2) (heven : Even (n.factorization q))
    (hq2dvd : q ^ 2 ∣ n) (hhalf : (1 + q ^ n.factorization q) / 2 ∣ n) :
    3 ≤ q ∧
    2 ≤ n.factorization q ∧
    2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q ∧
    ((1 + q ^ n.factorization q) / 2) % 4 = 1 ∧
    Odd ((1 + q ^ n.factorization q) / 2) ∧
    q < (1 + q ^ n.factorization q) / 2 ∧
    5 ≤ (1 + q ^ n.factorization q) / 2 ∧
    (1 + q ^ n.factorization q) / 2 ∣ n / 2 ^ padicValNat 2 n := by
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have he2 : 2 ≤ n.factorization q :=
    (hq.pow_dvd_iff_le_factorization hn.2.ne').mp hq2dvd
  have hmod8 : (1 + q ^ n.factorization q) % 8 = 2 :=
    one_add_even_pow_mod_eight (hq.odd_of_ne_two hq2) heven
  set M := (1 + q ^ n.factorization q) / 2
  have h2M : 2 * M = 1 + q ^ n.factorization q := by omega
  have hM4 : M % 4 = 1 := by omega
  have hModd : Odd M := ⟨M / 2, by omega⟩
  have hq2_le : q ^ 2 ≤ q ^ n.factorization q := Nat.pow_le_pow_right (by omega) he2
  have h2q_lt : 2 * q < 1 + q ^ 2 := by nlinarith
  have hq_lt_M : q < M := by omega
  have hM5 : 5 ≤ M := by
    have : 9 ≤ q ^ 2 := by nlinarith
    omega
  have hMdvd_odd : M ∣ n / 2 ^ padicValNat 2 n := odd_dvd_oddPart_of_dvd hhalf hModd
  exact ⟨hq3, he2, h2M, hM4, hModd, hq_lt_M, hM5, hMdvd_odd⟩

lemma cofactor_primeFactors_subset {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hprimes : ∀ r : ℕ, r.Prime → r ∣ (1 + q ^ n.factorization q) / 2 →
      r ∣ n ∧ r % 4 = 1 ∧ r ≠ q) :
    ((1 + q ^ n.factorization q) / 2).primeFactors ⊆ (n.primeFactors.erase 2).erase q ∧
    ∀ r ∈ ((1 + q ^ n.factorization q) / 2).primeFactors,
      r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2 := by
  have hprop : ∀ r ∈ ((1 + q ^ n.factorization q) / 2).primeFactors,
      r ∣ n ∧ r % 4 = 1 ∧ r ≠ q ∧ r ≠ 2 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    obtain ⟨hrn, hr4, hrq⟩ := hprimes r hrp hrd
    have hr2 : r ≠ 2 := by omega
    exact ⟨hrn, hr4, hrq, hr2⟩
  refine ⟨?_, hprop⟩
  intro r hr
  have hrp := Nat.prime_of_mem_primeFactors hr
  obtain ⟨hrn, _, hrq, hr2⟩ := hprop r hr
  exact Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hr2,
    Nat.mem_primeFactors.mpr ⟨hrp, hrn, hn.2.ne'⟩⟩⟩

lemma trichotomy_of_ge_two {M : ℕ} (hM : 2 ≤ M) :
    M.Prime ∨
    (∃ r t : ℕ, r.Prime ∧ 2 ≤ t ∧ M = r ^ t ∧ r ∣ M) ∨
    (2 ≤ M.primeFactors.card ∧
      ∃ r ∈ M.primeFactors,
        M ≤ (r ^ M.factorization r) ^ M.primeFactors.card ∧ r ^ M.factorization r ∣ M) := by
  have hM0 : M ≠ 0 := by omega
  have hM1 : M ≠ 1 := by omega
  obtain ⟨p0, hp0, hp0M⟩ := Nat.exists_prime_and_dvd hM1
  have hp0_mem : p0 ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp0, hp0M, hM0⟩
  have hne : M.primeFactors.Nonempty := ⟨p0, hp0_mem⟩
  have hcard_pos : 1 ≤ M.primeFactors.card := Finset.card_pos.mpr hne
  by_cases hcard1 : M.primeFactors.card = 1
  · obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard1
    have hr_mem : r ∈ M.primeFactors := by rw [hr_eq]; simp
    have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have hrM : r ∣ M := Nat.dvd_of_mem_primeFactors hr_mem
    have hM_eq : M = r ^ M.factorization r := by
      have hself := prod_primeFactors_pow_eq_self hM0
      rw [hr_eq, Finset.prod_singleton] at hself
      exact hself.symm
    have ht1 : 1 ≤ M.factorization r := hrp.factorization_pos_of_dvd hM0 hrM
    by_cases hteq1 : M.factorization r = 1
    · left
      rw [hM_eq, hteq1, pow_one]
      exact hrp
    · right; left
      exact ⟨r, M.factorization r, hrp, by omega, hM_eq, hrM⟩
  · right; right
    refine ⟨by omega, ?_⟩
    obtain ⟨r₀, hr₀_mem, hr₀_max⟩ :=
      Finset.exists_max_image M.primeFactors (fun r => r ^ M.factorization r) hne
    refine ⟨r₀, hr₀_mem, ?_, Nat.ordProj_dvd M r₀⟩
    calc M = ∏ r ∈ M.primeFactors, r ^ M.factorization r :=
            (prod_primeFactors_pow_eq_self hM0).symm
      _ ≤ ∏ _r ∈ M.primeFactors, r₀ ^ M.factorization r₀ :=
            Finset.prod_le_prod' fun r hr => hr₀_max r hr
      _ = (r₀ ^ M.factorization r₀) ^ M.primeFactors.card := Finset.prod_const _

/- ### Section 3: Assembly -/

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5_H2_R2.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max A1 (max A2 A3), fun n hn hgt hsum q hq hqn heven hq2dvd _ hhalf hprimes => ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    have ha1 := one_le_padicValNat_two hn
    omega
  · have hgt1 : A1 < padicValNat 2 n := lt_of_le_of_lt (le_max_left _ _) hgt
    have hgt2 : A2 < padicValNat 2 n :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hgt
    have hgt3 : A3 < padicValNat 2 n :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hgt
    have hcard_le := card_erase_two_le_v2_add_one hsum
    obtain ⟨hq3, he2, h2M, hM4, _, hq_lt_M, hM5, hMdvd_odd⟩ :=
      cofactor_basic_props hn hq hq2 heven hq2dvd hhalf
    obtain ⟨hsub, hpf_props⟩ := cofactor_primeFactors_subset hn hprimes
    set M := (1 + q ^ n.factorization q) / 2
    rcases trichotomy_of_ge_two (M := M) (by omega) with hprime | hpow | hcomp
    · have hM_ne_q : M ≠ q := ne_of_gt hq_lt_M
      exact hA1 n hn hgt1 hsum hcard_le q hq hq3 hqn heven he2 hq2dvd
        hprime h2M hq_lt_M hM4 hMdvd_odd hM_ne_q
    · obtain ⟨r, t, hrp, ht2, hM_eq, hrM⟩ := hpow
      obtain ⟨_, hr4, hrq⟩ := hprimes r hrp hrM
      have hr2 : r ≠ 2 := by omega
      have hrt_eq : 2 * r ^ t = 1 + q ^ n.factorization q := by rw [← hM_eq]; exact h2M
      have hrt_dvd : r ^ t ∣ n / 2 ^ padicValNat 2 n := by rw [← hM_eq]; exact hMdvd_odd
      exact hA2 n hn hgt2 hsum hcard_le q hq hq3 hqn heven he2 hq2dvd
        ⟨r, t, hrp, ht2, hM_eq, hrt_eq, hrt_dvd, hr4, hrq, hr2⟩
    · obtain ⟨hcard2, r₀, hr₀_mem, hr₀_le, hr₀_dvdM⟩ := hcomp
      have hq_erase : q ∈ n.primeFactors.erase 2 :=
        Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩⟩
      have hcard_erase : ((n.primeFactors.erase 2).erase q).card + 1 =
          (n.primeFactors.erase 2).card := Finset.card_erase_add_one hq_erase
      have hM_card_le : M.primeFactors.card ≤ padicValNat 2 n := by
        have hle := Finset.card_le_card hsub
        omega
      have hr₀_dvd_odd : r₀ ^ M.factorization r₀ ∣ n / 2 ^ padicValNat 2 n :=
        dvd_trans hr₀_dvdM hMdvd_odd
      exact hA3 n hn hgt3 hsum hcard_le q hq hq3 hqn heven he2 hq2dvd
        h2M hM4 hMdvd_odd hcard2 hsub hM_card_le hpf_props
        ⟨r₀, hr₀_mem, hr₀_le, hr₀_dvd_odd⟩

end OMA.R_Erdos1052_erdos_1052_R5_H2_R2_H2_R1
