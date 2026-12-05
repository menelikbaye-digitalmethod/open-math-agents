import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R5.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R5.H2.R3.H2

/-!
# Prime vs. Composite Cofactor Dichotomy and `1 (mod 4)` Factorization for Even-Exponent Primes

Reduces `Erdos1052.erdos_1052.R5.H2.R3.H2` (linear prime bound `q ≤ 2 * v_2(n)` for even-exponent
repeated odd primes `5 ≤ q`, `2 ≤ v_q(n)`, `Even (v_q(n))`) by establishing unconditionally for
the odd half-cofactor `M := (1 + q ^ n.factorization q) / 2`:

1. **Exact arithmetic and divisibility invariants**:
   `2 * M = 1 + q ^ n.factorization q`, `M % 4 = 1` (hence `Odd M`), `13 ≤ M`, `q < M`,
   `M ∣ n`, and `Nat.Coprime M (6 * q)`.
2. **Quadratic-reciprocity (`1 mod 4`) characterization of all prime factors of `M`**:
   since `n.factorization q = 2 * m` is even, every prime `p ∈ M.primeFactors` satisfies
   `p ∣ 1 + (q ^ m) ^ 2`, so `-1` is a square in `ZMod p`, forcing `p % 4 = 1`, `5 ≤ p`,
   `p ∈ n.primeFactors`, and `p ≠ q` (and in particular `2 ≤ ω_odd(n)`).
3. **Prime vs. composite dichotomy on `M = (1 + q ^ n.factorization q) / 2`**:
   - `H1` (`M.Prime`): `M` is itself a strictly larger `1 (mod 4)` prime factor of `n`
     (`13 ≤ M`, `q < M`, `M ∈ n.primeFactors`, `Nat.Coprime M (6 * q)`).
   - `H2` (`¬ M.Prime`): `25 ≤ M`, every prime factor `p ∈ M.primeFactors` satisfies
     `p % 4 = 1 ∧ 5 ≤ p ∧ p ∈ n.primeFactors ∧ p ≠ q`, and `M` admits an explicit nontrivial
     factorization `M = r * s` with `r.Prime`, `5 ≤ r`, `r % 4 = 1`, `r ≤ s`,
     `r ∈ n.primeFactors`, `r ≠ q`, and `s ∣ n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1

open Finset
open scoped BigOperators

/-- Linear prime bound `q ≤ 2 * v_2(n)` for even-exponent repeated odd primes `5 ≤ q` whose
odd half-cofactor `M = (1 + q ^ v_q(n)) / 2` is prime (carrying `13 ≤ M`, `q < M`, `M % 4 = 1`,
`Odd M`, `M ∣ n`, `M ∈ n.primeFactors`, `Nat.Coprime M (6 * q)`, and `2 * M = 1 + q ^ v_q(n)`). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 2 ≤ n.factorization q → Even (n.factorization q) →
      (1 + q ^ n.factorization q) % 8 = 2 → ¬ 3 ∣ 1 + q ^ n.factorization q →
      ((1 + q ^ n.factorization q) / 2).Prime →
      2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q →
      13 ≤ (1 + q ^ n.factorization q) / 2 →
      q < (1 + q ^ n.factorization q) / 2 →
      ((1 + q ^ n.factorization q) / 2) % 4 = 1 →
      Odd ((1 + q ^ n.factorization q) / 2) →
      (1 + q ^ n.factorization q) / 2 ∣ n →
      (1 + q ^ n.factorization q) / 2 ∈ n.primeFactors →
      Nat.Coprime ((1 + q ^ n.factorization q) / 2) (6 * q) →
      q ≤ 2 * padicValNat 2 n

/-- Linear prime bound `q ≤ 2 * v_2(n)` for even-exponent repeated odd primes `5 ≤ q` whose
odd half-cofactor `M = (1 + q ^ v_q(n)) / 2` is composite (carrying `25 ≤ M`, `q < M`,
`M % 4 = 1`, `Odd M`, `M ∣ n`, `Nat.Coprime M (6 * q)`, the `1 (mod 4)` prime-factor
characterization of `M.primeFactors`, and an explicit factorization `r * s = M` with
`r.Prime`, `5 ≤ r`, `r % 4 = 1`, `r ≤ s`, `r ∈ n.primeFactors`, `r ≠ q`, and `s ∣ n`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 2 ≤ n.factorization q → Even (n.factorization q) →
      (1 + q ^ n.factorization q) % 8 = 2 → ¬ 3 ∣ 1 + q ^ n.factorization q →
      ¬ ((1 + q ^ n.factorization q) / 2).Prime →
      2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q →
      25 ≤ (1 + q ^ n.factorization q) / 2 →
      q < (1 + q ^ n.factorization q) / 2 →
      ((1 + q ^ n.factorization q) / 2) % 4 = 1 →
      Odd ((1 + q ^ n.factorization q) / 2) →
      (1 + q ^ n.factorization q) / 2 ∣ n →
      Nat.Coprime ((1 + q ^ n.factorization q) / 2) (6 * q) →
      (∀ p ∈ ((1 + q ^ n.factorization q) / 2).primeFactors,
        p % 4 = 1 ∧ 5 ≤ p ∧ p ∈ n.primeFactors ∧ p ≠ q) →
      (∃ r s : ℕ, r.Prime ∧ 5 ≤ r ∧ r % 4 = 1 ∧ r ≤ s ∧
        r * s = (1 + q ^ n.factorization q) / 2 ∧
        r ∈ n.primeFactors ∧ r ≠ q ∧ s ∣ n) →
      q ≤ 2 * padicValNat 2 n

lemma two_mul_half_one_add_pow {q e : ℕ} (hmod8 : (1 + q ^ e) % 8 = 2) :
    2 * ((1 + q ^ e) / 2) = 1 + q ^ e := by
  omega

lemma half_one_add_pow_mod_four {q e : ℕ} (hmod8 : (1 + q ^ e) % 8 = 2) :
    ((1 + q ^ e) / 2) % 4 = 1 := by
  omega

lemma odd_half_one_add_pow {q e : ℕ} (hmod8 : (1 + q ^ e) % 8 = 2) :
    Odd ((1 + q ^ e) / 2) := by
  rw [Nat.odd_iff]
  omega

lemma thirteen_le_half_one_add_pow {q e : ℕ} (hq5 : 5 ≤ q) (he2 : 2 ≤ e) :
    13 ≤ (1 + q ^ e) / 2 := by
  have hq2 : 25 ≤ q ^ 2 := by nlinarith
  have hpow : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he2
  omega

lemma lt_half_one_add_pow {q e : ℕ} (hq5 : 5 ≤ q) (he2 : 2 ≤ e) :
    q < (1 + q ^ e) / 2 := by
  have hq2 : 2 * q < q ^ 2 := by nlinarith
  have hpow : q ^ 2 ≤ q ^ e := Nat.pow_le_pow_right (by omega) he2
  omega

lemma half_one_add_pow_dvd {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hqn : q ∣ n)
    (hmod8 : (1 + q ^ n.factorization q) % 8 = 2) :
    (1 + q ^ n.factorization q) / 2 ∣ n := by
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
  have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.2.ne'⟩
  have hfac_dvd : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← hbal]
    exact Finset.dvd_prod_of_mem _ hqm
  have h2mul : 2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q :=
    two_mul_half_one_add_pow hmod8
  rw [← h2mul] at hfac_dvd
  exact (mul_dvd_mul_iff_left (by norm_num : (2 : ℕ) ≠ 0)).mp hfac_dvd

lemma coprime_half_one_add_pow_six_mul {q e : ℕ}
    (he2 : 2 ≤ e) (hmod8 : (1 + q ^ e) % 8 = 2) (hnot3 : ¬ 3 ∣ 1 + q ^ e) :
    Nat.Coprime ((1 + q ^ e) / 2) (6 * q) := by
  refine Nat.coprime_of_dvd fun p hp hpM hp6q => ?_
  have h2mul : 2 * ((1 + q ^ e) / 2) = 1 + q ^ e := two_mul_half_one_add_pow hmod8
  have hp_sum : p ∣ 1 + q ^ e := hpM.trans ⟨2, by rw [mul_comm, h2mul]⟩
  rcases hp.dvd_mul.mp hp6q with hp6 | hpq
  · have h6 : (6 : ℕ) = 2 * 3 := by norm_num
    rw [h6] at hp6
    rcases hp.dvd_mul.mp hp6 with hp2 | hp3
    · have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      subst hp_eq
      obtain ⟨t, ht⟩ := hpM
      omega
    · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
      subst hp_eq
      exact hnot3 hp_sum
  · have hq_pow : q ∣ q ^ e := dvd_pow_self q (by omega)
    have hp_pow : p ∣ q ^ e := hpq.trans hq_pow
    have hp1 : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_sum hp_pow
      simpa [Nat.add_sub_cancel] using hsub
    exact hp.not_dvd_one hp1

lemma prime_dvd_one_add_even_pow_mod_four {q e p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (he : Even e) (hdvd : p ∣ 1 + q ^ e) :
    p % 4 = 1 := by
  obtain ⟨m, rfl⟩ := he
  have : Fact p.Prime := ⟨hp⟩
  have hpow : q ^ (m + m) = (q ^ m) ^ 2 := by rw [← pow_mul, mul_two]
  rw [hpow] at hdvd
  have hz : ((1 + (q ^ m) ^ 2 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at hz
  have hsq : ((q : ZMod p) ^ m) ^ 2 = -1 := by
    calc ((q : ZMod p) ^ m) ^ 2 = (1 + ((q : ZMod p) ^ m) ^ 2) - 1 := by ring
      _ = 0 - 1 := by rw [hz]
      _ = -1 := by ring
  have hne3 : p % 4 ≠ 3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hsq
  have hodd : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨t, ht⟩ := hodd
  omega

lemma mem_primeFactors_half_one_add_pow {n q p : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hqn : q ∣ n)
    (he2 : 2 ≤ n.factorization q) (hev : Even (n.factorization q))
    (hmod8 : (1 + q ^ n.factorization q) % 8 = 2) (hnot3 : ¬ 3 ∣ 1 + q ^ n.factorization q)
    (hpm : p ∈ ((1 + q ^ n.factorization q) / 2).primeFactors) :
    p % 4 = 1 ∧ 5 ≤ p ∧ p ∈ n.primeFactors ∧ p ≠ q := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  have hpM : p ∣ (1 + q ^ n.factorization q) / 2 := Nat.dvd_of_mem_primeFactors hpm
  have h2mul : 2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q :=
    two_mul_half_one_add_pow hmod8
  have hp_sum : p ∣ 1 + q ^ n.factorization q := hpM.trans ⟨2, by rw [mul_comm, h2mul]⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨t, ht⟩ := hpM
    omega
  have hp_mod4 : p % 4 = 1 := prime_dvd_one_add_even_pow_mod_four hp hp2 hev hp_sum
  have hp5 : 5 ≤ p := by
    have h2le : 2 ≤ p := hp.two_le
    omega
  have hpn : p ∣ n := hpM.trans (half_one_add_pow_dvd hn hq hqn hmod8)
  have hp_mem_n : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hpq : p ≠ q := by
    intro h
    rw [h] at hpM
    have hcop : Nat.Coprime ((1 + q ^ n.factorization q) / 2) (6 * q) :=
      coprime_half_one_add_pow_six_mul he2 hmod8 hnot3
    have hq6q : q ∣ 6 * q := dvd_mul_left q 6
    exact hq.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpM hq6q)
  exact ⟨hp_mod4, hp5, hp_mem_n, hpq⟩

lemma composite_half_one_add_pow_factorization {n q : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime) (hq5 : 5 ≤ q) (hqn : q ∣ n)
    (he2 : 2 ≤ n.factorization q) (hev : Even (n.factorization q))
    (hmod8 : (1 + q ^ n.factorization q) % 8 = 2) (hnot3 : ¬ 3 ∣ 1 + q ^ n.factorization q)
    (hnp : ¬ ((1 + q ^ n.factorization q) / 2).Prime) :
    25 ≤ (1 + q ^ n.factorization q) / 2 ∧
    ∃ r s : ℕ, r.Prime ∧ 5 ≤ r ∧ r % 4 = 1 ∧ r ≤ s ∧
      r * s = (1 + q ^ n.factorization q) / 2 ∧
      r ∈ n.primeFactors ∧ r ≠ q ∧ s ∣ n := by
  have hM13 : 13 ≤ (1 + q ^ n.factorization q) / 2 := thirteen_le_half_one_add_pow hq5 he2
  have hMn : (1 + q ^ n.factorization q) / 2 ∣ n := half_one_add_pow_dvd hn hq hqn hmod8
  let M := (1 + q ^ n.factorization q) / 2
  have hrp : M.minFac.Prime := Nat.minFac_prime (by omega)
  have hrM : M.minFac ∣ M := Nat.minFac_dvd M
  have hr_mem_M : M.minFac ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hrp, hrM, by omega⟩
  obtain ⟨hr_mod4, hr5, hr_mem_n, hrq⟩ :=
    mem_primeFactors_half_one_add_pow hn hq hqn he2 hev hmod8 hnot3 hr_mem_M
  have hsq : M.minFac ^ 2 ≤ M := Nat.minFac_sq_le_self (by omega) hnp
  let s := M / M.minFac
  have hmul : M.minFac * s = M := Nat.mul_div_cancel' hrM
  have hr_le_s : M.minFac ≤ s := by nlinarith
  have hM25 : 25 ≤ M := by nlinarith
  have hsM : s ∣ M := ⟨M.minFac, by rw [mul_comm, hmul]⟩
  have hsn : s ∣ n := hsM.trans hMn
  exact ⟨hM25, M.minFac, s, hrp, hr5, hr_mod4, hr_le_s, hmul, hr_mem_n, hrq, hsn⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R3.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max A1 A2, fun n hn hgt hseed hcard q hq hq5 hqn he2 hev hmod8 hnot3 => ?_⟩
  have ha1 : A1 < padicValNat 2 n := lt_of_le_of_lt (le_max_left A1 A2) hgt
  have ha2 : A2 < padicValNat 2 n := lt_of_le_of_lt (le_max_right A1 A2) hgt
  have h2mul : 2 * ((1 + q ^ n.factorization q) / 2) = 1 + q ^ n.factorization q :=
    two_mul_half_one_add_pow hmod8
  have h13 : 13 ≤ (1 + q ^ n.factorization q) / 2 := thirteen_le_half_one_add_pow hq5 he2
  have hqlt : q < (1 + q ^ n.factorization q) / 2 := lt_half_one_add_pow hq5 he2
  have hmod4 : ((1 + q ^ n.factorization q) / 2) % 4 = 1 := half_one_add_pow_mod_four hmod8
  have hodd : Odd ((1 + q ^ n.factorization q) / 2) := odd_half_one_add_pow hmod8
  have hMn : (1 + q ^ n.factorization q) / 2 ∣ n := half_one_add_pow_dvd hn hq hqn hmod8
  have hcop : Nat.Coprime ((1 + q ^ n.factorization q) / 2) (6 * q) :=
    coprime_half_one_add_pow_six_mul he2 hmod8 hnot3
  by_cases hMp : ((1 + q ^ n.factorization q) / 2).Prime
  · have hMmem : (1 + q ^ n.factorization q) / 2 ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hMp, hMn, hn.2.ne'⟩
    exact hA1 n hn ha1 hseed hcard q hq hq5 hqn he2 hev hmod8 hnot3
      hMp h2mul h13 hqlt hmod4 hodd hMn hMmem hcop
  · obtain ⟨h25, hfac⟩ :=
      composite_half_one_add_pow_factorization hn hq hq5 hqn he2 hev hmod8 hnot3 hMp
    have hpf : ∀ p ∈ ((1 + q ^ n.factorization q) / 2).primeFactors,
        p % 4 = 1 ∧ 5 ≤ p ∧ p ∈ n.primeFactors ∧ p ≠ q :=
      fun p hp => mem_primeFactors_half_one_add_pow hn hq hqn he2 hev hmod8 hnot3 hp
    exact hA2 n hn ha2 hseed hcard q hq hq5 hqn he2 hev hmod8 hnot3
      hMp h2mul h25 hqlt hmod4 hodd hMn hcop hpf hfac

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H2_R1
