import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.NormNum.Prime

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H3.R1
-- Credit: @CodeWhale44 (Jared Whalen, research direction). Codex developed and formalized the proof.
-- The two large factors of 65537^256+1 were located in FactorDB and are certified below.
-- Uses the upstream unitary product identity and its odd-multiple divisibility lemma.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 512 = 256 →
    (∀ d ∈ ({3, 5, 23, 71} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    32 ∣ n.factorization 2478250459649 → 32 ∣ n.factorization 9113387193240421672340993 →
    S = {65537, 2478250459649, 9113387193240421672340993} →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 512 = 256 →
    (∀ d ∈ ({3, 5, 23, 71} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    32 ∣ n.factorization 2478250459649 → 32 ∣ n.factorization 9113387193240421672340993 →
    {65537, 2478250459649, 9113387193240421672340993} ⊆ S → 4 ≤ S.card →
    padicValNat 2 n ≤ A

theorem fast_power {m : ℕ} (b : ZMod (m+1)) (k : ℕ) :
    b ^ k = npowBinRecAuto k b := by
  change npowRecAuto k b = _
  rw [npowRec_eq_npowBinRec]

private theorem prime_427327 : Nat.Prime 427327 := by
  apply lucas_primality _ (3 : ZMod 427327)
  · rw [fast_power (m := 427326)]; decide +kernel
  · intro q hq hd
    have hf : 427327 - 1 = (2:ℕ)^1 * (3:ℕ)^1 * (67:ℕ)^1 * (1063:ℕ)^1 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with part | last
    · rcases hq.dvd_mul.mp part with part | last
      · rcases hq.dvd_mul.mp part with part | last
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow part)
          subst q
          rw [fast_power (m := 427326)]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow last)
          subst q
          rw [fast_power (m := 427326)]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67)).mp (hq.dvd_of_dvd_pow last)
        subst q
        rw [fast_power (m := 427326)]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 1063)).mp (hq.dvd_of_dvd_pow last)
      subst q
      rw [fast_power (m := 427326)]; decide +kernel

private theorem prime_2478250459649 : Nat.Prime 2478250459649 := by
  apply lucas_primality _ (3 : ZMod 2478250459649)
  · rw [fast_power (m := 2478250459648)]; decide +kernel
  · intro q hq hd
    have hf : 2478250459649 - 1 = (2:ℕ)^9 * (47:ℕ)^1 * (241:ℕ)^1 * (427327:ℕ)^1 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with part | last
    · rcases hq.dvd_mul.mp part with part | last
      · rcases hq.dvd_mul.mp part with part | last
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow part)
          subst q
          rw [fast_power (m := 2478250459648)]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 47)).mp (hq.dvd_of_dvd_pow last)
          subst q
          rw [fast_power (m := 2478250459648)]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 241)).mp (hq.dvd_of_dvd_pow last)
        subst q
        rw [fast_power (m := 2478250459648)]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime_427327 : Nat.Prime 427327)).mp (hq.dvd_of_dvd_pow last)
      subst q
      rw [fast_power (m := 2478250459648)]; decide +kernel

private theorem prime_59539 : Nat.Prime 59539 := by
  apply lucas_primality _ (2 : ZMod 59539)
  · rw [fast_power (m := 59538)]; decide +kernel
  · intro q hq hd
    have hf : 59539 - 1 = (2:ℕ)^1 * (3:ℕ)^1 * (9923:ℕ)^1 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with part | last
    · rcases hq.dvd_mul.mp part with part | last
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow part)
        subst q
        rw [fast_power (m := 59538)]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow last)
        subst q
        rw [fast_power (m := 59538)]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 9923)).mp (hq.dvd_of_dvd_pow last)
      subst q
      rw [fast_power (m := 59538)]; decide +kernel

private theorem prime_333894713 : Nat.Prime 333894713 := by
  apply lucas_primality _ (3 : ZMod 333894713)
  · rw [fast_power (m := 333894712)]; decide +kernel
  · intro q hq hd
    have hf : 333894713 - 1 = (2:ℕ)^3 * (701:ℕ)^1 * (59539:ℕ)^1 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with part | last
    · rcases hq.dvd_mul.mp part with part | last
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow part)
        subst q
        rw [fast_power (m := 333894712)]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 701)).mp (hq.dvd_of_dvd_pow last)
        subst q
        rw [fast_power (m := 333894712)]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime_59539 : Nat.Prime 59539)).mp (hq.dvd_of_dvd_pow last)
      subst q
      rw [fast_power (m := 333894712)]; decide +kernel

private theorem prime_170376455202511 : Nat.Prime 170376455202511 := by
  apply lucas_primality _ (12 : ZMod 170376455202511)
  · rw [fast_power (m := 170376455202510)]; decide +kernel
  · intro q hq hd
    have hf : 170376455202511 - 1 = (2:ℕ)^1 * (3:ℕ)^1 * (5:ℕ)^1 * (73:ℕ)^1 * (233:ℕ)^1 * (333894713:ℕ)^1 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with part | last
    · rcases hq.dvd_mul.mp part with part | last
      · rcases hq.dvd_mul.mp part with part | last
        · rcases hq.dvd_mul.mp part with part | last
          · rcases hq.dvd_mul.mp part with part | last
            · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow part)
              subst q
              rw [fast_power (m := 170376455202510)]; decide +kernel
            · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow last)
              subst q
              rw [fast_power (m := 170376455202510)]; decide +kernel
          · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow last)
            subst q
            rw [fast_power (m := 170376455202510)]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 73)).mp (hq.dvd_of_dvd_pow last)
          subst q
          rw [fast_power (m := 170376455202510)]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 233)).mp (hq.dvd_of_dvd_pow last)
        subst q
        rw [fast_power (m := 170376455202510)]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime_333894713 : Nat.Prime 333894713)).mp (hq.dvd_of_dvd_pow last)
      subst q
      rw [fast_power (m := 170376455202510)]; decide +kernel

private theorem prime_15333880968225991 : Nat.Prime 15333880968225991 := by
  apply lucas_primality _ (12 : ZMod 15333880968225991)
  · rw [fast_power (m := 15333880968225990)]; decide +kernel
  · intro q hq hd
    have hf : 15333880968225991 - 1 = (2:ℕ)^1 * (3:ℕ)^2 * (5:ℕ)^1 * (170376455202511:ℕ)^1 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with part | last
    · rcases hq.dvd_mul.mp part with part | last
      · rcases hq.dvd_mul.mp part with part | last
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow part)
          subst q
          rw [fast_power (m := 15333880968225990)]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow last)
          subst q
          rw [fast_power (m := 15333880968225990)]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp (hq.dvd_of_dvd_pow last)
        subst q
        rw [fast_power (m := 15333880968225990)]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime_170376455202511 : Nat.Prime 170376455202511)).mp (hq.dvd_of_dvd_pow last)
      subst q
      rw [fast_power (m := 15333880968225990)]; decide +kernel

private theorem prime_9113387193240421672340993 : Nat.Prime 9113387193240421672340993 := by
  apply lucas_primality _ (3 : ZMod 9113387193240421672340993)
  · rw [fast_power (m := 9113387193240421672340992)]; decide +kernel
  · intro q hq hd
    have hf : 9113387193240421672340993 - 1 = (2:ℕ)^9 * (37:ℕ)^1 * (137:ℕ)^1 * (229:ℕ)^1 * (15333880968225991:ℕ)^1 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with part | last
    · rcases hq.dvd_mul.mp part with part | last
      · rcases hq.dvd_mul.mp part with part | last
        · rcases hq.dvd_mul.mp part with part | last
          · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow part)
            subst q
            rw [fast_power (m := 9113387193240421672340992)]; decide +kernel
          · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 37)).mp (hq.dvd_of_dvd_pow last)
            subst q
            rw [fast_power (m := 9113387193240421672340992)]; decide +kernel
        · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 137)).mp (hq.dvd_of_dvd_pow last)
          subst q
          rw [fast_power (m := 9113387193240421672340992)]; decide +kernel
      · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 229)).mp (hq.dvd_of_dvd_pow last)
        subst q
        rw [fast_power (m := 9113387193240421672340992)]; decide +kernel
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (prime_15333880968225991 : Nat.Prime 15333880968225991)).mp (hq.dvd_of_dvd_pow last)
      subst q
      rw [fast_power (m := 9113387193240421672340992)]; decide +kernel

-- Odd-multiple lemma from the parallel R1.H2.R1.H1.R1 reduction.
private theorem one_add_pow_dvd_of_odd_mul {z e0 e : ℕ} (h : e % (2 * e0) = e0) :
    1 + z ^ e0 ∣ 1 + z ^ e := by
  obtain ⟨t, rfl⟩ : ∃ t, e = e0 * (2 * t + 1) := ⟨e / (2 * e0), by
    have := Nat.div_add_mod e (2 * e0)
    rw [h] at this
    linarith [this]⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (z ^ e0) 1 (n := 2 * t + 1) ⟨t, rfl⟩
  rw [one_pow, ← pow_mul] at hd
  simpa [add_comm] using hd


private theorem component_dvd {n b c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b ∈ n.primeFactors) (hc : Nat.Coprime c 2) (hd : c ∣ 1 + b ^ n.factorization b) : c ∣ n := by
  have h := hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hb)
  rw [prod_eq_two_mul hn] at h
  exact hc.dvd_of_dvd_mul_left h

private theorem exclude_level {n b d c : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b ∈ n.primeFactors) (hc : Nat.Coprime c 2) (forbidden : ¬ c ∣ n)
    (certificate : c ∣ 1 + b^d) : n.factorization b % (2*d) ≠ d := by
  intro he
  exact forbidden (component_dvd hn hb hc (certificate.trans (one_add_pow_dvd_of_odd_mul he)))

private theorem multiple32 {e : ℕ} (h0 : e % 2 ≠ 1) (h1 : e % 4 ≠ 2)
    (h2 : e % 8 ≠ 4) (h3 : e % 16 ≠ 8) (h4 : e % 32 ≠ 16) : 32 ∣ e := by omega

private theorem repeated {e : ℕ} (positive : 1 ≤ e) (multiple : 32 ∣ e) : 2 ≤ e := by omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hns S hS hfloor hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967 h80 hthin hlarge h8191 h7933 h16381 h19423 hsmall hsimple hnot ha hz hva he hve
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have hzdata := (hS 65537).mp hz
  have zmem := mem hzdata.1 ((dvd_pow_self 65537 (by decide : 2 ≠ 0)).trans hzdata.2.2)
  have seed := one_add_pow_dvd_of_odd_mul (z := 65537) (e0 := 256) he
  have no25 : ¬ 25 ∣ n := by
    intro h
    have f := (hfloor 5 ((hS 5).mpr ⟨by decide,by decide,h⟩)).1
    exact (by decide : ¬ 128 ≤ 5) f
  have no13 : ¬ 13 ∣ n := by
    intro h
    have f := hsmall 13 (by norm_num) h (by decide)
    norm_num at f
  have no17 : ¬ 17 ∣ n := by
    intro h
    have f := hsmall 17 (by norm_num) h (by decide)
    norm_num at f
  have no97 : ¬ 97 ∣ n := by
    intro h
    have f := hsmall 97 (by norm_num) h (by decide)
    norm_num at f
  have no163 : ¬ 163 ∣ n := by
    intro h
    have f := hsmall 163 (by norm_num) h (by decide)
    norm_num at f
  have no241 : ¬ 241 ∣ n := by
    intro h
    have f := hsmall 241 (by norm_num) h (by decide)
    norm_num at f
  have no257 : ¬ 257 ∣ n := by
    intro h
    have f := hsmall 257 (by norm_num) h (by decide)
    norm_num at f
  have no313 : ¬ 313 ∣ n := by
    intro h
    have f := hsmall 313 (by norm_num) h (by decide)
    norm_num at f
  have div1 : 2478250459649 ∣ n := component_dvd hn zmem (by decide) ((show 2478250459649 ∣ 1 + 65537^256 by decide +kernel).trans seed)
  have mem1 := mem prime_2478250459649 div1
  have level1 : 32 ∣ n.factorization 2478250459649 := by
    apply multiple32
    · exact exclude_level (d := 1) hn mem1 (by decide) no163 (by decide +kernel)
    · exact exclude_level (d := 2) hn mem1 (by decide) no313 (by decide +kernel)
    · exact exclude_level (d := 4) hn mem1 (by decide) no17 (by decide +kernel)
    · exact exclude_level (d := 8) hn mem1 (by decide) no97 (by decide +kernel)
    · exact exclude_level (d := 16) hn mem1 (by decide) no257 (by decide +kernel)
  have pos1 := (prime_2478250459649.pow_dvd_iff_le_factorization (k := 1) hn.2.ne').mp (by simpa using div1)
  have rep1 : 2478250459649 ∈ S := (hS _).mpr ⟨prime_2478250459649, by decide,
    (prime_2478250459649.pow_dvd_iff_le_factorization hn.2.ne').mpr (repeated pos1 level1)⟩
  have div2 : 9113387193240421672340993 ∣ n := component_dvd hn zmem (by decide) ((show 9113387193240421672340993 ∣ 1 + 65537^256 by decide +kernel).trans seed)
  have mem2 := mem prime_9113387193240421672340993 div2
  have level2 : 32 ∣ n.factorization 9113387193240421672340993 := by
    apply multiple32
    · exact exclude_level (d := 1) hn mem2 (by decide) no13 (by decide +kernel)
    · exact exclude_level (d := 2) hn mem2 (by decide) no25 (by decide +kernel)
    · exact exclude_level (d := 4) hn mem2 (by decide) no17 (by decide +kernel)
    · exact exclude_level (d := 8) hn mem2 (by decide) no241 (by decide +kernel)
    · exact exclude_level (d := 16) hn mem2 (by decide) no97 (by decide +kernel)
  have pos2 := (prime_9113387193240421672340993.pow_dvd_iff_le_factorization (k := 1) hn.2.ne').mp (by simpa using div2)
  have rep2 : 9113387193240421672340993 ∈ S := (hS _).mpr ⟨prime_9113387193240421672340993, by decide,
    (prime_9113387193240421672340993.pow_dvd_iff_le_factorization hn.2.ne').mpr (repeated pos2 level2)⟩
  have sub : {65537, 2478250459649, 9113387193240421672340993} ⊆ S := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> assumption
  by_cases eq : S = {65537, 2478250459649, 9113387193240421672340993}
  · exact (hA n hn hns S hS hfloor hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967 h80 hthin hlarge h8191 h7933 h16381 h19423 hsmall hsimple hnot ha hz hva he hve level1 level2 eq).trans (le_max_left _ _)
  · have strict := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, Ne.symm eq⟩)
    have count : ({65537, 2478250459649, 9113387193240421672340993} : Finset ℕ).card = 3 := by decide
    rw [count] at strict
    exact (hB n hn hns S hS hfloor hprod h4 h3 h5 h7 h19 hall h16 h64 h31 h223 h607 h3967 h80 hthin hlarge h8191 h7933 h16381 h19423 hsmall hsimple hnot ha hz hva he hve level1 level2 sub strict).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
