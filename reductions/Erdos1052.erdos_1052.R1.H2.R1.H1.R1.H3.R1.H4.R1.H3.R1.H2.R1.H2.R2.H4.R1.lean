import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H4.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H4
-- Credit: @q1003107576-commits

/-!
Orthogonal 4-way reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R2.H4.R1`.

Splits the 2-adic valuation of `16 ∣ n.factorization 65537` into four exhaustive branches:
- Branch H1 (`e % 32 = 16`): produces a companion prime `r ∣ 65537^16 + 1` with `32 ∣ r - 1`
  and upgrades `r ∈ S ∧ 3 ≤ S.card` via the sharpened sparse-kernel exclusion whenever `r % 3 = 2`.
- Branch H2 (`e % 64 = 32`): upgrades `3 ≤ S.card` and 65537-adic excess `≥ 31`, proves
  `2 ∣ n.factorization 1409` and `¬ 1409 ∣ 2^a + 1`, and derives an LTE second supplier for `1409`.
- Branch H3 (`e % 128 = 64`): cascades `2689 ∈ S ∨ (e_2689 = 1 ∧ 5 ∈ S ∧ 269 ∈ S)`, upgrades
  `5 ≤ S.card` unconditionally and 65537-adic excess `≥ 63`, proves `¬ 641, 21377 ∣ 2^a + 1`, and
  derives LTE second-supplier witnesses for both `641` and `21377`.
- Branch H4 (`128 ∣ e`): upgrades 65537-adic excess `≥ 127` and produces an infinite 2-adic
  companion prime `r ∣ 65537^(2^t) + 1` with `2^(t+1) ∣ r - 1` for all `t ≥ 7` (upgrading
  `r ∈ S ∧ 3 ≤ S.card` whenever `r % 3 = 2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H4_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1
  (fact_pos cop2 dvd_of_dvd_two_mul dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2
  (lprime_1409 lprime_2689 lprime_21377 card_ge_three_of_two_large
   fermat_four_excess second_supplier_of_val_one dvd_pow_add_one_of_zmod
   not_sq_dvd_pow_add_one_of_zmod)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (3 ≤ S.card ∨ 5 ∈ S ∨ 7 ∈ S ∨ 11 ∈ S ∨ 13 ∈ S) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 15 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 32 = 16 →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ∣ 65537 ^ 16 + 1 ∧ 32 ∣ r - 1 ∧
      (r % 3 = 2 → r ∈ S ∧ 3 ≤ S.card)) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 31 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 64 = 32 →
    1409 ∈ S ∧ 2 ∣ n.factorization 1409 ∧ ¬ 1409 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 1409 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 1409 ∧ r ≠ 65537 ∧ 1409 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 5 ≤ S.card →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 63 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    n.factorization 65537 % 128 = 64 →
    641 ∈ S ∧ 21377 ∈ S ∧ 2689 ∣ n ∧ (2689 ∈ S ∨ (n.factorization 2689 = 1 ∧ 5 ∈ S ∧ 269 ∈ S)) ∧
      2 ∣ n.factorization 641 ∧ 2 ∣ n.factorization 21377 ∧
      ¬ 641 ∣ 2 ^ padicValNat 2 n + 1 ∧ ¬ 21377 ∣ 2 ^ padicValNat 2 n + 1 →
    (¬ 641 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 641 ∧ r ≠ 65537 ∧ 641 ∣ 1 + r ^ n.factorization r) →
    (¬ 21377 ∣ n.factorization 65537 →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 21377 ∧ r ≠ 65537 ∧ 21377 ∣ 1 + r ^ n.factorization r) →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (3 ≤ S.card ∨ 5 ∈ S ∨ 7 ∈ S ∨ 11 ∈ S ∨ 13 ∈ S) →
    ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50) →
    ¬ 3 ∣ n → 144 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 32 = 16 → ¬ 65537 ∣ padicValNat 2 n → 65537 ∈ S →
    padicValNat 65537 (2 ^ padicValNat 2 n + 1) = 1 →
    (∃ q ∈ n.primeFactors, q ∉ S ∧ n.factorization q = 1 ∧
      q % 393222 = 262147 ∧ 262147 ≤ q ∧ 65537 ∣ 1 + q ∧
      (65537 ^ 127 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r)) →
    128 ∣ n.factorization 65537 →
    (∀ t u, 7 ≤ t → Odd u → n.factorization 65537 = 2 ^ t * u →
      ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ∣ 65537 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 ∧
        (r % 3 = 2 → r ∈ S ∧ 3 ≤ S.card)) →
    padicValNat 2 n ≤ A

-- Section 1. Helper lemmas.

lemma not_dvd_two_pow_add_one_of_mod32_eq_16 {a p t : ℕ} (ha : a % 32 = 16)
    (hp : p.Prime) (hp2 : p ≠ 2)
    (h64 : (2 : ZMod p) ^ (64 * t) = 1) (h32 : (2 : ZMod p) ^ (32 * t) = -1) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hdiv
  have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at h0
  have hneg : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left h0
  have hlhs : ((2 : ZMod p) ^ a) ^ (2 * t) = 1 := by
    rw [hneg, pow_mul, neg_one_sq, one_pow]
  set m := a / 32
  have haeq : a = 32 * m + 16 := by dsimp only [m]; omega
  have heq : a * (2 * t) = 64 * t * m + 32 * t := by rw [haeq]; ring
  have hrhs : ((2 : ZMod p) ^ a) ^ (2 * t) = -1 := by
    rw [← pow_mul, heq, pow_add, pow_mul, h64, one_pow, one_mul, h32]
  have h1neg : (1 : ZMod p) = -1 := hlhs.symm.trans hrhs
  have h2z : ((2 : ℕ) : ZMod p) = 0 := by
    calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
      _ = -1 + 1 := congrArg (· + (1 : ZMod p)) h1neg
      _ = 0 := by ring
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2z))

lemma companion_mem_S_card3 {n r : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hEven : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hsp : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50))
    (hFer : 65537 ∈ S)
    (hrpf : r ∈ n.primeFactors) (hr2 : r ≠ 2) (hr65 : r ≠ 65537)
    (h32 : 32 ∣ r - 1) (hr3 : r % 3 = 2) :
    r ∈ S ∧ 3 ≤ S.card := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hrpf
  have hr2_le := hrp.two_le
  have hr32 : 32 ≤ r - 1 := Nat.le_of_dvd (by omega) h32
  have hr33 : 33 ≤ r := by omega
  have hr_pos := fact_pos hrpf
  have hr_ev := hEven r hrpf hr3
  have hrS : r ∈ S := (hS r).mpr ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩
  have hrq : (33 : ℚ) ≤ r := by exact_mod_cast hr33
  have hterm : ((r : ℚ) ^ 2 + 1) / ((r : ℚ) * ((r : ℚ) - 4)) ≤ 1090 / 957 := by
    rw [div_le_iff₀ (by nlinarith)]
    have hfac : 0 ≤ ((r : ℚ) - 33) * (133 * (r : ℚ) + 29) := by nlinarith
    nlinarith
  have hfer_pos : (0 : ℚ) ≤ ((65537 : ℚ) ^ 2 + 1) / ((65537 : ℚ) * ((65537 : ℚ) - 4)) := by norm_num
  have hfer_bound : (1090 / 957 : ℚ) * (((65537 : ℚ) ^ 2 + 1) / ((65537 : ℚ) * ((65537 : ℚ) - 4))) ≤ 69 / 50 := by
    norm_num
  have hmul := mul_le_mul_of_nonneg_right hterm hfer_pos
  have hcard3 : 3 ≤ S.card :=
    card_ge_three_of_two_large hrS hFer hr65 (by omega) (by norm_num) (by linarith) hsp
  exact ⟨hrS, hcard3⟩

lemma fact_eq_one_of_not_mem_S {n p : ℕ} {S : Finset ℕ} (hn0 : n ≠ 0)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hppf : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) :
    n.factorization p = 1 := by
  have hp := Nat.prime_of_mem_primeFactors hppf
  have hpos := fact_pos hppf
  have hnot2 : ¬ 2 ≤ n.factorization p := fun he =>
    hpS ((hS p).mpr ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
  omega

lemma dvd_n_of_simple_dvd {n p q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n) (hppf : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hdvd : q ∣ 1 + p) : q ∣ n := by
  have hd : q ∣ 1 + p ^ n.factorization p := by simpa [hp1] using hdvd
  exact dvd_of_dvd_two_mul (cop2 hq hq2) (dvd_two_mul_of_src h hppf hd)

lemma mem_S_of_simple_dvd_mod3 {n p q : ℕ} {S : Finset ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hppf : p ∈ n.primeFactors) (hp1 : n.factorization p = 1)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q % 3 = 2) (hdvd : q ∣ 1 + p) : q ∈ S := by
  have hdn : q ∣ n := dvd_n_of_simple_dvd h hppf hp1 hq hq2 hdvd
  have hqpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hdn, h.2.ne'⟩
  have hpos := fact_pos hqpf
  have hev := hEven q hqpf hq3
  exact (hS q).mpr ⟨hq, hq2, (hq.pow_dvd_iff_le_factorization h.2.ne').mpr (by omega)⟩

lemma card_ge_five_of_mem {S : Finset ℕ} {a b c d e : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) : 5 ≤ S.card := by
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c, d, e} : Finset ℕ).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]),
      Finset.card_pair hde]
  simpa [hcard] using Finset.card_le_card hsub

lemma card_ge_five_of_four_large {S : Finset ℕ} {a b c d : ℕ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ha7 : 7 ≤ a) (hb7 : 7 ≤ b) (hc7 : 7 ≤ c) (hd7 : 7 ≤ d)
    (hprod : (((a : ℚ) ^ 2 + 1) / ((a : ℚ) * ((a : ℚ) - 6))) *
      ((((b : ℚ) ^ 2 + 1) / ((b : ℚ) * ((b : ℚ) - 6))) *
      ((((c : ℚ) ^ 2 + 1) / ((c : ℚ) * ((c : ℚ) - 6))) *
      (((d : ℚ) ^ 2 + 1) / ((d : ℚ) * ((d : ℚ) - 6))))) ≤ 69 / 50)
    (hnot : ¬ ((∀ z ∈ S, S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) ^ 2 + 1) / ((z : ℚ) * ((z : ℚ) - 2 - (S.card : ℚ)))) ≤ 69 / 50)) :
    5 ≤ S.card := by
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, c, d} : Finset ℕ).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]),
      Finset.card_pair hcd]
  have h4 : 4 ≤ S.card := by
    have := Finset.card_le_card hsub
    rwa [hcard4] at this
  by_contra hlt
  have hc4 : S.card = 4 := by omega
  have hSeq : S = {a, b, c, d} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hc4, hcard4])).symm
  apply hnot
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [hSeq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> omega
  · rw [hc4, hSeq, Finset.prod_insert (by simp [hab, hac, had]),
      Finset.prod_insert (by simp [hbc, hbd]), Finset.prod_pair hcd]
    have h1 : (a : ℚ) - 2 - (4 : ℕ) = (a : ℚ) - 6 := by push_cast; ring
    have h2' : (b : ℚ) - 2 - (4 : ℕ) = (b : ℚ) - 6 := by push_cast; ring
    have h3' : (c : ℚ) - 2 - (4 : ℕ) = (c : ℚ) - 6 := by push_cast; ring
    have h4' : (d : ℚ) - 2 - (4 : ℕ) = (d : ℚ) - 6 := by push_cast; ring
    rw [h1, h2', h3', h4']
    exact hprod

-- Section 2. Main theorem combining all four 2-adic branches of 16 | n.factorization 65537.

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2.H4 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4),
    fun n h S hS hsmallS hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1 hqEx he16 hmod32 hmod64 hcomp => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, (dvd_iff_padicValNat_ne_zero hn0).mpr (by omega), hn0⟩
  have h65pf : 65537 ∈ n.primeFactors := by
    obtain ⟨hp, _, hsq⟩ := (hS 65537).mp hFer
    exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 65537 (by norm_num)).trans hsq, hn0⟩
  obtain ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex15⟩ := hqEx
  have hq2 : q ≠ 2 := by omega
  have hq65 : q ≠ 65537 := fun heq => hqS (heq ▸ hFer)
  have h4cases : n.factorization 65537 % 32 = 16 ∨ n.factorization 65537 % 64 = 32 ∨
      n.factorization 65537 % 128 = 64 ∨ 128 ∣ n.factorization 65537 := by omega
  rcases h4cases with hc1 | hc2 | hc3 | hc4
  · -- Branch H1: e65 % 32 = 16
    have hu : Odd (n.factorization 65537 / 16) := ⟨n.factorization 65537 / 32, by omega⟩
    have he : n.factorization 65537 = 2 ^ 4 * (n.factorization 65537 / 16) := by omega
    obtain ⟨r, hrpf, hr2, hr65, hrd, h32⟩ := hcomp 4 (n.factorization 65537 / 16) le_rfl hu he
    have h32' : 32 ∣ r - 1 := h32
    have hrcomp : ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ∣ 65537 ^ 16 + 1 ∧ 32 ∣ r - 1 ∧
        (r % 3 = 2 → r ∈ S ∧ 3 ≤ S.card) :=
      ⟨r, hrpf, hr2, hr65, hrd, h32', fun hr3 => companion_mem_S_card3 h hS hEven hsp hFer hrpf hr2 hr65 h32' hr3⟩
    exact (h1 n h S hS hsmallS hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1
      ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex15⟩ hc1 hrcomp).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  · -- Branch H2: e65 % 64 = 32
    obtain ⟨h1409S, hcard3⟩ := hmod32 hc2
    have h1409pf : 1409 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 1409).mp h1409S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 1409 (by norm_num)).trans hsq, hn0⟩
    have h1409even : 2 ∣ n.factorization 1409 := Nat.dvd_of_mod_eq_zero (hEven 1409 h1409pf (by norm_num))
    have h1409not2 : ¬ 1409 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_two_pow_add_one_of_mod32_eq_16 (t := 11) ha32 lprime_1409 (by norm_num)
        (by reduce_mod_char) (by reduce_mod_char)
    have h1409sup : ¬ 1409 ∣ n.factorization 65537 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 1409 ∧ r ≠ 65537 ∧ 1409 ∣ 1 + r ^ n.factorization r :=
      second_supplier_of_val_one (d := 32) h lprime_1409 (by norm_num) (by norm_num) h2pf h65pf h1409pf
        ((lprime_1409.pow_dvd_iff_le_factorization hn0).mp ((hS 1409).mp h1409S).2.2)
        h1409not2 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 1985281) (c := 331115) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc2 (by norm_num)
    have hex31 : 65537 ^ 31 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r :=
      fermat_four_excess h h2pf h65pf hqpf hq2 hq65 hq1 hv1 (by omega)
    exact (h2 n h S hS hcard3 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1
      ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex31⟩ hc2 ⟨h1409S, h1409even, h1409not2⟩ h1409sup).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · -- Branch H3: e65 % 128 = 64
    obtain ⟨h641S, h21377S, h2689n, _⟩ := hmod64 hc3
    have h641pf : 641 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 641).mp h641S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 641 (by norm_num)).trans hsq, hn0⟩
    have h21377pf : 21377 ∈ n.primeFactors := by
      obtain ⟨hp, _, hsq⟩ := (hS 21377).mp h21377S
      exact Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self 21377 (by norm_num)).trans hsq, hn0⟩
    have h2689pf : 2689 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨lprime_2689, h2689n, hn0⟩
    have h641even : 2 ∣ n.factorization 641 := Nat.dvd_of_mod_eq_zero (hEven 641 h641pf (by norm_num))
    have h21377even : 2 ∣ n.factorization 21377 := Nat.dvd_of_mod_eq_zero (hEven 21377 h21377pf (by norm_num))
    have h641not2 : ¬ 641 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_two_pow_add_one_of_mod32_eq_16 (t := 1) ha32 (by norm_num) (by norm_num)
        (by reduce_mod_char) (by reduce_mod_char)
    have h21377not2 : ¬ 21377 ∣ 2 ^ padicValNat 2 n + 1 :=
      not_dvd_two_pow_add_one_of_mod32_eq_16 (t := 167) ha32 lprime_21377 (by norm_num)
        (by reduce_mod_char) (by reduce_mod_char)
    have h641sup : ¬ 641 ∣ n.factorization 65537 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 641 ∧ r ≠ 65537 ∧ 641 ∣ 1 + r ^ n.factorization r :=
      second_supplier_of_val_one (d := 64) h (by norm_num) (by norm_num) (by norm_num) h2pf h65pf h641pf
        (((by norm_num : Nat.Prime 641).pow_dvd_iff_le_factorization hn0).mp ((hS 641).mp h641S).2.2)
        h641not2 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 410881) (c := 124354) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc3 (by norm_num)
    have h21377sup : ¬ 21377 ∣ n.factorization 65537 →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 21377 ∧ r ≠ 65537 ∧ 21377 ∣ 1 + r ^ n.factorization r :=
      second_supplier_of_val_one (d := 64) h lprime_21377 (by norm_num) (by norm_num) h2pf h65pf h21377pf
        ((lprime_21377.pow_dvd_iff_le_factorization hn0).mp ((hS 21377).mp h21377S).2.2)
        h21377not2 (dvd_pow_add_one_of_zmod (by reduce_mod_char))
        (not_sq_dvd_pow_add_one_of_zmod (q := 456976129) (c := 270098395) (by norm_num) (by norm_num)
          (by norm_num) (by reduce_mod_char)) hc3 (by norm_num)
    have hex63 : 65537 ^ 63 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r :=
      fermat_four_excess h h2pf h65pf hqpf hq2 hq65 hq1 hv1 (by omega)
    by_cases h2689S : 2689 ∈ S
    · have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_four_large h641S h2689S h21377S hFer
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hsp
      exact (h3 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1
        ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex63⟩ hc3
        ⟨h641S, h21377S, h2689n, Or.inl h2689S, h641even, h21377even, h641not2, h21377not2⟩
        h641sup h21377sup).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h2689_1 : n.factorization 2689 = 1 :=
        fact_eq_one_of_not_mem_S hn0 hS h2689pf (by norm_num) h2689S
      have h5S : 5 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h2689pf h2689_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have h269S : 269 ∈ S := mem_S_of_simple_dvd_mod3 h hS hEven h2689pf h2689_1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hcard5 : 5 ≤ S.card :=
        card_ge_five_of_mem h5S h269S h641S h21377S hFer
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
      exact (h3 n h S hS hcard5 hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1
        ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex63⟩ hc3
        ⟨h641S, h21377S, h2689n, Or.inr ⟨h2689_1, h5S, h269S⟩, h641even, h21377even, h641not2, h21377not2⟩
        h641sup h21377sup).trans ((le_max_left _ _).trans (le_max_right _ _))
  · -- Branch H4: 128 | e65
    have he128 : 128 ≤ n.factorization 65537 := Nat.le_of_dvd (fact_pos h65pf) hc4
    have hex127 : 65537 ^ 127 ∣ 1 + q ∨
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ≠ q ∧ 65537 ∣ 1 + r ^ n.factorization r :=
      fermat_four_excess h h2pf h65pf hqpf hq2 hq65 hq1 hv1 (by omega)
    have hcomp7 : ∀ t u, 7 ≤ t → Odd u → n.factorization 65537 = 2 ^ t * u →
        ∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 65537 ∧ r ∣ 65537 ^ (2 ^ t) + 1 ∧ 2 ^ (t + 1) ∣ r - 1 ∧
          (r % 3 = 2 → r ∈ S ∧ 3 ≤ S.card) := fun t u ht hu he => by
      obtain ⟨r, hrpf, hr2, hr65, hrd, hord⟩ := hcomp t u (by omega) hu he
      have h32 : 32 ∣ r - 1 :=
        (show (32 : ℕ) = 2 ^ 5 by norm_num) ▸ (Nat.pow_dvd_pow 2 (show 5 ≤ t + 1 by omega)).trans hord
      exact ⟨r, hrpf, hr2, hr65, hrd, hord, fun hr3 =>
        companion_mem_S_card3 h hS hEven hsp hFer hrpf hr2 hr65 h32 hr3⟩
    exact (h4 n h S hS hsmallS hsp hNo3 ha hSimple hEven hParity hEvery ha32 hnd65 hFer hv1
      ⟨q, hqpf, hqS, hq1, hqmod, hqge, hqdiv, hex127⟩ hc4 hcomp7).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R2_H4_R1
