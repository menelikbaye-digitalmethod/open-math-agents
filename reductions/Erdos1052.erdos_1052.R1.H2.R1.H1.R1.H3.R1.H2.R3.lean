import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H2.R3
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1 (3 divides n exactly once, a odd,
-- 3 does not divide a; at least two repeated odd primes, S not admissible) into four cases by
-- a mod 6 (1 vs 5) and whether 5 divides n, proving:
--   (1) Exact mod-3 prime-factor parity: n.primeFactors.card % 2 = 0 <-> a % 6 = 1.
--   (2) Exact 2-adic valuation balance over R = (n.primeFactors.erase 2).erase 3:
--       sum_{p in R} padicValNat 2 (1 + p^e(p)) + 1 = a.
--   (3) 2-adic potential lower bound (beta = 122/121): a >= 17 unconditionally (so a >= 19 when
--       a = 1 mod 6), and a >= 23 when 5 does not divide n (so a >= 25 when a = 1 mod 6).
--   (4) When a = 5 mod 6, some prime d = 2 mod 3 divides a and yields r in S with r = 2 mod 3
--       and r | 2^a + 1.
--   (5) source_of_repeated for every z in S, plus forced prime divisors from 5, 7, 11 | a and
--       e(5) mod 4, 8.

namespace Erdos1052H2R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self
  two_dvd_of_isUnitaryPerfect one_add_pow_dvd_of_odd_mul three_dvd_two_pow_add_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_of_dvd_two_mul
  dvd_two_mul_of_src pmod_two_even pmod_two_odd pmod_one)

-- Section 1. Divisibility, forced membership in S, and source of repeated primes.

theorem factor_dvd_n {n p r d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hr : r.Prime) (hr2 : r ≠ 2)
    (hmod : n.factorization p % (2 * d) = d) (hrd : r ∣ 1 + p ^ d) : r ∣ n := by
  have hppf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, h.2.ne'⟩
  have h1 : r ∣ 1 + p ^ n.factorization p := hrd.trans (one_add_pow_dvd_of_odd_mul hmod)
  exact dvd_of_dvd_two_mul (cop2 hr hr2) (dvd_two_mul_of_src h hppf h1)

theorem mem_S_of_mod3_eq_two {n r : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hsimp : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hS2 : ∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0)
    (hr : r.Prime) (hr2 : r ≠ 2) (hr3 : r % 3 = 2) (hrn : r ∣ n) :
    r ∈ S ∧ n.factorization r % 2 = 0 := by
  have hn : n ≠ 0 := h.2.ne'
  have hrpf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hn⟩
  have h1 := fact_pos hrpf
  have h2 : 2 ≤ n.factorization r := by
    by_contra hlt
    exact hsimp r hrpf hr2 (by omega) hr3
  have hrS : r ∈ S := (hS r).mpr ⟨hr, hr2, (hr.pow_dvd_iff_le_factorization hn).mpr h2⟩
  exact ⟨hrS, hS2 r hrS hr3⟩

theorem source_of_repeated {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz2 : z ≠ 2) (hzsq : z ^ 2 ∣ n) :
    z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hcop : Nat.Coprime (z ^ 2) 2 := (cop2 hz hz2).pow_left 2
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := prod_eq_two_mul h
  have hdvd : z ^ 2 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) :=
    hprod.symm ▸ Dvd.dvd.mul_left hzsq 2
  rw [← Finset.mul_prod_erase _ _ h2pf] at hdvd
  by_cases hother : ∃ p ∈ n.primeFactors.erase 2, z ∣ 1 + p ^ n.factorization p
  · obtain ⟨p, hpm, hzp⟩ := hother
    have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpm
    have hpz : p ≠ z := by
      intro hpzeq
      subst hpzeq
      have hpos := fact_pos hppf
      have hzd : p ∣ p ^ n.factorization p := dvd_pow_self p (by omega)
      have hz1 : p ∣ 1 := (Nat.dvd_add_right hzd).mp (by rw [add_comm]; exact hzp)
      exact hz.one_lt.ne' (Nat.dvd_one.mp hz1)
    exact Or.inr ⟨p, hppf, hp2, hpz, hzp⟩
  · left
    have hcop_rest : Nat.Coprime (z ^ 2)
        (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)) := by
      refine Nat.Coprime.pow_left 2 (Nat.Coprime.prod_right fun p hpm => ?_)
      exact (hz.coprime_iff_not_dvd).mpr (fun hd => hother ⟨p, hpm, hd⟩)
    have h2src : z ^ 2 ∣ 1 + 2 ^ n.factorization 2 := hcop_rest.dvd_of_dvd_mul_right hdvd
    rw [fact2_eq, add_comm] at h2src
    exact h2src

theorem odd_div_mod {a d : ℕ} (ha : a % 2 = 1) (hd : d.Prime) (hda : d ∣ a) :
    a % (2 * d) = d := by
  obtain ⟨k, hk⟩ := hda
  have hkodd : k % 2 = 1 := by
    have : Odd (d * k) := hk ▸ Nat.odd_iff.mpr ha
    exact Nat.odd_iff.mp (Nat.odd_mul.mp this).2
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := ⟨k / 2, by omega⟩
  have hd2 := hd.two_le
  rw [hk, show d * (2 * j + 1) = d + 2 * d * j by ring, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]

theorem exists_mod3_two_in_S {n : ℕ} {S : Finset ℕ}
    (haodd : padicValNat 2 n % 2 = 1) (ha6 : padicValNat 2 n % 6 = 5)
    (hd2 : ∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 →
      ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) :
    ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1 := by
  obtain ⟨d, hd, hda, hd3⟩ := exists_prime_mod3 (padicValNat 2 n) (by omega)
  obtain ⟨r, hrS, hr3, hrd⟩ := hd2 d hd hda hd3
  have hmod := odd_div_mod haodd hd hda
  refine ⟨r, hrS, hr3, ?_⟩
  rw [add_comm] at hrd ⊢
  exact hrd.trans (one_add_pow_dvd_of_odd_mul hmod)

-- Section 2. Exact mod-3 prime-factor parity theorem.

theorem two_pow_six_mul_mod9 (k : ℕ) : 2 ^ (6 * k) % 9 = 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 * k + 6 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

theorem two_pow_mod9_one {a : ℕ} (ha : a % 6 = 1) : 2 ^ a % 9 = 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 * k + 1 := ⟨a / 6, by omega⟩
  rw [pow_add, Nat.mul_mod, two_pow_six_mul_mod9 k]
  norm_num

theorem two_pow_mod9_five {a : ℕ} (ha : a % 6 = 5) : 2 ^ a % 9 = 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 6 * k + 5 := ⟨a / 6, by omega⟩
  rw [pow_add, Nat.mul_mod, two_pow_six_mul_mod9 k]
  norm_num

theorem prod_R_identities {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1) :
    n = 2 ^ padicValNat 2 n * (3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p) ∧
    2 * n = (1 + 2 ^ padicValNat 2 n) *
      (4 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p)) ∧
    n.primeFactors.card = ((n.primeFactors.erase 2).erase 3).card + 2 := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have h3pf : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  have h3e2 : 3 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h3pf⟩
  have h1 : n = 2 ^ padicValNat 2 n *
      (3 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, p ^ n.factorization p) := by
    have hp := (prod_primeFactors_pow_self hn).symm
    rw [← Finset.mul_prod_erase _ _ h2pf, ← Finset.mul_prod_erase _ _ h3e2, h3, pow_one,
      fact2_eq] at hp
    exact hp
  have h2 : 2 * n = (1 + 2 ^ padicValNat 2 n) *
      (4 * ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p ^ n.factorization p)) := by
    have hp := (prod_eq_two_mul h).symm
    rw [← Finset.mul_prod_erase _ _ h2pf, ← Finset.mul_prod_erase _ _ h3e2, h3, fact2_eq] at hp
    simpa [show (1 + 3 ^ 1 : ℕ) = 4 by norm_num] using hp
  have h3c : n.primeFactors.card = ((n.primeFactors.erase 2).erase 3).card + 2 := by
    have hc1 := Finset.card_erase_of_mem h2pf
    have hc2 := Finset.card_erase_of_mem h3e2
    have hpos1 : 1 ≤ (n.primeFactors.erase 2).card := Finset.card_pos.mpr ⟨3, h3e2⟩
    have hpos2 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨2, h2pf⟩
    omega
  exact ⟨h1, h2, h3c⟩

theorem card_parity {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3 : n.factorization 3 = 1) (haodd : padicValNat 2 n % 2 = 1)
    (ha3 : padicValNat 2 n % 3 ≠ 0)
    (hsimp : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hS2 : ∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) :
    n.primeFactors.card % 2 = 0 ↔ padicValNat 2 n % 6 = 1 := by
  let R := (n.primeFactors.erase 2).erase 3
  obtain ⟨hprod_n, hprod_lhs, hcard⟩ := prod_R_identities h h3
  have hR_pow : ∀ p ∈ R, p ^ n.factorization p % 3 = 1 := by
    intro p hpR
    have ⟨hp3, hpe2⟩ := Finset.mem_erase.mp hpR
    have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpe2
    have hpp := Nat.prime_of_mem_primeFactors hppf
    have hpn := Nat.dvd_of_mem_primeFactors hppf
    rcases (by omega : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2) with hm0 | hm1 | hm2
    · exfalso
      have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero hm0
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp h3p).symm
    · exact pmod_one hm1
    · exact pmod_two_even hm2 (mem_S_of_mod3_eq_two h hS hsimp hS2 hpp hp2 hm2 hpn).2
  have hR_add : ∀ p ∈ R, (1 + p ^ n.factorization p) % 3 = 2 := by
    intro p hpR
    have := hR_pow p hpR
    omega
  have h3d : 3 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact three_dvd_two_pow_add_one haodd
  obtain ⟨Q, hQ⟩ := h3d
  have hbal3 : 3 * (Q * (4 * ∏ p ∈ R, (1 + p ^ n.factorization p))) =
      3 * (2 ^ (padicValNat 2 n + 1) * ∏ p ∈ R, p ^ n.factorization p) := by
    calc 3 * (Q * (4 * ∏ p ∈ R, (1 + p ^ n.factorization p)))
        = (3 * Q) * (4 * ∏ p ∈ R, (1 + p ^ n.factorization p)) := by ring
      _ = (1 + 2 ^ padicValNat 2 n) * (4 * ∏ p ∈ R, (1 + p ^ n.factorization p)) := by rw [← hQ]
      _ = 2 * n := hprod_lhs.symm
      _ = 2 * (2 ^ padicValNat 2 n * (3 * ∏ p ∈ R, p ^ n.factorization p)) := by rw [← hprod_n]
      _ = 3 * (2 ^ (padicValNat 2 n + 1) * ∏ p ∈ R, p ^ n.factorization p) := by rw [pow_succ]; ring
  have hbal := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 3) hbal3
  have hrhs_mod : (2 ^ (padicValNat 2 n + 1) * ∏ p ∈ R, p ^ n.factorization p) % 3 = 1 := by
    have h2p : 2 ^ (padicValNat 2 n + 1) % 3 = 1 :=
      pmod_two_even (q := 2) (e := padicValNat 2 n + 1) (by norm_num) (by omega)
    have hRp : (∏ p ∈ R, p ^ n.factorization p) % 3 = 1 := by
      rw [Finset.prod_nat_mod, Finset.prod_congr rfl hR_pow, Finset.prod_const_one]
      norm_num
    rw [Nat.mul_mod, h2p, hRp]
  have hlhs_mod : (Q * (4 * ∏ p ∈ R, (1 + p ^ n.factorization p))) % 3 =
      (Q % 3 * (2 ^ R.card % 3)) % 3 := by
    have hRa : (∏ p ∈ R, (1 + p ^ n.factorization p)) % 3 = 2 ^ R.card % 3 := by
      rw [Finset.prod_nat_mod, Finset.prod_congr rfl hR_add, Finset.prod_const]
    rw [Nat.mul_mod, Nat.mul_mod 4, hRa]
    norm_num
  have hcong : (Q % 3 * (2 ^ R.card % 3)) % 3 = 1 := by
    rw [← hlhs_mod, hbal, hrhs_mod]
  rcases (by omega : padicValNat 2 n % 6 = 1 ∨ padicValNat 2 n % 6 = 5) with h61 | h65
  · have hQ1 : Q % 3 = 1 := by
      have h2m := two_pow_mod9_one h61
      omega
    have hR2 : 2 ^ R.card % 3 = 1 := by rw [hQ1] at hcong; omega
    have hReven : R.card % 2 = 0 := by
      by_contra hodd
      have := pmod_two_odd (q := 2) (e := R.card) (by norm_num) (by omega)
      omega
    constructor
    · intro _; exact h61
    · intro _; dsimp only [R] at hReven; omega
  · have hQ2 : Q % 3 = 2 := by
      have h2m := two_pow_mod9_five h65
      omega
    have hR2 : 2 ^ R.card % 3 = 2 := by rw [hQ2] at hcong; omega
    have hRodd : R.card % 2 = 1 := by
      by_contra hev
      have := pmod_two_even (q := 2) (e := R.card) (by norm_num) (by omega)
      omega
    constructor
    · intro hev; dsimp only [R] at hRodd; omega
    · intro h1; omega

-- Section 3. Exact 2-adic valuation balance and weight identity over R.

theorem padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ x ∈ s, f x ≠ 0 := fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have hfp : ∏ x ∈ s, f x ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert ha, Finset.sum_insert ha, padicValNat.mul hfa hfp, ih hfs]

theorem v2_sum_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1) :
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← fact2_eq]; exact fact_pos h2pf
  obtain ⟨_, hprod_lhs, _⟩ := prod_R_identities h h3
  let R := (n.primeFactors.erase 2).erase 3
  have hRnz : ∀ p ∈ R, 1 + p ^ n.factorization p ≠ 0 := fun p _ => by positivity
  have hPnz : ∏ p ∈ R, (1 + p ^ n.factorization p) ≠ 0 := Finset.prod_ne_zero_iff.mpr hRnz
  have h2a_odd : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    have h2d : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hd
    have : 2 ∣ 1 := (Nat.dvd_add_right h2d).mp (by rw [add_comm]; exact hd)
    omega
  have hv_lhs : padicValNat 2 (2 * n) = 1 + padicValNat 2 n := by
    rw [padicValNat.mul (by norm_num) hn, padicValNat.self (by norm_num : 1 < 2)]
  have hv_rhs : padicValNat 2 ((1 + 2 ^ padicValNat 2 n) *
      (4 * ∏ p ∈ R, (1 + p ^ n.factorization p))) =
      2 + ∑ p ∈ R, padicValNat 2 (1 + p ^ n.factorization p) := by
    rw [padicValNat.mul (by positivity) (mul_ne_zero (by norm_num) hPnz),
      padicValNat.eq_zero_of_not_dvd h2a_odd, zero_add,
      padicValNat.mul (by norm_num) hPnz,
      show (4 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow,
      padicValNat_two_prod hRnz]
  have heq : padicValNat 2 (2 * n) =
      padicValNat 2 ((1 + 2 ^ padicValNat 2 n) *
        (4 * ∏ p ∈ R, (1 + p ^ n.factorization p))) := congrArg (padicValNat 2) hprod_lhs
  rw [hv_lhs, hv_rhs] at heq
  dsimp only [R] at heq
  omega

theorem weight_R_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (h3 : n.factorization 3 = 1) :
    ∏ p ∈ (n.primeFactors.erase 2).erase 3,
      ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) =
      (3 * (2 : ℚ) ^ (padicValNat 2 n - 1)) / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have ha1 : 1 ≤ padicValNat 2 n := by
    rw [← fact2_eq]; exact fact_pos h2pf
  obtain ⟨hprod_n, hprod_lhs, _⟩ := prod_R_identities h h3
  let R := (n.primeFactors.erase 2).erase 3
  have hnat4 : 4 * (3 * 2 ^ (padicValNat 2 n - 1) * ∏ p ∈ R, p ^ n.factorization p) =
      4 * ((1 + 2 ^ padicValNat 2 n) * ∏ p ∈ R, (1 + p ^ n.factorization p)) := by
    have hpow : 2 * 2 ^ padicValNat 2 n = 4 * 2 ^ (padicValNat 2 n - 1) := by
      have : padicValNat 2 n = (padicValNat 2 n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    calc 4 * (3 * 2 ^ (padicValNat 2 n - 1) * ∏ p ∈ R, p ^ n.factorization p)
        = (4 * 2 ^ (padicValNat 2 n - 1)) * (3 * ∏ p ∈ R, p ^ n.factorization p) := by ring
      _ = (2 * 2 ^ padicValNat 2 n) * (3 * ∏ p ∈ R, p ^ n.factorization p) := by rw [← hpow]
      _ = 2 * (2 ^ padicValNat 2 n * (3 * ∏ p ∈ R, p ^ n.factorization p)) := by ring
      _ = 2 * n := by rw [← hprod_n]
      _ = (1 + 2 ^ padicValNat 2 n) * (4 * ∏ p ∈ R, (1 + p ^ n.factorization p)) := hprod_lhs
      _ = 4 * ((1 + 2 ^ padicValNat 2 n) * ∏ p ∈ R, (1 + p ^ n.factorization p)) := by ring
  have hnat := Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 4) hnat4
  have hq : (3 * (2 : ℚ) ^ (padicValNat 2 n - 1)) * ∏ p ∈ R, (p : ℚ) ^ n.factorization p =
      (1 + (2 : ℚ) ^ padicValNat 2 n) * ∏ p ∈ R, (1 + (p : ℚ) ^ n.factorization p) := by
    exact_mod_cast hnat
  have hPpos : (0 : ℚ) < ∏ p ∈ R, (p : ℚ) ^ n.factorization p := by
    refine Finset.prod_pos fun p hpR => ?_
    have hpp := Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_erase.mp hpR).2).2
    have : (0 : ℚ) < p := Nat.cast_pos.mpr hpp.pos
    positivity
  have hDpos : (0 : ℚ) < 1 + (2 : ℚ) ^ padicValNat 2 n := by positivity
  rw [Finset.prod_div_distrib, div_eq_div_iff hPpos.ne' hDpos.ne']
  linarith

-- Section 4. 2-adic potential lower bound on a (beta = 122/121).

theorem prime_mod3_lt_121 : ∀ p < 121, p.Prime → p % 3 = 1 →
    p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 31 ∨ p = 37 ∨ p = 43 ∨ p = 61 ∨
    p = 67 ∨ p = 73 ∨ p = 79 ∨ p = 97 ∨ p = 103 ∨ p = 109 := by
  intro p hlt hp h3
  have hp2 : p ≠ 2 := by rintro rfl; omega
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
  obtain ⟨k, rfl⟩ : ∃ k, p = 6 * k + 1 := ⟨p / 6, by omega⟩
  have hk : k < 20 := by omega
  interval_cases k <;> norm_num at hp <;> norm_num

theorem prime_ge5_lt_11 : ∀ p < 11, p.Prime → p ≠ 2 → p ≠ 3 → p = 5 ∨ p = 7 := by
  intro p hlt hp hp2 hp3
  interval_cases p <;> norm_num at hp <;> omega

theorem le_v2_of_pow_dvd {m k : ℕ} (hm : m ≠ 0) (hd : 2 ^ k ∣ m) : k ≤ padicValNat 2 m := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hm).mp hd

theorem one_le_v2_odd_pow_add_one {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ padicValNat 2 (1 + p ^ e) := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.eq_two_or_odd'.resolve_left hp2)
  have hpe : p ^ e % 2 = 1 := by rw [Nat.pow_mod, hodd, one_pow]; norm_num
  exact le_v2_of_pow_dvd (by positivity) (by rw [pow_one]; omega)

theorem ratio_le_of_base_le {m : ℕ} {c : ℕ} (hm : 121 ≤ m) (hc : 1 ≤ c) :
    ((1 + (m : ℚ)) / (m : ℚ)) / (122 / 121 : ℚ) ^ c ≤ 1 := by
  have hmpos : (0 : ℚ) < m := Nat.cast_pos.mpr (by omega)
  have hm121 : (121 : ℚ) ≤ m := by exact_mod_cast hm
  have h1 : (1 + (m : ℚ)) / (m : ℚ) ≤ 122 / 121 := by
    rw [div_le_div_iff₀ hmpos (by norm_num)]
    linarith
  have h2 : (122 / 121 : ℚ) ≤ (122 / 121 : ℚ) ^ c := by
    simpa [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 122 / 121) hc
  exact (div_le_one (by positivity)).mpr (h1.trans h2)

theorem ratio_le_of_pow_ge {p e v c : ℕ} (hr : (1 + (p : ℚ) ^ e) / (p : ℚ) ^ e ≤ (122 / 121 : ℚ) ^ c)
    (hvc : c ≤ v) :
    ((1 + (p : ℚ) ^ e) / (p : ℚ) ^ e) / (122 / 121 : ℚ) ^ v ≤ 1 := by
  have hpow : (122 / 121 : ℚ) ^ c ≤ (122 / 121 : ℚ) ^ v :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 122 / 121) hvc
  exact (div_le_one (by positivity)).mpr (hr.trans hpow)

theorem ratio_le_const {p e v c : ℕ} {B : ℚ} (hpe : (1 + (p : ℚ) ^ e) / (p : ℚ) ^ e ≤ B)
    (hvc : c ≤ v) :
    ((1 + (p : ℚ) ^ e) / (p : ℚ) ^ e) / (122 / 121 : ℚ) ^ v ≤ B / (122 / 121 : ℚ) ^ c := by
  have hpow : (122 / 121 : ℚ) ^ c ≤ (122 / 121 : ℚ) ^ v :=
    pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 122 / 121) hvc
  have hBnn : 0 ≤ B := le_trans (by positivity) hpe
  exact (div_le_div_of_nonneg_right hpe (by positivity)).trans
    (div_le_div_of_nonneg_left hBnn (by positivity) hpow)

theorem one_le_prod_rat {s : Finset ℕ} {f : ℕ → ℚ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

theorem potential_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (h3 : n.factorization 3 = 1)
    (hsimp : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (E : Finset ℕ)
    (hEsub : E = {5, 7, 13, 19, 37, 43, 61, 73, 97, 109} ∨
      (¬ 5 ∣ n ∧ E = {7, 13, 19, 37, 43, 61, 73, 97, 109})) :
    (3 * (2 : ℚ) ^ (padicValNat 2 n - 1)) / (1 + (2 : ℚ) ^ padicValNat 2 n) ≤
      (∏ p ∈ E, (if p = 5 then (26 / 25 : ℚ) / (122 / 121)
        else if p = 7 then (8 / 7 : ℚ) / (122 / 121) ^ 3
        else if p = 13 then (14 / 13 : ℚ) / (122 / 121)
        else if p = 19 then (20 / 19 : ℚ) / (122 / 121) ^ 2
        else if p = 37 then (38 / 37 : ℚ) / (122 / 121)
        else if p = 43 then (44 / 43 : ℚ) / (122 / 121) ^ 2
        else if p = 61 then (62 / 61 : ℚ) / (122 / 121)
        else if p = 73 then (74 / 73 : ℚ) / (122 / 121)
        else if p = 97 then (98 / 97 : ℚ) / (122 / 121)
        else if p = 109 then (110 / 109 : ℚ) / (122 / 121)
        else 1)) * (122 / 121 : ℚ) ^ (padicValNat 2 n - 1) := by
  let R := (n.primeFactors.erase 2).erase 3
  let β : ℚ := 122 / 121
  let f : ℕ → ℚ := fun p =>
    ((1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p) /
      β ^ padicValNat 2 (1 + p ^ n.factorization p)
  let g : ℕ → ℚ := fun p =>
    if p = 5 then (26 / 25 : ℚ) / (122 / 121)
    else if p = 7 then (8 / 7 : ℚ) / (122 / 121) ^ 3
    else if p = 13 then (14 / 13 : ℚ) / (122 / 121)
    else if p = 19 then (20 / 19 : ℚ) / (122 / 121) ^ 2
    else if p = 37 then (38 / 37 : ℚ) / (122 / 121)
    else if p = 43 then (44 / 43 : ℚ) / (122 / 121) ^ 2
    else if p = 61 then (62 / 61 : ℚ) / (122 / 121)
    else if p = 73 then (74 / 73 : ℚ) / (122 / 121)
    else if p = 97 then (98 / 97 : ℚ) / (122 / 121)
    else if p = 109 then (110 / 109 : ℚ) / (122 / 121)
    else 1
  have h1_le_g : ∀ p ∈ E, 1 ≤ g p := by
    intro p hp
    rcases hEsub with rfl | ⟨_, rfl⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [g]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [g]
  have hf_nn : ∀ p ∈ R, 0 ≤ f p := fun p _ => by positivity
  have h_in : ∀ p ∈ R.filter (· ∈ E), f p ≤ g p := by
    intro p hp
    obtain ⟨hpR, hpE⟩ := Finset.mem_filter.mp hp
    have ⟨hp3, hpe2⟩ := Finset.mem_erase.mp hpR
    have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpe2
    have hpp := Nat.prime_of_mem_primeFactors hppf
    have he1 := fact_pos hppf
    have hv1 := one_le_v2_odd_pow_add_one (e := n.factorization p) hpp hp2
    have hpow_ge : ∀ k : ℕ, 1 ≤ k → k ≤ n.factorization p →
        (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p ≤
          (1 + (p : ℚ) ^ k) / (p : ℚ) ^ k := by
      intro k hk hke
      have hppos : (1 : ℚ) ≤ p := by exact_mod_cast hpp.one_lt.le
      have hpk : (p : ℚ) ^ k ≤ (p : ℚ) ^ n.factorization p := pow_le_pow_right₀ hppos hke
      have h1pos : (0 : ℚ) < (p : ℚ) ^ k := by positivity
      have h2pos : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by positivity
      rw [div_le_div_iff₀ h2pos h1pos]
      nlinarith
    have hmem10 : p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 19 ∨ p = 37 ∨
        p = 43 ∨ p = 61 ∨ p = 73 ∨ p = 97 ∨ p = 109 := by
      rcases hEsub with rfl | ⟨_, rfl⟩
      · simpa only [Finset.mem_insert, Finset.mem_singleton] using hpE
      · right; simpa only [Finset.mem_insert, Finset.mem_singleton] using hpE
    rcases hmem10 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have he2 : 2 ≤ n.factorization 5 := by
        by_contra hlt
        exact hsimp 5 hppf hp2 (by omega) (by norm_num)
      have hb : (1 + (5 : ℚ) ^ n.factorization 5) / (5 : ℚ) ^ n.factorization 5 ≤ 26 / 25 := by
        simpa [show (1 + (5 : ℚ) ^ 2) / (5 : ℚ) ^ 2 = 26 / 25 by norm_num] using hpow_ge 2 (by omega) he2
      simpa [f, g, β] using ratio_le_const hb hv1
    · by_cases heq : n.factorization 7 = 1
      · have hv3 : 3 ≤ padicValNat 2 (1 + 7 ^ n.factorization 7) := by
          rw [heq]; exact le_v2_of_pow_dvd (by norm_num) (by norm_num)
        have hb : (1 + (7 : ℚ) ^ n.factorization 7) / (7 : ℚ) ^ n.factorization 7 ≤ 8 / 7 := by
          rw [heq]; norm_num
        simpa [f, g, β] using ratio_le_const hb hv3
      · have he2 : 2 ≤ n.factorization 7 := by omega
        have hb : (1 + (7 : ℚ) ^ n.factorization 7) / (7 : ℚ) ^ n.factorization 7 ≤ 50 / 49 := by
          simpa [show (1 + (7 : ℚ) ^ 2) / (7 : ℚ) ^ 2 = 50 / 49 by norm_num] using hpow_ge 2 (by omega) he2
        have hstep := ratio_le_const hb hv1
        have hcmp : (50 / 49 : ℚ) / (122 / 121) ^ 1 ≤ (8 / 7 : ℚ) / (122 / 121) ^ 3 := by norm_num
        simpa [f, g, β] using hstep.trans hcmp
    · have hb : (1 + (13 : ℚ) ^ n.factorization 13) / (13 : ℚ) ^ n.factorization 13 ≤ 14 / 13 :=
        (hpow_ge 1 (by omega) he1).trans (by norm_num)
      simpa [f, g, β] using ratio_le_const hb hv1
    · by_cases heq : n.factorization 19 = 1
      · have hv2 : 2 ≤ padicValNat 2 (1 + 19 ^ n.factorization 19) := by
          rw [heq]; exact le_v2_of_pow_dvd (by norm_num) (by norm_num)
        have hb : (1 + (19 : ℚ) ^ n.factorization 19) / (19 : ℚ) ^ n.factorization 19 ≤ 20 / 19 := by
          rw [heq]; norm_num
        simpa [f, g, β] using ratio_le_const hb hv2
      · have he2 : 2 ≤ n.factorization 19 := by omega
        have hb : (1 + (19 : ℚ) ^ n.factorization 19) / (19 : ℚ) ^ n.factorization 19 ≤ 362 / 361 :=
          (hpow_ge 2 (by omega) he2).trans (by norm_num)
        have hstep := ratio_le_const hb hv1
        have hcmp : (362 / 361 : ℚ) / (122 / 121) ^ 1 ≤ (20 / 19 : ℚ) / (122 / 121) ^ 2 := by norm_num
        simpa [f, g, β] using hstep.trans hcmp
    · have hb : (1 + (37 : ℚ) ^ n.factorization 37) / (37 : ℚ) ^ n.factorization 37 ≤ 38 / 37 :=
        (hpow_ge 1 (by omega) he1).trans (by norm_num)
      simpa [f, g, β] using ratio_le_const hb hv1
    · by_cases heq : n.factorization 43 = 1
      · have hv2 : 2 ≤ padicValNat 2 (1 + 43 ^ n.factorization 43) := by
          rw [heq]; exact le_v2_of_pow_dvd (by norm_num) (by norm_num)
        have hb : (1 + (43 : ℚ) ^ n.factorization 43) / (43 : ℚ) ^ n.factorization 43 ≤ 44 / 43 := by
          rw [heq]; norm_num
        simpa [f, g, β] using ratio_le_const hb hv2
      · have he2 : 2 ≤ n.factorization 43 := by omega
        have hb : (1 + (43 : ℚ) ^ n.factorization 43) / (43 : ℚ) ^ n.factorization 43 ≤ 1850 / 1849 :=
          (hpow_ge 2 (by omega) he2).trans (by norm_num)
        have hstep := ratio_le_const hb hv1
        have hcmp : (1850 / 1849 : ℚ) / (122 / 121) ^ 1 ≤ (44 / 43 : ℚ) / (122 / 121) ^ 2 := by norm_num
        simpa [f, g, β] using hstep.trans hcmp
    · have hb : (1 + (61 : ℚ) ^ n.factorization 61) / (61 : ℚ) ^ n.factorization 61 ≤ 62 / 61 :=
        (hpow_ge 1 (by omega) he1).trans (by norm_num)
      simpa [f, g, β] using ratio_le_const hb hv1
    · have hb : (1 + (73 : ℚ) ^ n.factorization 73) / (73 : ℚ) ^ n.factorization 73 ≤ 74 / 73 :=
        (hpow_ge 1 (by omega) he1).trans (by norm_num)
      simpa [f, g, β] using ratio_le_const hb hv1
    · have hb : (1 + (97 : ℚ) ^ n.factorization 97) / (97 : ℚ) ^ n.factorization 97 ≤ 98 / 97 :=
        (hpow_ge 1 (by omega) he1).trans (by norm_num)
      simpa [f, g, β] using ratio_le_const hb hv1
    · have hb : (1 + (109 : ℚ) ^ n.factorization 109) / (109 : ℚ) ^ n.factorization 109 ≤ 110 / 109 :=
        (hpow_ge 1 (by omega) he1).trans (by norm_num)
      simpa [f, g, β] using ratio_le_const hb hv1
  have h_out : ∀ p ∈ R.filter (fun x => ¬ x ∈ E), f p ≤ 1 := by
    intro p hp
    obtain ⟨hpR, hpNE⟩ := Finset.mem_filter.mp hp
    have ⟨hp3, hpe2⟩ := Finset.mem_erase.mp hpR
    have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpe2
    have hpp := Nat.prime_of_mem_primeFactors hppf
    have hpn := Nat.dvd_of_mem_primeFactors hppf
    have he1 := fact_pos hppf
    have hv1 := one_le_v2_odd_pow_add_one (e := n.factorization p) hpp hp2
    have hne5 : p ≠ 5 := by
      rintro rfl
      rcases hEsub with rfl | ⟨hn5, _⟩
      · exact hpNE (by simp)
      · exact hn5 hpn
    have hne7 : p ≠ 7 := by
      rintro rfl
      rcases hEsub with rfl | ⟨_, rfl⟩ <;> exact hpNE (by simp)
    by_cases heq : n.factorization p = 1
    · have hp3m : p % 3 = 1 := by
        have hnot2 := hsimp p hppf hp2 heq
        have hnot0 : p % 3 ≠ 0 := fun h0 =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      by_cases h121 : 121 ≤ p
      · have hle := ratio_le_of_base_le (m := p) (c := padicValNat 2 (1 + p ^ n.factorization p)) h121 hv1
        simpa [f, β, heq] using hle
      · have hcases := prime_mod3_lt_121 p (by omega) hpp hp3m
        have hne_exc : p ≠ 7 ∧ p ≠ 13 ∧ p ≠ 19 ∧ p ≠ 37 ∧ p ≠ 43 ∧
            p ≠ 61 ∧ p ≠ 73 ∧ p ≠ 97 ∧ p ≠ 109 := by
          rcases hEsub with rfl | ⟨_, rfl⟩
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hpNE (by simp))
          · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact hpNE (by simp))
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hne_exc.1
        · exact absurd rfl hne_exc.2.1
        · exact absurd rfl hne_exc.2.2.1
        · have hv5 : 5 ≤ padicValNat 2 (1 + 31 ^ n.factorization 31) := by
            rw [heq]; exact le_v2_of_pow_dvd (by norm_num) (by norm_num)
          exact ratio_le_of_pow_ge (c := 5) (by rw [heq]; norm_num) hv5
        · exact absurd rfl hne_exc.2.2.2.1
        · exact absurd rfl hne_exc.2.2.2.2.1
        · exact absurd rfl hne_exc.2.2.2.2.2.1
        · have hv2 : 2 ≤ padicValNat 2 (1 + 67 ^ n.factorization 67) := by
            rw [heq]; exact le_v2_of_pow_dvd (by norm_num) (by norm_num)
          exact ratio_le_of_pow_ge (c := 2) (by rw [heq]; norm_num) hv2
        · exact absurd rfl hne_exc.2.2.2.2.2.2.1
        · have hv4 : 4 ≤ padicValNat 2 (1 + 79 ^ n.factorization 79) := by
            rw [heq]; exact le_v2_of_pow_dvd (by norm_num) (by norm_num)
          exact ratio_le_of_pow_ge (c := 4) (by rw [heq]; norm_num) hv4
        · exact absurd rfl hne_exc.2.2.2.2.2.2.2.1
        · have hv3 : 3 ≤ padicValNat 2 (1 + 103 ^ n.factorization 103) := by
            rw [heq]; exact le_v2_of_pow_dvd (by norm_num) (by norm_num)
          exact ratio_le_of_pow_ge (c := 3) (by rw [heq]; norm_num) hv3
        · exact absurd rfl hne_exc.2.2.2.2.2.2.2.2
    · have hp11 : 11 ≤ p := by
        by_contra hlt
        rcases prime_ge5_lt_11 p (by omega) hpp hp2 hp3 with rfl | rfl
        · exact hne5 rfl
        · exact hne7 rfl
      have hpe121 : 121 ≤ p ^ n.factorization p := by
        calc 121 = 11 ^ 2 := by norm_num
          _ ≤ p ^ 2 := Nat.pow_le_pow_left hp11 2
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hpp.pos (by omega)
      have hle := ratio_le_of_base_le (m := p ^ n.factorization p)
        (c := padicValNat 2 (1 + p ^ n.factorization p)) hpe121 hv1
      simpa [f, β, Nat.cast_pow] using hle
  have hprod_in : ∏ p ∈ R.filter (· ∈ E), f p ≤ ∏ p ∈ E, g p := by
    have h1 : ∏ p ∈ R.filter (· ∈ E), f p ≤ ∏ p ∈ R.filter (· ∈ E), g p :=
      Finset.prod_le_prod (fun p hp => hf_nn p (Finset.mem_filter.mp hp).1) h_in
    have hsub : R.filter (· ∈ E) ⊆ E := fun p hp => (Finset.mem_filter.mp hp).2
    have h2 : ∏ p ∈ R.filter (· ∈ E), g p ≤ ∏ p ∈ E, g p := by
      rw [← Finset.prod_sdiff hsub]
      have hge1 : 1 ≤ ∏ p ∈ E \ R.filter (· ∈ E), g p :=
        one_le_prod_rat fun p hp => h1_le_g p (Finset.mem_sdiff.mp hp).1
      have hnn : 0 ≤ ∏ p ∈ R.filter (· ∈ E), g p :=
        Finset.prod_nonneg fun p hp => le_trans zero_le_one (h1_le_g p (hsub hp))
      nlinarith
    exact h1.trans h2
  have hprod_out : ∏ p ∈ R.filter (fun x => ¬ x ∈ E), f p ≤ 1 :=
    Finset.prod_le_one (fun p hp => hf_nn p (Finset.mem_filter.mp hp).1) h_out
  have hprod_R : ∏ p ∈ R, f p ≤ ∏ p ∈ E, g p := by
    rw [← Finset.prod_filter_mul_prod_filter_not R (· ∈ E)]
    calc (∏ p ∈ R.filter (· ∈ E), f p) * (∏ p ∈ R.filter (fun x => ¬ x ∈ E), f p)
        ≤ (∏ p ∈ E, g p) * 1 := mul_le_mul hprod_in hprod_out
          (Finset.prod_nonneg fun p hp => hf_nn p (Finset.mem_filter.mp hp).1)
          (Finset.prod_nonneg fun p hp => le_trans zero_le_one (h1_le_g p hp))
      _ = ∏ p ∈ E, g p := mul_one _
  have hrew : ∏ p ∈ R, f p =
      ((3 * (2 : ℚ) ^ (padicValNat 2 n - 1)) / (1 + (2 : ℚ) ^ padicValNat 2 n)) /
        β ^ (padicValNat 2 n - 1) := by
    have hsum : ∑ p ∈ R, padicValNat 2 (1 + p ^ n.factorization p) = padicValNat 2 n - 1 := by
      have hv := v2_sum_eq h h3
      dsimp only [R]
      omega
    simp only [f]
    rw [Finset.prod_div_distrib, weight_R_eq h h3, Finset.prod_pow_eq_pow_sum, hsum]
  rw [hrew, div_le_iff₀ (by positivity)] at hprod_R
  exact hprod_R

theorem a_ge_17 {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hc : 2 ≤ S.card)
    (h3 : n.factorization 3 = 1) (haodd : padicValNat 2 n % 2 = 1)
    (ha3 : padicValNat 2 n % 3 ≠ 0)
    (hsimp : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) :
    17 ≤ padicValNat 2 n := by
  have hn : n ≠ 0 := h.2.ne'
  by_contra hlt
  have hcases : padicValNat 2 n = 1 ∨ padicValNat 2 n = 5 ∨ padicValNat 2 n = 7 ∨
      padicValNat 2 n = 11 ∨ padicValNat 2 n = 13 := by omega
  rcases hcases with ha1 | ha5 | ha7 | ha11 | ha13
  · let R := (n.primeFactors.erase 2).erase 3
    have hSR : S ⊆ R := by
      intro z hz
      obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hz
      have hz3 : z ≠ 3 := by
        rintro rfl
        have := (Nat.prime_three.pow_dvd_iff_le_factorization hn).mp hzsq
        omega
      exact Finset.mem_erase.mpr ⟨hz3, Finset.mem_erase.mpr ⟨hz2,
        Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩⟩⟩
    have hRge2 : 2 ≤ R.card := hc.trans (Finset.card_le_card hSR)
    have hsum_ge : R.card ≤ ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) := by
      calc R.card = ∑ _p ∈ R, 1 := by simp
        _ ≤ ∑ p ∈ R, padicValNat 2 (1 + p ^ n.factorization p) := by
            refine Finset.sum_le_sum fun p hpR => ?_
            have ⟨_, hpe2⟩ := Finset.mem_erase.mp hpR
            have ⟨hp2, hppf⟩ := Finset.mem_erase.mp hpe2
            exact one_le_v2_odd_pow_add_one (Nat.prime_of_mem_primeFactors hppf) hp2
    have hv := v2_sum_eq h h3
    omega
  · have hb := potential_bound h h3 hsimp {5, 7, 13, 19, 37, 43, 61, 73, 97, 109} (Or.inl rfl)
    rw [ha5] at hb
    norm_num at hb
  · have hb := potential_bound h h3 hsimp {5, 7, 13, 19, 37, 43, 61, 73, 97, 109} (Or.inl rfl)
    rw [ha7] at hb
    norm_num at hb
  · have hb := potential_bound h h3 hsimp {5, 7, 13, 19, 37, 43, 61, 73, 97, 109} (Or.inl rfl)
    rw [ha11] at hb
    norm_num at hb
  · have hb := potential_bound h h3 hsimp {5, 7, 13, 19, 37, 43, 61, 73, 97, 109} (Or.inl rfl)
    rw [ha13] at hb
    norm_num at hb

theorem a_ge_23_of_not_five {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hc : 2 ≤ S.card)
    (h3 : n.factorization 3 = 1) (haodd : padicValNat 2 n % 2 = 1)
    (ha3 : padicValNat 2 n % 3 ≠ 0)
    (hsimp : ∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2)
    (hn5 : ¬ 5 ∣ n) :
    23 ≤ padicValNat 2 n := by
  have h17 := a_ge_17 h hS hc h3 haodd ha3 hsimp
  by_contra hlt
  have hcases : padicValNat 2 n = 17 ∨ padicValNat 2 n = 19 := by omega
  rcases hcases with ha17 | ha19
  · have hb := potential_bound h h3 hsimp {7, 13, 19, 37, 43, 61, 73, 97, 109} (Or.inr ⟨hn5, rfl⟩)
    rw [ha17] at hb
    norm_num at hb
  · have hb := potential_bound h h3 hsimp {7, 13, 19, 37, 43, 61, 73, 97, 109} (Or.inr ⟨hn5, rfl⟩)
    rw [ha19] at hb
    norm_num at hb

end Erdos1052H2R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3

-- H1: a = 1 mod 6 (even number of distinct prime factors, a >= 19) and 5 in S.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 19 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H2: a = 1 mod 6 (even number of distinct prime factors, a >= 25) and 5 does not divide n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 → 25 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 0 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H3: a = 5 mod 6 (odd number of distinct prime factors, a >= 17, forced r in S | 2^a + 1) and 5 in S.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 → 17 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 1 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    5 ∈ S → n.factorization 5 % 2 = 0 →
    (n.factorization 5 % 4 = 2 → 13 ∣ n) → (n.factorization 5 % 8 = 4 → 313 ∣ n) →
    (∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

-- H4: a = 5 mod 6 (odd number of distinct prime factors, a >= 23, forced r in S | 2^a + 1) and not 5 | n.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 5 → 23 ≤ padicValNat 2 n →
    n.primeFactors.card % 2 = 1 →
    ∑ p ∈ (n.primeFactors.erase 2).erase 3, padicValNat 2 (1 + p ^ n.factorization p) + 1 =
      padicValNat 2 n →
    ¬ 5 ∣ n →
    (∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ padicValNat 2 n + 1) →
    (5 ∣ padicValNat 2 n → 11 ∈ S) → (7 ∣ padicValNat 2 n → 43 ∣ n) →
    (11 ∣ padicValNat 2 n → 683 ∈ S) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 ≠ 2) →
    (∀ z ∈ S, z % 3 = 2 → n.factorization z % 2 = 0) →
    (∀ d : ℕ, d.Prime → d ∣ padicValNat 2 n → d % 3 = 2 → ∃ r ∈ S, r % 3 = 2 ∧ r ∣ 2 ^ d + 1) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h S hS hc hna h3f haodd ha3 hsimp hS2 hd2 => ?_⟩
  have h2n : 2 ∣ n := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h
  have hf2 : n.factorization 2 = padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq n
  have hv2sum := Erdos1052H2R3.v2_sum_eq h h3f
  have hpar := Erdos1052H2R3.card_parity h hS h3f haodd ha3 hsimp hS2
  have h17 := Erdos1052H2R3.a_ge_17 h hS hc h3f haodd ha3 hsimp
  have hsrc : ∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p := fun z hzm => by
    obtain ⟨hzp, hz2, hzz⟩ := (hS z).mp hzm
    exact Erdos1052H2R3.source_of_repeated h hzp hz2 hzz
  have h5a : 5 ∣ padicValNat 2 n → 11 ∈ S := fun h5d =>
    (Erdos1052H2R3.mem_S_of_mod3_eq_two h hS hsimp hS2 (by norm_num) (by decide) (by decide)
      (Erdos1052H2R3.factor_dvd_n (d := 5) h Nat.prime_two h2n (by norm_num) (by decide)
        (hf2 ▸ Erdos1052H2R3.odd_div_mod haodd (by norm_num) h5d) (by norm_num))).1
  have h7a : 7 ∣ padicValNat 2 n → 43 ∣ n := fun h7d =>
    Erdos1052H2R3.factor_dvd_n (d := 7) h Nat.prime_two h2n (by norm_num) (by decide)
      (hf2 ▸ Erdos1052H2R3.odd_div_mod haodd (by norm_num) h7d) (by norm_num)
  have h11a : 11 ∣ padicValNat 2 n → 683 ∈ S := fun h11d =>
    (Erdos1052H2R3.mem_S_of_mod3_eq_two h hS hsimp hS2 (by norm_num) (by decide) (by decide)
      (Erdos1052H2R3.factor_dvd_n (d := 11) h Nat.prime_two h2n (by norm_num) (by decide)
        (hf2 ▸ Erdos1052H2R3.odd_div_mod haodd (by norm_num) h11d) (by norm_num))).1
  rcases (by omega : padicValNat 2 n % 6 = 1 ∨ padicValNat 2 n % 6 = 5) with h61 | h65
  · have hceven : n.primeFactors.card % 2 = 0 := hpar.mpr h61
    by_cases h5n : 5 ∣ n
    · obtain ⟨h5S, h5ev⟩ :=
        Erdos1052H2R3.mem_S_of_mod3_eq_two h hS hsimp hS2 (by norm_num) (by decide) (by decide) h5n
      have h5m4 : n.factorization 5 % 4 = 2 → 13 ∣ n := fun hm =>
        Erdos1052H2R3.factor_dvd_n (d := 2) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      have h5m8 : n.factorization 5 % 8 = 4 → 313 ∣ n := fun hm =>
        Erdos1052H2R3.factor_dvd_n (d := 4) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      exact (h1 n h S hS hc hna h3f h61 (by omega) hceven hv2sum h5S h5ev h5m4 h5m8
        h5a h7a h11a hsimp hS2 hd2 hsrc).trans ((le_max_left _ _).trans (le_max_left _ _))
    · have h23 := Erdos1052H2R3.a_ge_23_of_not_five h hS hc h3f haodd ha3 hsimp h5n
      exact (h2 n h S hS hc hna h3f h61 (by omega) hceven hv2sum h5n
        h5a h7a h11a hsimp hS2 hd2 hsrc).trans ((le_max_right _ _).trans (le_max_left _ _))
  · have hcodd : n.primeFactors.card % 2 = 1 := by
      have hne : n.primeFactors.card % 2 ≠ 0 := fun h0 => by
        have := hpar.mp h0; omega
      omega
    have hexr := Erdos1052H2R3.exists_mod3_two_in_S haodd h65 hd2
    by_cases h5n : 5 ∣ n
    · obtain ⟨h5S, h5ev⟩ :=
        Erdos1052H2R3.mem_S_of_mod3_eq_two h hS hsimp hS2 (by norm_num) (by decide) (by decide) h5n
      have h5m4 : n.factorization 5 % 4 = 2 → 13 ∣ n := fun hm =>
        Erdos1052H2R3.factor_dvd_n (d := 2) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      have h5m8 : n.factorization 5 % 8 = 4 → 313 ∣ n := fun hm =>
        Erdos1052H2R3.factor_dvd_n (d := 4) h (by norm_num) h5n (by norm_num) (by decide) hm (by norm_num)
      exact (h3 n h S hS hc hna h3f h65 h17 hcodd hv2sum h5S h5ev h5m4 h5m8
        hexr h5a h7a h11a hsimp hS2 hd2 hsrc).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h23 := Erdos1052H2R3.a_ge_23_of_not_five h hS hc h3f haodd ha3 hsimp h5n
      exact (h4 n h S hS hc hna h3f h65 h23 hcodd hv2sum h5n
        hexr h5a h7a h11a hsimp hS2 hd2 hsrc).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3
