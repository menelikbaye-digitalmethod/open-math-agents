import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1

/-! Exact 5-adic valuation ledger, 5-component propagation, and three-regime split for simple
`49 mod 150` suppliers. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H1.R1
-- of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H4.R1.H3.R2.H3.R1.H1
-- Credit: @fullstackzach (incorporating odd 5-valuation pairing noted by @PianothShaveck, note #293476)
--
-- Analyzes the exact 5-adic valuation ledger on unitary perfect numbers in step H1 of
-- R2.H3.R1 (where 5 in S, n.factorization 7 != 1, and an unrepeated prime q in class
-- 49 mod 150 with q >= 199 supplies at least two copies of 5):
--   1. Exact 5-adic ledger (five_valuation_ledger): n.factorization 5 >= 2 is even, and
--      sum_{r != 2, 5} (1 + r ^ n.factorization r).factorization 5 = n.factorization 5.
--   2. Higher 5-power congruences on q % 150 = 49 (simple_supplier_five_powers):
--      5^3 | 1 + q <-> q % 750 = 499 (forcing q >= 499), and
--      5^4 | 1 + q <-> q % 3750 = 1249 (forcing q >= 1249).
--   3. Component propagation from 1 + 5 ^ n.factorization 5 (five_component_propagation):
--      v(5) % 4 = 2 -> 13 | n; v(5) % 8 = 4 -> 313 | n;
--      v(5) % 16 = 8 -> 17 in S and 11489 in S; v(5) % 64 = 32 -> 641 in S.
--   4. Splits into three disjoint exhaustive regimes with sharper lower bounds on a = padicValNat 2 n:
--      * H1 (v(5) = 2): 13 | n, (1 + q).factorization 5 = 2, q % 750 != 499, zero 5-supply
--        outside q, uniqueness of q among simple 4 mod 5 prime factors, 4 | v(r) for repeated
--        r = 2 mod 3 with r % 5 in {2, 3} (forcing 4 | v(257) and 4 | v(65537)),
--        7 | n -> 3 <= v(7), and 872 <= a (880 <= a if not 7 | n).
--      * H2 (Odd ((1 + q).factorization 5)): 3 <= (1 + q).factorization 5, q % 750 = 499,
--        499 <= q, 4 <= v(5), a second distinct prime r != 2, 5, q with odd 5-valuation
--        Odd ((1 + r ^ v(r)).factorization 5), 5-component propagation, and 616 <= a
--        (680 <= a if not 7 | n).
--      * H3 (Even ((1 + q).factorization 5) and 4 <= v(5)): either q % 3750 = 1249 and
--        1249 <= q and 4 <= (1 + q).factorization 5, or q % 750 != 499 and
--        (1 + q).factorization 5 = 2 and 5^2 divides the remaining product outside {2, 5, q};
--        with 5-component propagation and 616 <= a (680 <= a if not 7 | n).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1 (weight_eq factor_le_one factor_le_two
  take_mono list_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2 (odd_mul_pow_add_one
  dvd_n_of_dvd_component comp_dvd_S mod_pow_dvd card_odd_even_le pow_one_add_inv_le
  prod_p1_no5 p1_no5_pairwise p1_no5_pos p1_no5_len p1_no5_complete
  prod_p1_no7 p1_no7_pairwise p1_no7_pos p1_no7_len p1_no7_complete
  prime_sieve_3600 c2_all_bound c2_no5_bound two_factor_le)

/-- Minimal 5-ledger regime: `n.factorization 5 = 2`, saturated solely by `q`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let T := n.primeFactors
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → a % 8 = 0 → 872 ≤ a → (¬ 7 ∣ n → 880 ≤ a) →
    (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ r ∈ T, r % 3 = 2 → v r % 2 = 0) →
    T.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ v r) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ r - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧
      ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ Odd ((1 + r ^ v r).factorization z)) →
    (a % 16 = 8 → 257 ∈ S) →
    (a % 32 = 16 → 65537 ∈ S) →
    (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      v 257 % 4 = 0 ∧
      (v 257 % 8 = 4 → 17 ∈ S) ∧
      (v 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (v 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      v 65537 % 4 = 0 ∧
      (v 65537 % 8 = 4 → 17 ∈ S) ∧
      (v 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (v 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (v 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → v 5 = 2 → 13 ∣ n → v 7 ≠ 1 → (7 ∣ n → 3 ≤ v 7) →
    (∀ r ∈ S, r % 3 = 2 → (r % 5 = 2 ∨ r % 5 = 3) → v r % 4 = 0) →
    (∃ q ∈ T, v q = 1 ∧ q % 150 = 49 ∧ q % 750 ≠ 499 ∧ 199 ≤ q ∧ (1 + q).factorization 5 = 2 ∧
      (∀ r ∈ ((T.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ v r) ∧
      (∀ r ∈ T, r ≠ q → r % 5 = 4 → r ∈ S ∧ v r % 2 = 0)) →
    a ≤ A

/-- Odd 5-supply regime: `Odd ((1 + q).factorization 5)` forces `q % 750 = 499`, `4 ≤ v 5`, and a paired odd 5-supplier. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let T := n.primeFactors
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → a % 8 = 0 → 616 ≤ a → (¬ 7 ∣ n → 680 ≤ a) →
    (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ r ∈ T, r % 3 = 2 → v r % 2 = 0) →
    T.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ v r) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ r - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧
      ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ Odd ((1 + r ^ v r).factorization z)) →
    (a % 16 = 8 → 257 ∈ S) →
    (a % 32 = 16 → 65537 ∈ S) →
    (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (v 257 % 4 = 2 → 5 ∈ S) ∧
      (v 257 % 8 = 4 → 17 ∈ S) ∧
      (v 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (v 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (v 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (v 65537 % 8 = 4 → 17 ∈ S) ∧
      (v 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (v 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (v 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → 4 ≤ v 5 → v 5 % 2 = 0 → v 7 ≠ 1 →
    ((v 5 % 4 = 2 → 13 ∣ n) ∧ (v 5 % 8 = 4 → 313 ∣ n) ∧
      (v 5 % 16 = 8 → 17 ∈ S ∧ 11489 ∈ S) ∧ (v 5 % 64 = 32 → 641 ∈ S)) →
    (∃ q ∈ T, v q = 1 ∧ q % 750 = 499 ∧ 499 ≤ q ∧ Odd ((1 + q).factorization 5) ∧
      3 ≤ (1 + q).factorization 5 ∧
      ∃ r ∈ T, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ q ∧ Odd ((1 + r ^ v r).factorization 5)) →
    a ≤ A

/-- Higher even 5-supply regime: `Even ((1 + q).factorization 5)` and `4 ≤ v 5`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let v := n.factorization
    let T := n.primeFactors
    Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ 3 ∣ n → a % 8 = 0 → 616 ≤ a → (¬ 7 ∣ n → 680 ≤ a) →
    (∀ p ∈ T, p ≠ 2 → v p = 1 → p % 3 = 1) →
    (∀ r ∈ T, r % 3 = 2 → v r % 2 = 0) →
    T.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ a + 1 ∨ ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ z ∣ 1 + r ^ v r) →
    (∀ t : ℕ, 2 ≤ t → 2 ^ t ∣ a → ∀ r : ℕ, r.Prime → r ∣ 2 ^ a + 1 → 2 ^ (t + 2) ∣ r - 1) →
    (∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z ∧ z % 96 = 65 ∧ Odd ((2 ^ a + 1).factorization z) ∧
      ∃ r ∈ T, r ≠ 2 ∧ r ≠ z ∧ Odd ((1 + r ^ v r).factorization z)) →
    (a % 16 = 8 → 257 ∈ S) →
    (a % 32 = 16 → 65537 ∈ S) →
    (a % 64 = 32 → 641 ∈ S ∧ 6700417 ∣ n) →
    (a % 128 = 64 → 274177 ∣ n ∧ 67280421310721 ∈ S) →
    (257 ∈ S →
      (v 257 % 4 = 2 → 5 ∈ S) ∧
      (v 257 % 8 = 4 → 17 ∈ S) ∧
      (v 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
      (v 257 % 32 = 16 → 25409 ∈ S)) →
    (65537 ∈ S →
      (v 65537 % 4 = 2 → 5 ∈ S ∧ 8681 ∈ S) ∧
      (v 65537 % 8 = 4 → 17 ∈ S) ∧
      (v 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S)) →
    (641 ∈ S →
      (v 641 % 8 = 4 → 81569 ∈ S ∧ 1034849 ∈ S) ∧
      (v 641 % 16 = 8 → 17 ∈ S)) →
    5 ∈ S → 4 ≤ v 5 → v 5 % 2 = 0 → v 7 ≠ 1 →
    ((v 5 % 4 = 2 → 13 ∣ n) ∧ (v 5 % 8 = 4 → 313 ∣ n) ∧
      (v 5 % 16 = 8 → 17 ∈ S ∧ 11489 ∈ S) ∧ (v 5 % 64 = 32 → 641 ∈ S)) →
    (∃ q ∈ T, v q = 1 ∧ q % 150 = 49 ∧ 199 ≤ q ∧ Even ((1 + q).factorization 5) ∧
      ((q % 3750 = 1249 ∧ 1249 ≤ q ∧ 4 ≤ (1 + q).factorization 5) ∨
        (q % 750 ≠ 499 ∧ (1 + q).factorization 5 = 2 ∧
          5 ^ 2 ∣ ∏ r ∈ ((T.erase 2).erase 5).erase q, (1 + r ^ v r)))) →
    a ≤ A

-- Section 1. Exact 5-adic valuation ledger, supplier congruences, and 5-component propagation.

theorem five_valuation_ledger {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ha8 : padicValNat 2 n % 8 = 0)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h5S : 5 ∈ S) :
    2 ≤ n.factorization 5 ∧ n.factorization 5 % 2 = 0 ∧
      ∑ r ∈ (n.primeFactors.erase 2).erase 5, (1 + r ^ n.factorization r).factorization 5 =
        n.factorization 5 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h5p, _, h5sq⟩ := (hS 5).mp h5S
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have h5pf : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn0⟩
  have h5ge2 : 2 ≤ n.factorization 5 := (h5p.pow_dvd_iff_le_factorization hn0).mp h5sq
  have h5ev : n.factorization 5 % 2 = 0 := hEven 5 h5pf (by norm_num)
  refine ⟨h5ge2, h5ev, ?_⟩
  have h5er : 5 ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by norm_num, h5pf⟩
  have E := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2pf, ← Finset.mul_prod_erase _ _ h5er, fact2_eq n] at E
  have h5_2a : ¬ 5 ∣ 1 + 2 ^ padicValNat 2 n := by
    intro hd
    have ha4 : padicValNat 2 n = 4 * (padicValNat 2 n / 4) := by omega
    rw [ha4, pow_mul] at hd
    have hmod : (1 + (2 ^ 4) ^ (padicValNat 2 n / 4)) % 5 = 2 := by
      rw [Nat.add_mod, Nat.pow_mod]
      norm_num
    omega
  have h5_5e : ¬ 5 ∣ 1 + 5 ^ n.factorization 5 := by
    intro hd
    have he := fact_pos h5pf
    have : 5 ∣ 1 := (Nat.dvd_add_left (dvd_pow_self 5 (by omega))).mp hd
    omega
  have hnz1 : 1 + 2 ^ padicValNat 2 n ≠ 0 := by positivity
  have hnz2 : 1 + 5 ^ n.factorization 5 ≠ 0 := by positivity
  have hnzP : ∏ r ∈ (n.primeFactors.erase 2).erase 5, (1 + r ^ n.factorization r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hfv := congrArg (fun x => x.factorization 5) E
  rw [Nat.factorization_mul hnz1 (mul_ne_zero hnz2 hnzP), Finsupp.add_apply,
    Nat.factorization_mul hnz2 hnzP, Finsupp.add_apply,
    Nat.factorization_prod_apply (fun _ _ => by positivity),
    Nat.factorization_mul (by norm_num : (2 : ℕ) ≠ 0) hn0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h5_2a,
    Nat.factorization_eq_zero_of_not_dvd h5_5e,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2)] at hfv
  omega

theorem simple_supplier_five_powers {q : ℕ} (hq150 : q % 150 = 49) (hq199 : 199 ≤ q) :
    2 ≤ (1 + q).factorization 5 ∧
      (5 ^ 3 ∣ 1 + q ↔ q % 750 = 499) ∧
      (5 ^ 4 ∣ 1 + q ↔ q % 3750 = 1249) := by
  have hp5 : Nat.Prime 5 := by decide
  have h25 : 5 ^ 2 ∣ 1 + q := ⟨6 * (q / 150) + 2, by omega⟩
  have hge2 : 2 ≤ (1 + q).factorization 5 :=
    (hp5.pow_dvd_iff_le_factorization (by omega)).mp h25
  refine ⟨hge2, ?_, ?_⟩
  · constructor
    · rintro ⟨k, hk⟩
      change 1 + q = 125 * k at hk
      have hk6 : k % 6 = 4 := by omega
      have hform : q = 750 * (k / 6) + 499 := by omega
      omega
    · intro h750
      exact ⟨6 * (q / 750) + 4, by omega⟩
  · constructor
    · rintro ⟨k, hk⟩
      change 1 + q = 625 * k at hk
      have hk6 : k % 6 = 2 := by omega
      have hform : q = 3750 * (k / 6) + 1249 := by omega
      omega
    · intro h3750
      exact ⟨6 * (q / 3750) + 2, by omega⟩

theorem five_component_propagation {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h5S : 5 ∈ S) :
    (n.factorization 5 % 4 = 2 → 13 ∣ n) ∧
    (n.factorization 5 % 8 = 4 → 313 ∣ n) ∧
    (n.factorization 5 % 16 = 8 → 17 ∈ S ∧ 11489 ∈ S) ∧
    (n.factorization 5 % 64 = 32 → 641 ∈ S) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨h5p, _, h5sq⟩ := (hS 5).mp h5S
  have h5pf : 5 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn0⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have hd : 13 ∣ 1 + 5 ^ n.factorization 5 := by
      rw [add_comm]
      exact (by norm_num : 13 ∣ 5 ^ 2 + 1).trans (odd_mul_pow_add_one (d := 2) hm)
    exact dvd_n_of_dvd_component hn h5pf (by norm_num) (by norm_num) hd
  · intro hm
    have hd : 313 ∣ 1 + 5 ^ n.factorization 5 := by
      rw [add_comm]
      exact (by norm_num : 313 ∣ 5 ^ 4 + 1).trans (odd_mul_pow_add_one (d := 4) hm)
    exact dvd_n_of_dvd_component hn h5pf (by norm_num) (by norm_num) hd
  · intro hm
    exact ⟨comp_dvd_S (d := 8) hn hS hEven h5S (by norm_num) (by norm_num) (by norm_num) hm (by norm_num),
      comp_dvd_S (d := 8) hn hS hEven h5S (by norm_num) (by norm_num) (by norm_num) hm (by norm_num)⟩
  · intro hm
    exact comp_dvd_S (d := 32) hn hS hEven h5S (by norm_num) (by norm_num) (by norm_num) hm
      (mod_pow_dvd (by reduce_mod_char))

theorem exists_odd_in_finset_of_odd_sum {U : Finset ℕ} {f : ℕ → ℕ}
    (hodd : Odd (∑ x ∈ U, f x)) : ∃ x ∈ U, Odd (f x) := by
  by_contra hall
  push Not at hall
  have hev : Even (∑ x ∈ U, f x) := by
    have key : ∀ s : Finset ℕ, (∀ x ∈ s, Even (f x)) → Even (∑ x ∈ s, f x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | insert a s ha ih =>
        intro hs
        rw [Finset.sum_insert ha]
        exact (hs a (Finset.mem_insert_self a s)).add
          (ih fun x hx => hs x (Finset.mem_insert_of_mem hx))
    exact key U fun x hx => Nat.not_odd_iff_even.mp (hall x hx)
  exact (Nat.not_even_iff_odd.mpr hodd) hev

-- Section 2. Structural consequences in each of the three regimes.

theorem regime_v5_eq_two_props {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hEven : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (h7ne : n.factorization 7 ≠ 1) (hv5 : n.factorization 5 = 2)
    (hledger : ∑ r ∈ (n.primeFactors.erase 2).erase 5,
      (1 + r ^ n.factorization r).factorization 5 = n.factorization 5)
    (hqpf : q ∈ n.primeFactors) (hvq : n.factorization q = 1)
    (hq150 : q % 150 = 49) (hq199 : 199 ≤ q) :
    q % 750 ≠ 499 ∧ (1 + q).factorization 5 = 2 ∧
    (∀ r ∈ ((n.primeFactors.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ n.factorization r) ∧
    (∀ r ∈ n.primeFactors, r ≠ q → r % 5 = 4 → r ∈ S ∧ n.factorization r % 2 = 0) ∧
    (∀ r ∈ S, r % 3 = 2 → (r % 5 = 2 ∨ r % 5 = 3) → n.factorization r % 4 = 0) ∧
    (7 ∣ n → 3 ≤ n.factorization 7) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hp5 : Nat.Prime 5 := by decide
  obtain ⟨hq5ge2, h750iff, _⟩ := simple_supplier_five_powers hq150 hq199
  have hqer : q ∈ (n.primeFactors.erase 2).erase 5 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hqpf⟩⟩
  have hsplit := Finset.add_sum_erase ((n.primeFactors.erase 2).erase 5)
    (fun r => (1 + r ^ n.factorization r).factorization 5) hqer
  rw [hvq, pow_one, hledger, hv5] at hsplit
  have hvq5 : (1 + q).factorization 5 = 2 := by omega
  have hrest0 : ∑ r ∈ ((n.primeFactors.erase 2).erase 5).erase q,
      (1 + r ^ n.factorization r).factorization 5 = 0 := by omega
  have hq750 : q % 750 ≠ 499 := by
    intro h499
    have h125 := h750iff.mpr h499
    have h3 : 3 ≤ (1 + q).factorization 5 :=
      (hp5.pow_dvd_iff_le_factorization (by omega)).mp h125
    omega
  have hno5 : ∀ r ∈ ((n.primeFactors.erase 2).erase 5).erase q,
      ¬ 5 ∣ 1 + r ^ n.factorization r := by
    intro r hr hd
    have h1 : 1 ≤ (1 + r ^ n.factorization r).factorization 5 :=
      (hp5.dvd_iff_one_le_factorization (by positivity)).mp hd
    have hle := Finset.add_sum_erase (((n.primeFactors.erase 2).erase 5).erase q)
      (fun x => (1 + x ^ n.factorization x).factorization 5) hr
    omega
  have hmod5_4 : ∀ r ∈ n.primeFactors, r ≠ q → r % 5 = 4 →
      r ∈ S ∧ n.factorization r % 2 = 0 := by
    intro r hrpf hrq hr5
    have hrer : r ∈ ((n.primeFactors.erase 2).erase 5).erase q :=
      Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨by omega,
        Finset.mem_erase.mpr ⟨by omega, hrpf⟩⟩⟩
    have hrno5 := hno5 r hrer
    have hrev : n.factorization r % 2 = 0 := by
      by_contra hodd_mod
      have hodd : Odd (n.factorization r) := Nat.odd_iff.mpr (by omega)
      have h5r1 : 5 ∣ r + 1 := ⟨r / 5 + 1, by omega⟩
      have hdvd : r + 1 ∣ 1 + r ^ n.factorization r := by
        rw [add_comm 1 (r ^ n.factorization r)]
        simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow r 1 hodd
      exact hrno5 (h5r1.trans hdvd)
    have hrpos := fact_pos hrpf
    have hrp := Nat.prime_of_mem_primeFactors hrpf
    have hrsq : r ^ 2 ∣ n := (hrp.pow_dvd_iff_le_factorization hn0).mpr (by omega)
    exact ⟨(hS r).mpr ⟨hrp, by omega, hrsq⟩, hrev⟩
  have hrep4 : ∀ r ∈ S, r % 3 = 2 → (r % 5 = 2 ∨ r % 5 = 3) →
      n.factorization r % 4 = 0 := by
    intro r hrS hr3 hr5
    obtain ⟨hrp, hr2, hrsq⟩ := (hS r).mp hrS
    have hrpf : r ∈ n.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hrp, (dvd_pow_self r (by norm_num)).trans hrsq, hn0⟩
    have hrq : r ≠ q := by
      rintro rfl
      omega
    have hr5ne : r ≠ 5 := by
      rcases hr5 with h2 | h3 <;> omega
    have hrer : r ∈ ((n.primeFactors.erase 2).erase 5).erase q :=
      Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hr5ne, Finset.mem_erase.mpr ⟨hr2, hrpf⟩⟩⟩
    have hrno5 := hno5 r hrer
    have hrev := hEven r hrpf hr3
    by_contra hne4
    have hm2 : n.factorization r % 4 = 2 := by omega
    have h5d : 5 ∣ r ^ 2 + 1 := by
      rcases hr5 with h2 | h3
      · exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.pow_mod, h2])
      · exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, Nat.pow_mod, h3])
    have h5c : 5 ∣ 1 + r ^ n.factorization r := by
      rw [add_comm]
      exact h5d.trans (odd_mul_pow_add_one (d := 2) hm2)
    exact hrno5 h5c
  have hv7 : 7 ∣ n → 3 ≤ n.factorization 7 := by
    intro h7d
    have h7pf : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h7d, hn0⟩
    have h7er : 7 ∈ ((n.primeFactors.erase 2).erase 5).erase q :=
      Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by norm_num,
        Finset.mem_erase.mpr ⟨by norm_num, h7pf⟩⟩⟩
    have hno7 := hno5 7 h7er
    have h7pos := fact_pos h7pf
    have h7ne2 : n.factorization 7 ≠ 2 := by
      intro h2
      rw [h2] at hno7
      norm_num at hno7
    omega
  exact ⟨hq750, hvq5, hno5, hmod5_4, hrep4, hv7⟩

-- Section 3. Sharper weight lower bounds in Regimes 1, 2, and 3.

theorem bound_v5_eq_two {n q : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3n : ¬ 3 ∣ n) (ha8 : padicValNat 2 n % 8 = 0) (ha125 : 125 ≤ padicValNat 2 n)
    (hq2 : ∀ r ∈ n.primeFactors, r % 3 = 2 → n.factorization r % 2 = 0)
    (hcard : n.primeFactors.card % 2 = 1) (h5S : 5 ∈ S) (hv5 : n.factorization 5 = 2)
    (hv7 : 7 ∣ n → 3 ≤ n.factorization 7)
    (hz257 : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z)
    (hqpf : q ∈ n.primeFactors) (hvq : n.factorization q = 1)
    (hq150 : q % 150 = 49) (hq199 : 199 ≤ q)
    (hno5 : ∀ r ∈ ((n.primeFactors.erase 2).erase 5).erase q, ¬ 5 ∣ 1 + r ^ n.factorization r) :
    872 ≤ padicValNat 2 n ∧ (¬ 7 ∣ n → 880 ≤ padicValNat 2 n) := by
  have hn : n ≠ 0 := h.2.ne'
  set T := n.primeFactors.erase 2
  have hTmem : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∈ n.primeFactors := by
    intro r hr
    have hr1 := Finset.mem_of_mem_erase hr
    refine ⟨Nat.prime_of_mem_primeFactors hr1, Finset.ne_of_mem_erase hr, ?_, hr1⟩
    rintro rfl
    exact h3n (Nat.dvd_of_mem_primeFactors hr1)
  obtain ⟨h5p, h52, h5sq⟩ := (hS 5).mp h5S
  have h5T : 5 ∈ T := Finset.mem_erase.mpr ⟨h52,
    Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn⟩⟩
  have hqT : q ∈ T := Finset.mem_erase.mpr ⟨by omega, hqpf⟩
  have hq5 : q ∈ T.erase 5 := Finset.mem_erase.mpr ⟨by omega, hqT⟩
  set R := (T.erase 5).erase q
  set R' := R.erase 7
  have hR'T : ∀ r ∈ R', r ∈ T := fun r hr =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
  have hpeel : ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (26 / 25 : ℚ) * ((200 / 199 : ℚ) * ∏ r ∈ R, (1 + 1 / (r : ℚ) ^ n.factorization r)) := by
    rw [← Finset.mul_prod_erase T _ h5T, ← Finset.mul_prod_erase (T.erase 5) _ hq5]
    have h5f : 1 + 1 / ((5 : ℕ) : ℚ) ^ n.factorization 5 = 26 / 25 := by rw [hv5]; norm_num
    have hqf : 1 + 1 / ((q : ℕ) : ℚ) ^ n.factorization q ≤ 200 / 199 := by
      rw [hvq, pow_one]
      have hqge : (199 : ℚ) ≤ q := by exact_mod_cast hq199
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 199) hqge
      linarith
    rw [h5f]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hqf (Finset.prod_nonneg fun _ _ => by positivity))
      (by positivity)
  set U1 := R'.filter (fun r => r % 3 = 1 ∧ r % 5 ≠ 4)
  set U2 := R'.filter (fun r => ¬ (r % 3 = 1 ∧ r % 5 ≠ 4))
  have hR'split : ∏ r ∈ R', (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (∏ r ∈ U1, (1 + 1 / (r : ℚ))) * ∏ r ∈ U2, (1 + 1 / (r : ℚ) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R' (fun r => r % 3 = 1 ∧ r % 5 ≠ 4)]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro r hr
      have hrT := hR'T r (Finset.mem_filter.mp hr).1
      exact factor_le_one (hTmem r hrT).1.one_lt.le (fact_pos (hTmem r hrT).2.2.2)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro r hr
      obtain ⟨hrR', hnot⟩ := Finset.mem_filter.mp hr
      have hrR := Finset.mem_of_mem_erase hrR'
      obtain ⟨hp, _, hp3, hpf⟩ := hTmem r (hR'T r hrR')
      have he1 := fact_pos hpf
      have he2 : 2 ≤ n.factorization r := by
        by_cases h1 : r % 3 = 1
        · have h54 : r % 5 = 4 := by by_contra hne; exact hnot ⟨h1, hne⟩
          have hne1 : n.factorization r ≠ 1 := by
            intro heq
            have h5d : 5 ∣ 1 + r ^ n.factorization r := by
              rw [heq, pow_one]
              exact ⟨r / 5 + 1, by omega⟩
            exact hno5 r hrR h5d
          omega
        · have hr3 : r % 3 = 2 := by
            have : r % 3 ≠ 0 := fun h0 =>
              hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
                (Nat.dvd_of_mod_eq_zero h0)).symm
            omega
          have := hq2 r hpf hr3
          omega
      exact factor_le_two hp.one_lt.le he2
  have hU2 : ∏ r ∈ U2, (1 + 1 / (r : ℚ) ^ 2) ≤
      (10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100)) := by
    apply c2_no5_bound
    intro u hu
    obtain ⟨huR', hnot⟩ := Finset.mem_filter.mp hu
    have huR := Finset.mem_of_mem_erase huR'
    have hu5 : u ≠ 5 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase huR)
    obtain ⟨hp, hp2, hp3, _⟩ := hTmem u (hR'T u huR')
    have hodd : u % 2 = 1 := by
      rcases hp.eq_two_or_odd with e | e
      · exact absurd e hp2
      · exact e
    have h3ne : u % 3 ≠ 0 := fun h0 =>
      hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
    refine ⟨hp, hu5, ?_⟩
    by_cases h1 : u % 3 = 1
    · have h54 : u % 5 = 4 := by by_contra hne; exact hnot ⟨h1, hne⟩
      exact Or.inr (by omega)
    · exact Or.inl (by omega)
  obtain ⟨z, hzS, hz3, hz257⟩ := hz257
  obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
  have hzT : z ∈ T := Finset.mem_erase.mpr ⟨hz2,
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩⟩
  have hzq : z ≠ q := by rintro rfl; omega
  have hzR : z ∈ R := Finset.mem_erase.mpr ⟨hzq, Finset.mem_erase.mpr ⟨by omega, hzT⟩⟩
  have hU1sub : U1 ⊆ R.erase z := by
    intro x hx
    obtain ⟨hxR', hx1, _⟩ := Finset.mem_filter.mp hx
    have hxz : x ≠ z := by rintro rfl; omega
    exact Finset.mem_erase.mpr ⟨hxz, Finset.mem_of_mem_erase hxR'⟩
  have hU1le : U1.card ≤ (R.erase z).card := Finset.card_le_card hU1sub
  have hc1 : (R.erase z).card + 1 = R.card := Finset.card_erase_add_one hzR
  have hc2 : R.card + 1 = (T.erase 5).card := Finset.card_erase_add_one hq5
  have hc3 : (T.erase 5).card + 1 = T.card := Finset.card_erase_add_one h5T
  have hcardT : T.card ≤ padicValNat 2 n := card_odd_even_le h hcard (by omega)
  have hk_le : U1.card + 3 ≤ padicValNat 2 n := by omega
  have h7notU1 : 7 ∉ U1 := fun h7 => Finset.notMem_erase 7 R (Finset.mem_filter.mp h7).1
  have hins_card : (insert 7 U1).card = U1.card + 1 := Finset.card_insert_of_notMem h7notU1
  have hins_prod : ∏ t ∈ insert 7 U1, (1 + 1 / (t : ℚ)) =
      (8 / 7 : ℚ) * ∏ t ∈ U1, (1 + 1 / (t : ℚ)) := by
    rw [Finset.prod_insert h7notU1, show (1 : ℚ) + 1 / ((7 : ℕ) : ℚ) = 8 / 7 by norm_num]
  have hT1 := list_bound 3600 (by norm_num) (fun u => u.Prime ∧ u % 3 = 1 ∧ u % 5 ≠ 4) _
    p1_no5_pairwise p1_no5_pos 0 (fun u hu _ hux => by
      have hodd : u % 2 = 1 := by
        rcases hu.1.eq_two_or_odd with e | e
        · omega
        · exact e
      have h6 : u % 6 = 1 := by omega
      have h7 : 7 ≤ u := by have := hu.1.two_le; omega
      have heq : 6 * (u / 6) + 1 = u := by omega
      rw [← heq]
      exact p1_no5_complete (u / 6) (by omega) (by
        rw [heq]
        have h54 : (u % 5 != 4) = true := bne_iff_ne.mpr hu.2.2
        simp [h7, h54, prime_sieve_3600 hu.1]))
    (insert 7 U1) (fun t ht => by
      rcases Finset.mem_insert.mp ht with rfl | htU1
      · exact ⟨⟨by norm_num, by norm_num, by norm_num⟩, Nat.zero_le 7⟩
      · obtain ⟨htR', ht1⟩ := Finset.mem_filter.mp htU1
        exact ⟨⟨(hTmem t (hR'T t htR')).1, ht1⟩, Nat.zero_le t⟩)
  have hpos : ∀ x ∈ [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583], 0 < x := fun x hx => (p1_no5_pos x hx).1
  have hW := weight_eq h
  rw [fact2_eq n] at hW
  have hT0 : (0 : ℚ) ≤ ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
    Finset.prod_nonneg fun _ _ => by positivity
  constructor
  · by_contra hlt
    have ha_le : padicValNat 2 n ≤ 864 := by omega
    have htake_le : (([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].take (insert 7 U1).card).map
        (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 2162927 / 1250000 := by
      have hmono := take_mono _ hpos (show (insert 7 U1).card ≤ 862 by omega)
      have htake : [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].take 862 = [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583] :=
        List.take_of_length_le (by rw [p1_no5_len]; norm_num)
      rw [htake] at hmono
      exact hmono.trans prod_p1_no5
    have hexp_le : (1 + 1 / (3600 : ℚ)) ^ ((insert 7 U1).card - [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].length) ≤
        (3600 : ℚ) / (3600 - 675) := by
      rw [p1_no5_len]
      have hsub : (insert 7 U1).card - 187 ≤ 675 := by omega
      exact (pow_le_pow_right₀ (by norm_num) hsub).trans
        (by simpa using pow_one_add_inv_le (X := 3600) (by norm_num) 675 (by norm_num))
    have hins_le : (8 / 7 : ℚ) * ∏ t ∈ U1, (1 + 1 / (t : ℚ)) ≤
        (2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 675)) := by
      rw [← hins_prod]
      exact hT1.trans (mul_le_mul htake_le hexp_le (by positivity) (by positivity))
    have hU1_le : ∏ t ∈ U1, (1 + 1 / (t : ℚ)) ≤
        (7 / 8 : ℚ) * ((2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 675))) := by linarith
    have hR'_le : ∏ r ∈ R', (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        ((7 / 8 : ℚ) * ((2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 675)))) *
        ((10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100))) :=
      hR'split.trans (mul_le_mul hU1_le hU2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
    have hR_le : ∏ r ∈ R, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (344 / 343 : ℚ) * ∏ r ∈ R', (1 + 1 / (r : ℚ) ^ n.factorization r) := by
      by_cases h7R : 7 ∈ R
      · rw [← Finset.mul_prod_erase R _ h7R]
        have h7T : 7 ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h7R)
        have he7 : 3 ≤ n.factorization 7 := hv7 (Nat.dvd_of_mem_primeFactors (hTmem 7 h7T).2.2.2)
        have h7pow : (343 : ℚ) ≤ (7 : ℚ) ^ n.factorization 7 := by
          have : 7 ^ 3 ≤ 7 ^ n.factorization 7 := Nat.pow_le_pow_right (by norm_num) he7
          simpa using (by exact_mod_cast this : ((7 ^ 3 : ℕ) : ℚ) ≤ ((7 ^ n.factorization 7 : ℕ) : ℚ))
        have h7f : 1 + 1 / (7 : ℚ) ^ n.factorization 7 ≤ 344 / 343 := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 343) h7pow
          linarith
        exact mul_le_mul_of_nonneg_right h7f (Finset.prod_nonneg fun _ _ => by positivity)
      · have heq : R' = R := Finset.erase_eq_of_notMem h7R
        rw [heq]
        have hp0 : (0 : ℚ) ≤ ∏ r ∈ R, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
          Finset.prod_nonneg fun _ _ => by positivity
        exact le_mul_of_one_le_left hp0 (by norm_num)
    have hprod : ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (26 / 25 : ℚ) * ((200 / 199 : ℚ) * ((344 / 343 : ℚ) *
          (((7 / 8 : ℚ) * ((2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 675)))) *
          ((10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100)))))) := by
      refine hpeel.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
      exact hR_le.trans (mul_le_mul_of_nonneg_left hR'_le (by positivity))
    have hmul := mul_le_mul (two_factor_le ha125) hprod hT0 (by positivity)
    rw [hW] at hmul
    norm_num at hmul
  · intro h7n
    by_contra hlt
    have ha_le : padicValNat 2 n ≤ 872 := by omega
    have htake_le : (([7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].take (insert 7 U1).card).map
        (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 2162927 / 1250000 := by
      have hmono := take_mono _ hpos (show (insert 7 U1).card ≤ 870 by omega)
      have htake : [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].take 870 = [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583] :=
        List.take_of_length_le (by rw [p1_no5_len]; norm_num)
      rw [htake] at hmono
      exact hmono.trans prod_p1_no5
    have hexp_le : (1 + 1 / (3600 : ℚ)) ^ ((insert 7 U1).card - [7, 13, 31, 37, 43, 61, 67, 73, 97, 103, 127, 151, 157, 163, 181, 193, 211, 223, 241, 271, 277, 283, 307, 313, 331, 337, 367, 373, 397, 421, 433, 457, 463, 487, 523, 541, 547, 571, 577, 601, 607, 613, 631, 643, 661, 673, 691, 727, 733, 751, 757, 787, 811, 823, 853, 877, 883, 907, 937, 967, 991, 997, 1021, 1033, 1051, 1063, 1087, 1093, 1117, 1123, 1153, 1171, 1201, 1213, 1231, 1237, 1291, 1297, 1303, 1321, 1327, 1381, 1423, 1447, 1453, 1471, 1483, 1531, 1543, 1567, 1597, 1621, 1627, 1657, 1663, 1693, 1723, 1741, 1747, 1753, 1777, 1783, 1801, 1831, 1861, 1867, 1873, 1933, 1951, 1987, 1993, 2011, 2017, 2053, 2083, 2113, 2131, 2137, 2143, 2161, 2203, 2221, 2251, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2437, 2467, 2473, 2503, 2521, 2551, 2557, 2593, 2617, 2647, 2671, 2677, 2683, 2707, 2713, 2731, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3037, 3061, 3067, 3121, 3163, 3181, 3187, 3217, 3253, 3271, 3301, 3307, 3313, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3511, 3517, 3541, 3547, 3571, 3583].length) ≤
        (3600 : ℚ) / (3600 - 683) := by
      rw [p1_no5_len]
      have hsub : (insert 7 U1).card - 187 ≤ 683 := by omega
      exact (pow_le_pow_right₀ (by norm_num) hsub).trans
        (by simpa using pow_one_add_inv_le (X := 3600) (by norm_num) 683 (by norm_num))
    have hins_le : (8 / 7 : ℚ) * ∏ t ∈ U1, (1 + 1 / (t : ℚ)) ≤
        (2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 683)) := by
      rw [← hins_prod]
      exact hT1.trans (mul_le_mul htake_le hexp_le (by positivity) (by positivity))
    have hU1_le : ∏ t ∈ U1, (1 + 1 / (t : ℚ)) ≤
        (7 / 8 : ℚ) * ((2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 683))) := by linarith
    have hR'_le : ∏ r ∈ R', (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        ((7 / 8 : ℚ) * ((2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 683)))) *
        ((10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100))) :=
      hR'split.trans (mul_le_mul hU1_le hU2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
    have h7notR : 7 ∉ R := fun h7R =>
      h7n (Nat.dvd_of_mem_primeFactors (hTmem 7 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h7R))).2.2.2)
    have hR_eq : R' = R := Finset.erase_eq_of_notMem h7notR
    rw [hR_eq] at hR'_le
    have hprod : ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (26 / 25 : ℚ) * ((200 / 199 : ℚ) *
          (((7 / 8 : ℚ) * ((2162927 / 1250000 : ℚ) * ((3600 : ℚ) / (3600 - 683)))) *
          ((10209583 / 10000000 : ℚ) * ((1765 / 1764) * (8101 / 8100))))) :=
      hpeel.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR'_le (by positivity)) (by positivity))
    have hmul := mul_le_mul (two_factor_le ha125) hprod hT0 (by positivity)
    rw [hW] at hmul
    norm_num at hmul

theorem bound_v5_ge_four {n : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3n : ¬ 3 ∣ n) (ha8 : padicValNat 2 n % 8 = 0) (ha125 : 125 ≤ padicValNat 2 n)
    (hq2 : ∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0)
    (hcard : n.primeFactors.card % 2 = 1) (h5S : 5 ∈ S) (hv5 : 4 ≤ n.factorization 5)
    (h7ne : n.factorization 7 ≠ 1) (hz257 : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z) :
    616 ≤ padicValNat 2 n ∧ (¬ 7 ∣ n → 680 ≤ padicValNat 2 n) := by
  have hn : n ≠ 0 := h.2.ne'
  set T := n.primeFactors.erase 2
  have hTmem : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ∈ n.primeFactors := by
    intro r hr
    have hr1 := Finset.mem_of_mem_erase hr
    refine ⟨Nat.prime_of_mem_primeFactors hr1, Finset.ne_of_mem_erase hr, ?_, hr1⟩
    rintro rfl
    exact h3n (Nat.dvd_of_mem_primeFactors hr1)
  obtain ⟨h5p, h52, h5sq⟩ := (hS 5).mp h5S
  have h5T : 5 ∈ T := Finset.mem_erase.mpr ⟨h52,
    Nat.mem_primeFactors.mpr ⟨h5p, (dvd_pow_self 5 (by norm_num)).trans h5sq, hn⟩⟩
  set T' := T.erase 5
  set T'' := T'.erase 7
  have hT''T : ∀ r ∈ T'', r ∈ T := fun r hr =>
    Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr)
  have hpeel5 : ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (626 / 625 : ℚ) * ∏ r ∈ T', (1 + 1 / (r : ℚ) ^ n.factorization r) := by
    rw [← Finset.mul_prod_erase T _ h5T]
    have h5pow : (625 : ℚ) ≤ (5 : ℚ) ^ n.factorization 5 := by
      have : 5 ^ 4 ≤ 5 ^ n.factorization 5 := Nat.pow_le_pow_right (by norm_num) hv5
      simpa using (by exact_mod_cast this : ((5 ^ 4 : ℕ) : ℚ) ≤ ((5 ^ n.factorization 5 : ℕ) : ℚ))
    have h5f : 1 + 1 / (5 : ℚ) ^ n.factorization 5 ≤ 626 / 625 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 625) h5pow
      linarith
    exact mul_le_mul_of_nonneg_right h5f (Finset.prod_nonneg fun _ _ => by positivity)
  set W1 := T''.filter (fun r => r % 3 = 1)
  set W2 := T''.filter (fun r => ¬ r % 3 = 1)
  have hT''split : ∏ r ∈ T'', (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
      (∏ r ∈ W1, (1 + 1 / (r : ℚ))) * ∏ r ∈ W2, (1 + 1 / (r : ℚ) ^ 2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not T'' (fun r => r % 3 = 1)]
    apply mul_le_mul _ _ (Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => by positivity)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro r hr
      have hrT := hT''T r (Finset.mem_filter.mp hr).1
      exact factor_le_one (hTmem r hrT).1.one_lt.le (fact_pos (hTmem r hrT).2.2.2)
    · apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro r hr
      obtain ⟨hrT'', hnot1⟩ := Finset.mem_filter.mp hr
      obtain ⟨hp, _, hp3, hpf⟩ := hTmem r (hT''T r hrT'')
      have hr3 : r % 3 = 2 := by
        have : r % 3 ≠ 0 := fun h0 =>
          hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
            (Nat.dvd_of_mod_eq_zero h0)).symm
        omega
      have he1 := fact_pos hpf
      have hev := hq2 r hpf hr3
      exact factor_le_two hp.one_lt.le (by omega)
  have h5notW2 : 5 ∉ W2 := fun h5 =>
    Finset.notMem_erase 5 T (Finset.mem_of_mem_erase (Finset.mem_filter.mp h5).1)
  have hins5 := c2_all_bound (insert 5 W2) (fun u hu => by
    rcases Finset.mem_insert.mp hu with rfl | huW2
    · exact ⟨by norm_num, by norm_num⟩
    · obtain ⟨huT'', hnot1⟩ := Finset.mem_filter.mp huW2
      obtain ⟨hp, hp2, hp3, _⟩ := hTmem u (hT''T u huT'')
      have hodd : u % 2 = 1 := by
        rcases hp.eq_two_or_odd with e | e
        · exact absurd e hp2
        · exact e
      have h3ne : u % 3 ≠ 0 := fun h0 =>
        hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      exact ⟨hp, by omega⟩)
  rw [Finset.prod_insert h5notW2, show (1 : ℚ) + 1 / ((5 : ℕ) : ℚ) ^ 2 = 26 / 25 by norm_num] at hins5
  have hW2 : ∏ u ∈ W2, (1 + 1 / (u : ℚ) ^ 2) ≤
      (25 / 26 : ℚ) * ((10585029 / 10000000 : ℚ) * (1765 / 1764)) := by linarith
  obtain ⟨z, hzS, hz3, hz257⟩ := hz257
  obtain ⟨hzp, hz2, hzsq⟩ := (hS z).mp hzS
  have hzT : z ∈ T := Finset.mem_erase.mpr ⟨hz2,
    Nat.mem_primeFactors.mpr ⟨hzp, (dvd_pow_self z (by norm_num)).trans hzsq, hn⟩⟩
  have hzT' : z ∈ T' := Finset.mem_erase.mpr ⟨by omega, hzT⟩
  have hW1sub : W1 ⊆ T'.erase z := by
    intro x hx
    obtain ⟨hxT'', hx1⟩ := Finset.mem_filter.mp hx
    have hxz : x ≠ z := by rintro rfl; omega
    exact Finset.mem_erase.mpr ⟨hxz, Finset.mem_of_mem_erase hxT''⟩
  have hW1le : W1.card ≤ (T'.erase z).card := Finset.card_le_card hW1sub
  have hc1 : (T'.erase z).card + 1 = T'.card := Finset.card_erase_add_one hzT'
  have hc2 : T'.card + 1 = T.card := Finset.card_erase_add_one h5T
  have hcardT : T.card ≤ padicValNat 2 n := card_odd_even_le h hcard (by omega)
  have hk_le : W1.card + 2 ≤ padicValNat 2 n := by omega
  have hT1 := list_bound 3600 (by norm_num) (fun u => u.Prime ∧ u % 3 = 1 ∧ u ≠ 7) _
    p1_no7_pairwise p1_no7_pos 0 (fun u hu _ hux => by
      have hodd : u % 2 = 1 := by
        rcases hu.1.eq_two_or_odd with e | e
        · omega
        · exact e
      have h6 : u % 6 = 1 := by omega
      have h13 : 13 ≤ u := by have := hu.1.two_le; have := hu.2.2; omega
      have heq : 6 * (u / 6) + 1 = u := by omega
      rw [← heq]
      exact p1_no7_complete (u / 6) (by omega) (by
        rw [heq]; simp [h13, prime_sieve_3600 hu.1]))
    W1 (fun t ht => by
      obtain ⟨htT'', ht1⟩ := Finset.mem_filter.mp ht
      have ht7 : t ≠ 7 := Finset.ne_of_mem_erase htT''
      exact ⟨⟨(hTmem t (hT''T t htT'')).1, ht1, ht7⟩, Nat.zero_le t⟩)
  have hpos : ∀ x ∈ [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583], 0 < x := fun x hx => (p1_no7_pos x hx).1
  have hW := weight_eq h
  rw [fact2_eq n] at hW
  have hT0 : (0 : ℚ) ≤ ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) :=
    Finset.prod_nonneg fun _ _ => by positivity
  constructor
  · by_contra hlt
    have ha_le : padicValNat 2 n ≤ 608 := by omega
    have htake_le : (([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].take W1.card).map
        (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 8643207 / 5000000 := by
      have hmono := take_mono _ hpos (show W1.card ≤ 606 by omega)
      have htake : [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].take 606 = [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583] :=
        List.take_of_length_le (by rw [p1_no7_len]; norm_num)
      rw [htake] at hmono
      exact hmono.trans prod_p1_no7
    have hexp_le : (1 + 1 / (3600 : ℚ)) ^ (W1.card - [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].length) ≤
        (3600 : ℚ) / (3600 - 360) := by
      rw [p1_no7_len]
      have hsub : W1.card - 246 ≤ 360 := by omega
      exact (pow_le_pow_right₀ (by norm_num) hsub).trans
        (by simpa using pow_one_add_inv_le (X := 3600) (by norm_num) 360 (by norm_num))
    have hW1_le : ∏ t ∈ W1, (1 + 1 / (t : ℚ)) ≤
        (8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 360)) :=
      hT1.trans (mul_le_mul htake_le hexp_le (by positivity) (by positivity))
    have hT''_le : ∏ r ∈ T'', (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        ((8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 360))) *
        ((25 / 26 : ℚ) * ((10585029 / 10000000 : ℚ) * (1765 / 1764))) :=
      hT''split.trans (mul_le_mul hW1_le hW2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
    have hT'_le : ∏ r ∈ T', (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (50 / 49 : ℚ) * ∏ r ∈ T'', (1 + 1 / (r : ℚ) ^ n.factorization r) := by
      by_cases h7T' : 7 ∈ T'
      · rw [← Finset.mul_prod_erase T' _ h7T']
        have h7T : 7 ∈ T := Finset.mem_of_mem_erase h7T'
        have he1 := fact_pos (hTmem 7 h7T).2.2.2
        have h7f : 1 + 1 / ((7 : ℕ) : ℚ) ^ n.factorization 7 ≤ 50 / 49 := by
          have he2 : 2 ≤ n.factorization 7 := by omega
          have h7pow : (49 : ℚ) ≤ ((7 : ℕ) : ℚ) ^ n.factorization 7 := by
            have : 7 ^ 2 ≤ 7 ^ n.factorization 7 := Nat.pow_le_pow_right (by norm_num) he2
            simpa using (by exact_mod_cast this : ((7 ^ 2 : ℕ) : ℚ) ≤ ((7 ^ n.factorization 7 : ℕ) : ℚ))
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 49) h7pow
          linarith only [this]
        exact mul_le_mul_of_nonneg_right h7f (Finset.prod_nonneg fun _ _ => by positivity)
      · have heq : T'' = T' := Finset.erase_eq_of_notMem h7T'
        rw [heq]
        have hp0 : (0 : ℚ) ≤ ∏ r ∈ T', (1 + 1 / (r : ℚ) ^ n.factorization r) :=
          Finset.prod_nonneg fun _ _ => by positivity
        exact le_mul_of_one_le_left hp0 (by norm_num)
    have hprod : ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (626 / 625 : ℚ) * ((50 / 49 : ℚ) *
          (((8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 360))) *
          ((25 / 26 : ℚ) * ((10585029 / 10000000 : ℚ) * (1765 / 1764))))) :=
      hpeel5.trans (mul_le_mul_of_nonneg_left
        (hT'_le.trans (mul_le_mul_of_nonneg_left hT''_le (by positivity))) (by positivity))
    have hmul := mul_le_mul (two_factor_le ha125) hprod hT0 (by positivity)
    rw [hW] at hmul
    norm_num at hmul
  · intro h7n
    by_contra hlt
    have ha_le : padicValNat 2 n ≤ 672 := by omega
    have htake_le : (([13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].take W1.card).map
        (fun h : ℕ => 1 + 1 / (h : ℚ))).prod ≤ 8643207 / 5000000 := by
      have hmono := take_mono _ hpos (show W1.card ≤ 670 by omega)
      have htake : [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].take 670 = [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583] :=
        List.take_of_length_le (by rw [p1_no7_len]; norm_num)
      rw [htake] at hmono
      exact hmono.trans prod_p1_no7
    have hexp_le : (1 + 1 / (3600 : ℚ)) ^ (W1.card - [13, 19, 31, 37, 43, 61, 67, 73, 79, 97, 103, 109, 127, 139, 151, 157, 163, 181, 193, 199, 211, 223, 229, 241, 271, 277, 283, 307, 313, 331, 337, 349, 367, 373, 379, 397, 409, 421, 433, 439, 457, 463, 487, 499, 523, 541, 547, 571, 577, 601, 607, 613, 619, 631, 643, 661, 673, 691, 709, 727, 733, 739, 751, 757, 769, 787, 811, 823, 829, 853, 859, 877, 883, 907, 919, 937, 967, 991, 997, 1009, 1021, 1033, 1039, 1051, 1063, 1069, 1087, 1093, 1117, 1123, 1129, 1153, 1171, 1201, 1213, 1231, 1237, 1249, 1279, 1291, 1297, 1303, 1321, 1327, 1381, 1399, 1423, 1429, 1447, 1453, 1459, 1471, 1483, 1489, 1531, 1543, 1549, 1567, 1579, 1597, 1609, 1621, 1627, 1657, 1663, 1669, 1693, 1699, 1723, 1741, 1747, 1753, 1759, 1777, 1783, 1789, 1801, 1831, 1861, 1867, 1873, 1879, 1933, 1951, 1987, 1993, 1999, 2011, 2017, 2029, 2053, 2083, 2089, 2113, 2131, 2137, 2143, 2161, 2179, 2203, 2221, 2239, 2251, 2269, 2281, 2287, 2293, 2311, 2341, 2347, 2371, 2377, 2383, 2389, 2437, 2467, 2473, 2503, 2521, 2539, 2551, 2557, 2593, 2617, 2647, 2659, 2671, 2677, 2683, 2689, 2707, 2713, 2719, 2731, 2749, 2767, 2791, 2797, 2803, 2833, 2851, 2857, 2887, 2917, 2953, 2971, 3001, 3019, 3037, 3049, 3061, 3067, 3079, 3109, 3121, 3163, 3169, 3181, 3187, 3217, 3229, 3253, 3259, 3271, 3301, 3307, 3313, 3319, 3331, 3343, 3361, 3373, 3391, 3433, 3457, 3463, 3469, 3499, 3511, 3517, 3529, 3541, 3547, 3559, 3571, 3583].length) ≤
        (3600 : ℚ) / (3600 - 424) := by
      rw [p1_no7_len]
      have hsub : W1.card - 246 ≤ 424 := by omega
      exact (pow_le_pow_right₀ (by norm_num) hsub).trans
        (by simpa using pow_one_add_inv_le (X := 3600) (by norm_num) 424 (by norm_num))
    have hW1_le : ∏ t ∈ W1, (1 + 1 / (t : ℚ)) ≤
        (8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 424)) :=
      hT1.trans (mul_le_mul htake_le hexp_le (by positivity) (by positivity))
    have hT''_le : ∏ r ∈ T'', (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        ((8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 424))) *
        ((25 / 26 : ℚ) * ((10585029 / 10000000 : ℚ) * (1765 / 1764))) :=
      hT''split.trans (mul_le_mul hW1_le hW2 (Finset.prod_nonneg fun _ _ => by positivity) (by positivity))
    have h7notT' : 7 ∉ T' := fun h7T' =>
      h7n (Nat.dvd_of_mem_primeFactors (hTmem 7 (Finset.mem_of_mem_erase h7T')).2.2.2)
    have hT'_eq : T'' = T' := Finset.erase_eq_of_notMem h7notT'
    rw [hT'_eq] at hT''_le
    have hprod : ∏ r ∈ T, (1 + 1 / (r : ℚ) ^ n.factorization r) ≤
        (626 / 625 : ℚ) *
          (((8643207 / 5000000 : ℚ) * ((3600 : ℚ) / (3600 - 424))) *
          ((25 / 26 : ℚ) * ((10585029 / 10000000 : ℚ) * (1765 / 1764)))) :=
      hpeel5.trans (mul_le_mul_of_nonneg_left hT''_le (by positivity))
    have hmul := mul_le_mul (two_factor_le ha125) hprod hT0 (by positivity)
    rw [hW] at hmul
    norm_num at hmul

-- Section 4. Main reduction theorem.

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), ?_⟩
  intro n hn S hS hCard hNo3 ha8 ha488 hSimple hEven hOddCard hSupplier hOrder hOddSupply
    hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5S h7ne hSimpleQ
  obtain ⟨q, hqpf, hvq, hq150, hq199⟩ := hSimpleQ
  obtain ⟨hv5ge2, hv5ev, hledger⟩ := five_valuation_ledger hn hS ha8 hEven h5S
  obtain ⟨hq5ge2, h750iff, h3750iff⟩ := simple_supplier_five_powers hq150 hq199
  have h5prop := five_component_propagation hn hS hEven h5S
  have hz257 : ∃ z ∈ S, z % 3 = 2 ∧ 257 ≤ z := by
    obtain ⟨z, hzS, hz3, hzle, _⟩ := hOddSupply
    exact ⟨z, hzS, hz3, hzle⟩
  have hqer : q ∈ (n.primeFactors.erase 2).erase 5 :=
    Finset.mem_erase.mpr ⟨by omega, Finset.mem_erase.mpr ⟨by omega, hqpf⟩⟩
  have hsplit := Finset.add_sum_erase ((n.primeFactors.erase 2).erase 5)
    (fun r => (1 + r ^ n.factorization r).factorization 5) hqer
  rw [hvq, pow_one, hledger] at hsplit
  have hp5 : Nat.Prime 5 := by decide
  by_cases hOddQ : Odd ((1 + q).factorization 5)
  · have ⟨k, hk⟩ := hOddQ
    have hqge3 : 3 ≤ (1 + q).factorization 5 := by omega
    have h125 : 5 ^ 3 ∣ 1 + q :=
      (hp5.pow_dvd_iff_le_factorization (by omega)).mpr hqge3
    have hq750 : q % 750 = 499 := h750iff.mp h125
    have hq499 : 499 ≤ q := by omega
    have hv5ge4 : 4 ≤ n.factorization 5 := by omega
    have hOddRest : Odd (∑ r ∈ ((n.primeFactors.erase 2).erase 5).erase q,
        (1 + r ^ n.factorization r).factorization 5) := by
      rw [Nat.odd_iff]
      omega
    obtain ⟨r, hrer, hrOdd⟩ := exists_odd_in_finset_of_odd_sum hOddRest
    obtain ⟨hrq, hrer5⟩ := Finset.mem_erase.mp hrer
    obtain ⟨hr5, hrer2⟩ := Finset.mem_erase.mp hrer5
    obtain ⟨hr2, hrpf⟩ := Finset.mem_erase.mp hrer2
    obtain ⟨ha616, ha680⟩ := bound_v5_ge_four hn hS hNo3 ha8 (by omega) hEven hOddCard
      h5S hv5ge4 h7ne hz257
    have hle := h2 n hn S hS hCard hNo3 ha8 ha616 ha680 hSimple hEven hOddCard hSupplier
      hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5S hv5ge4 hv5ev h7ne h5prop
      ⟨q, hqpf, hvq, hq750, hq499, hOddQ, hqge3, r, hrpf, hr2, hr5, hrq, hrOdd⟩
    exact hle.trans ((le_max_left A2 A3).trans (le_max_right A1 _))
  · have hEvenQ : Even ((1 + q).factorization 5) := Nat.not_odd_iff_even.mp hOddQ
    by_cases hv5eq2 : n.factorization 5 = 2
    · obtain ⟨hq750, hvq5, hno5, hmod5_4, hrep4, hv7⟩ :=
        regime_v5_eq_two_props hn hS hEven h7ne hv5eq2 hledger hqpf hvq hq150 hq199
      have h13 : 13 ∣ n := h5prop.1 (by omega)
      obtain ⟨ha872, ha880⟩ := bound_v5_eq_two hn hS hNo3 ha8 (by omega) hEven hOddCard
        h5S hv5eq2 hv7 hz257 hqpf hvq hq150 hq199 hno5
      have hF3out' : 257 ∈ S →
          n.factorization 257 % 4 = 0 ∧
          (n.factorization 257 % 8 = 4 → 17 ∈ S) ∧
          (n.factorization 257 % 16 = 8 → 1601 ∈ S ∧ 15377 ∈ S) ∧
          (n.factorization 257 % 32 = 16 → 25409 ∈ S) := fun h257S =>
        ⟨hrep4 257 h257S (by norm_num) (Or.inl (by norm_num)),
          (hF3out h257S).2.1, (hF3out h257S).2.2.1, (hF3out h257S).2.2.2⟩
      have hF4out' : 65537 ∈ S →
          n.factorization 65537 % 4 = 0 ∧
          (n.factorization 65537 % 8 = 4 → 17 ∈ S) ∧
          (n.factorization 65537 % 16 = 8 → 257 ∈ S ∧ 311537 ∈ S) := fun h65S =>
        ⟨hrep4 65537 h65S (by norm_num) (Or.inl (by norm_num)),
          (hF4out h65S).2.1, (hF4out h65S).2.2⟩
      have hle := h1 n hn S hS hCard hNo3 ha8 ha872 ha880 hSimple hEven hOddCard hSupplier
        hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out' hF4out' hF5out h5S hv5eq2 h13 h7ne hv7
        hrep4 ⟨q, hqpf, hvq, hq150, hq750, hq199, hvq5, hno5, hmod5_4⟩
      exact hle.trans (le_max_left A1 _)
    · have hv5ge4 : 4 ≤ n.factorization 5 := by omega
      obtain ⟨ha616, ha680⟩ := bound_v5_ge_four hn hS hNo3 ha8 (by omega) hEven hOddCard
        h5S hv5ge4 h7ne hz257
      have hdich : (q % 3750 = 1249 ∧ 1249 ≤ q ∧ 4 ≤ (1 + q).factorization 5) ∨
          (q % 750 ≠ 499 ∧ (1 + q).factorization 5 = 2 ∧
            5 ^ 2 ∣ ∏ r ∈ ((n.primeFactors.erase 2).erase 5).erase q,
              (1 + r ^ n.factorization r)) := by
        obtain ⟨k, hk⟩ := hEvenQ
        by_cases hqge4 : 4 ≤ (1 + q).factorization 5
        · have h625 : 5 ^ 4 ∣ 1 + q :=
            (hp5.pow_dvd_iff_le_factorization (by omega)).mpr hqge4
          have hq3750 : q % 3750 = 1249 := h3750iff.mp h625
          exact Or.inl ⟨hq3750, by omega, hqge4⟩
        · have hvq5 : (1 + q).factorization 5 = 2 := by omega
          have hq750 : q % 750 ≠ 499 := by
            intro h499
            have h3 : 3 ≤ (1 + q).factorization 5 :=
              (hp5.pow_dvd_iff_le_factorization (by omega)).mp (h750iff.mpr h499)
            omega
          have hsum_ge2 : 2 ≤ ∑ r ∈ ((n.primeFactors.erase 2).erase 5).erase q,
              (1 + r ^ n.factorization r).factorization 5 := by omega
          have hnz : ∏ r ∈ ((n.primeFactors.erase 2).erase 5).erase q,
              (1 + r ^ n.factorization r) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
          have hdvd25 : 5 ^ 2 ∣ ∏ r ∈ ((n.primeFactors.erase 2).erase 5).erase q,
              (1 + r ^ n.factorization r) :=
            (hp5.pow_dvd_iff_le_factorization hnz).mpr
              (by rw [Nat.factorization_prod_apply (fun _ _ => by positivity)]; exact hsum_ge2)
          exact Or.inr ⟨hq750, hvq5, hdvd25⟩
      have hle := h3 n hn S hS hCard hNo3 ha8 ha616 ha680 hSimple hEven hOddCard hSupplier
        hOrder hOddSupply hF3 hF4 hF5 hF6 hF3out hF4out hF5out h5S hv5ge4 hv5ev h7ne h5prop
        ⟨q, hqpf, hvq, hq150, hq199, hEvenQ, hdich⟩
      exact hle.trans ((le_max_right A2 A3).trans (le_max_right A1 _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R2_H3_R1_H1_R1
