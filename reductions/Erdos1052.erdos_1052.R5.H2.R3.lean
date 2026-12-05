import OMAReductions.R_Erdos1052_erdos_1052_R5
import Mathlib

-- Reduction Erdos1052.erdos_1052.R5.H2.R3 of step Erdos1052.erdos_1052.R5.H2
-- Credit: @joffewilliam

/-!
# Small-Prime Elimination and Multiplicity/Parity Trichotomy for Linear Prime Bounds

Reduces `Erdos1052.erdos_1052.R5.H2` (`∃ A, ∀ n, IsUnitaryPerfect n → A < v_2(n) → ∀ q prime ∣ n, q ≤ 2 * v_2(n)`)
by establishing unconditionally:

1. **Unconditional elimination of `q = 2` and `q = 3`**: once `2 ≤ padicValNat 2 n`, every
   prime `q ∈ {2, 3}` satisfies `q ≤ 2 * padicValNat 2 n` automatically.
2. **Unconditional seed & odd-prime-count invariants**: via `OMA.R_Erdos1052_erdos_1052_R5`,
   every unitary perfect `n` satisfies `2 ^ padicValNat 2 n + 1 ∣ n` and
   `(n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1`.
3. **Multiplicity and exponent-parity arithmetic invariants for odd primes `q ≥ 5`**:
   - If `n.factorization q = 1` (simple odd prime), then `1 + q ∣ 2 * n`.
   - If `2 ≤ n.factorization q` and `Even (n.factorization q)`, then
     `(1 + q ^ n.factorization q) % 8 = 2` and `¬ 3 ∣ 1 + q ^ n.factorization q`.
   - If `3 ≤ n.factorization q` and `Odd (n.factorization q)`, then
     `1 + q ∣ 1 + q ^ n.factorization q` and `1 + q ∣ 2 * n`.

This splits `Erdos1052.erdos_1052.R5.H2` into three sharp disjoint prime-exponent regimes:
- `H1`: linear bound `q ≤ 2 * v_2(n)` for simple odd primes `5 ≤ q`, `q ∥ n`;
- `H2`: linear bound `q ≤ 2 * v_2(n)` for even-exponent repeated odd primes `5 ≤ q`;
- `H3`: linear bound `q ≤ 2 * v_2(n)` for odd-exponent repeated odd primes `5 ≤ q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R3

open Finset
open scoped BigOperators

/-- Linear prime bound `q ≤ 2 * v_2(n)` for simple odd primes `5 ≤ q` (`v_q(n) = 1`,
carrying `1 + q ∣ 2 * n`, `2 ^ a + 1 ∣ n`, and `ω_odd(n) ≤ a + 1`). -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₁ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → n.factorization q = 1 →
      1 + q ∣ 2 * n → q ≤ 2 * padicValNat 2 n

/-- Linear prime bound `q ≤ 2 * v_2(n)` for even-exponent repeated odd primes `5 ≤ q`
(`2 ≤ v_q(n)`, `Even (v_q(n))`, `(1 + q ^ e) % 8 = 2`, `¬ 3 ∣ 1 + q ^ e`). -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₂ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 2 ≤ n.factorization q → Even (n.factorization q) →
      (1 + q ^ n.factorization q) % 8 = 2 → ¬ 3 ∣ 1 + q ^ n.factorization q →
      q ≤ 2 * padicValNat 2 n

/-- Linear prime bound `q ≤ 2 * v_2(n)` for odd-exponent repeated odd primes `5 ≤ q`
(`3 ≤ v_q(n)`, `Odd (v_q(n))`, `1 + q ∣ 1 + q ^ e`, `1 + q ∣ 2 * n`). -/
def H3 : Prop :=
  ∃ A₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → A₃ < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n →
    (n.primeFactors.filter (fun p => p ≠ 2)).card ≤ padicValNat 2 n + 1 →
    ∀ q : ℕ, q.Prime → 5 ≤ q → q ∣ n → 3 ≤ n.factorization q → Odd (n.factorization q) →
      1 + q ∣ 1 + q ^ n.factorization q → 1 + q ∣ 2 * n →
      q ≤ 2 * padicValNat 2 n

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

lemma not_three_dvd_one_add_even_pow {q e : ℕ} (he : Even e) :
    ¬ 3 ∣ 1 + q ^ e := by
  obtain ⟨m, rfl⟩ := he
  have hsq : q ^ 2 % 3 = 0 ∨ q ^ 2 % 3 = 1 := by
    rw [sq, Nat.mul_mod]
    have : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
    rcases this with h | h | h <;> (rw [h]; norm_num)
  have hpow : ∀ k : ℕ, q ^ (2 * k) % 3 = 0 ∨ q ^ (2 * k) % 3 = 1 := by
    intro k
    rw [pow_mul]
    induction k with
    | zero => right; simp
    | succ j ih =>
      rw [pow_succ, Nat.mul_mod]
      rcases ih with h1 | h1 <;> rcases hsq with h2 | h2 <;> (rw [h1, h2]; norm_num)
  have hm := hpow m
  rw [show m + m = 2 * m by omega]
  omega

lemma one_add_dvd_one_add_odd_pow {q e : ℕ} (he : Odd e) :
    1 + q ∣ 1 + q ^ e := by
  obtain ⟨k, rfl⟩ := he
  cases q with
  | zero => simp
  | succ t =>
    induction k with
    | zero => simp
    | succ j ih =>
      have hstep : 1 + (t + 1) ^ (2 * (j + 1) + 1) =
          (1 + (t + 1) ^ (2 * j + 1)) + (1 + (t + 1)) * ((t + 1) ^ (2 * j + 1) * t) := by ring
      rw [hstep]
      exact dvd_add ih (dvd_mul_right _ _)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R5.H2 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max (max (max A1 A2) A3) 2, fun n hn hgt q hq hqd => ?_⟩
  have ha1 : A1 < padicValNat 2 n := lt_of_le_of_lt ((le_max_left A1 A2).trans
    ((le_max_left _ A3).trans (le_max_left _ 2))) hgt
  have ha2 : A2 < padicValNat 2 n := lt_of_le_of_lt ((le_max_right A1 A2).trans
    ((le_max_left _ A3).trans (le_max_left _ 2))) hgt
  have ha3 : A3 < padicValNat 2 n := lt_of_le_of_lt ((le_max_right _ A3).trans (le_max_left _ 2)) hgt
  have ha_ge2 : 2 ≤ padicValNat 2 n := by
    have : 2 < padicValNat 2 n := lt_of_le_of_lt (le_max_right _ 2) hgt
    omega
  by_cases hq5 : 5 ≤ q
  · have hseed := OMA.R_Erdos1052_erdos_1052_R5.two_pow_add_one_dvd hn
    have hcard := OMA.R_Erdos1052_erdos_1052_R5.card_odd_primeFactors_le hn
    have hprod := OMA.R_Erdos1052_erdos_1052_R5.prod_eq_two_mul hn
    have hqm : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hn.2.ne'⟩
    have hfac_dvd : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]
      exact Finset.dvd_prod_of_mem _ hqm
    have he1 : 1 ≤ n.factorization q :=
      (hq.dvd_iff_one_le_factorization hn.2.ne').mp hqd
    rcases eq_or_lt_of_le he1 with heq1 | he2
    · have h1q : 1 + q ∣ 2 * n := by
        simpa [← heq1] using hfac_dvd
      exact hA1 n hn ha1 hseed hcard q hq hq5 hqd heq1.symm h1q
    · by_cases hev : Even (n.factorization q)
      · exact hA2 n hn ha2 hseed hcard q hq hq5 hqd he2 hev
          (one_add_even_pow_mod_eight (hq.odd_of_ne_two (by omega)) hev)
          (not_three_dvd_one_add_even_pow hev)
      · have hodd : Odd (n.factorization q) := Nat.not_even_iff_odd.mp hev
        have he3 : 3 ≤ n.factorization q := by
          obtain ⟨k, hk⟩ := hodd
          omega
        have hdvd_pow : 1 + q ∣ 1 + q ^ n.factorization q := one_add_dvd_one_add_odd_pow hodd
        exact hA3 n hn ha3 hseed hcard q hq hq5 hqd he3 hodd hdvd_pow
          (dvd_trans hdvd_pow hfac_dvd)
  · omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R3
