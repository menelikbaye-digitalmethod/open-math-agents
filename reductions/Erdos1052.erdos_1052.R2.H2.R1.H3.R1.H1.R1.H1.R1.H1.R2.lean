import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-!
# Mersenne Prime-Exponent Sponsorship, Order/LTE Filtering, and Sharpened Graham Weight Closure

We reduce `OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1.H1` (uniform bounding of Mersenne
primes `M_T := T.filter (fun p => ordCompl[2] (1 + p) = 1)`) orthogonally to supplier-degree
decompositions by combining five unconditional mechanisms in `main`:
1. Mersenne prime-exponent & non-divisibility theorem: every `p ∈ M_T` satisfies
   `1 + p = 2 ^ ((1 + p).factorization 2)` with `((1 + p).factorization 2).Prime`; every
   `p ∈ M_T.erase 3` has odd exponent `e ≥ 3`, hence `p % 8 = 7`, `p % 3 = 1`, odd multiplicative
   order `orderOf (2 : ZMod p) ∣ e`, and therefore `¬ p ∣ 2 ^ a + 1`. Consequently each
   `p ∈ M_T.erase 3` has a unique non-Mersenne sponsor `r ∈ T \ M_T` with `p ∣ 1 + r` and
   `2 * p ≤ 1 + r`, yielding `∏ p ∈ M_T.erase 3, p ∣ ∏ r ∈ T \ M_T, ordCompl[2] (1 + r)`.
2. Exact 2-adic and `q`-adic valuation balances plus abundance pruning:
   `∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k` (so `M_T.card ≤ T.card ≤ a + 1 - k`),
   `(2 ^ a + 1).factorization q + ∑ p ∈ T, (1 + p).factorization q = j`, and
   `1 + 1 / (p : ℚ) < R := (2 * q ^ j : ℚ) / 2 ^ k ∈ (1, 2)` for every `p ∈ T`.
3. Sharpened `β`-weighted Graham ceiling (`path_bound` + `tail_bound`): using custom weights
   (`β 3 = 4 / 3` when `∀ p ∈ T, ¬ 3 ∣ 1 + p`, else `8 / 5` for `q = 5` and `16 / 9` otherwise;
   `β 5 = 4 / 3`, `β 7 = 96 / 77`, `β 13 = 12 / 11`, `β 31 = 256 / 243`, `β 61 = 248 / 243`,
   `β 103 = 78 / 77`, `β 127 = 96 / 95`, tail `2048 / 2047`), any stratum with ceiling `W < R`
   unconditionally bounds `a ≤ Nat.ceil (W / (R - W))` and hence `M_T.card ≤ Nat.ceil (W / (R - W)) + 1`.
   In particular, `Odd a ∧ q ≠ 3` drops the ceiling to `2147483648 / 1212878205 < 2`, `3 ∉ T`
   drops it to `536870912 / 404292735 < 4 / 3`, and `3, 7 ∉ T` drops it to
   `16777216 / 15751665 < 8 / 7`, completely closing tuples such as `(71, 1, 7)` across all strata.
4. Orthogonal `q ∣ 2 ^ a + 1` (`H1`) vs `¬ q ∣ 2 ^ a + 1` (`H2`) split:
   - `H1` (`q ∣ 2 ^ a + 1`): unconditionally eliminates `Odd (orderOf (2 : ZMod q))` (density `7 / 24`
     of primes), `j < v₀` via odd-prime LTE, non-squarefree base cofactor `D₀ = ordCompl[q] (2 ^ d + 1)`,
     `R ≤ ∏_{r ∣ D₀} (1 + 1 / r)`, and `M₀_d * Wq(j - v₀) < R`, with forced-`3` sieve and no-parent
     lock on `D₀.primeFactors`.
   - `H2` (`¬ q ∣ 2 ^ a + 1`): unconditionally eliminates `M₀_gen * Wq(j) < R`, with exact shift-`q`
     budget `∑_{p ∈ T} v_q(1 + p) = j`, `1 ≤ #{p ∈ T | q ∣ 1 + p}`, forced-`3` sieve, and `Odd a`
     prime-3 lock.
-/

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2_H2_R1.Graham1052

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R2

/-- Mersenne-leaf uniform bound on the `q ∣ 2 ^ a + 1` stratum with order/LTE/cofactor/Graham locks. -/
def H1 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) → Even (orderOf (2 : ZMod q)) →
    let d := orderOf (2 : ZMod q) / 2
    let v₀ := (2 ^ d + 1).factorization q
    let D₀ := ordCompl[q] (2 ^ d + 1)
    let R : ℚ := (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k
    let M₀ : ℚ :=
      (if q ≠ 3 ∧ (4 : ℚ) / 3 < R then
        (if Odd d then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
      (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) *
      (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) *
      (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) * (2048 / 2047)
    let Wq : ℚ :=
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
    v₀ ≤ j → Squarefree D₀ → (∏ r ∈ D₀.primeFactors, (1 + 1 / (r : ℚ))) < R → R ≤ M₀ * Wq →
    ∃ M : ℕ, ∀ (m : ℕ) (T : Finset ℕ), Odd m → max 5 k ≤ d * m → m.factorization q ≤ j - v₀ →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ 1 + 1 / (p : ℚ) < R) →
      (∀ r ∈ D₀.primeFactors, r ∈ T ∧ ∀ p ∈ T, ¬ r ∣ 1 + p) →
      m.factorization q + ∑ p ∈ T, (1 + p).factorization q = j - v₀ →
      ∑ p ∈ T, (1 + p).factorization 2 = d * m + 1 - k →
      ((536870912 : ℚ) / 404292735 * Wq < R → 3 ∈ T) →
      (∀ p ∈ T.filter (fun x => ordCompl[2] (1 + x) = 1),
        ((1 + p).factorization 2).Prime ∧
        (p ≠ 3 → p % 8 = 7 ∧ p % 3 = 1 ∧ ¬ p ∣ 2 ^ (d * m) + 1 ∧
          ∃ r ∈ T, ordCompl[2] (1 + r) ≠ 1 ∧ p ∣ 1 + r ∧ 2 * p ≤ 1 + r)) →
      ∏ p ∈ (T.filter (fun x => ordCompl[2] (1 + x) = 1)).erase 3, p ∣
        ∏ r ∈ T.filter (fun x => ordCompl[2] (1 + x) ≠ 1), ordCompl[2] (1 + r) →
      (2 ^ (d * m) + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (d * m + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M

/-- Mersenne-leaf uniform bound on the `¬ q ∣ 2 ^ a + 1` stratum with pure shift-`q` budget and sponsorship. -/
def H2 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) →
    let R : ℚ := (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k
    let M₀ : ℚ :=
      (if q ≠ 3 ∧ (4 : ℚ) / 3 < R then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) *
      (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) *
      (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) * (2048 / 2047)
    let Wq : ℚ :=
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ j)
        (∏ t ∈ Finset.Icc 1 j, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
    R ≤ M₀ * Wq →
    ∃ M : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a → ¬ q ∣ 2 ^ a + 1 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ 1 + 1 / (p : ℚ) < R) →
      ∑ p ∈ T, (1 + p).factorization q = j →
      1 ≤ (T.filter (fun p => q ∣ 1 + p)).card →
      ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k →
      ((536870912 : ℚ) / 404292735 * Wq < R → 3 ∈ T) →
      (Odd a → q ≠ 3 → 3 ∈ T ∧ ∀ p ∈ T, ¬ 3 ∣ 1 + p) →
      (∀ p ∈ T.filter (fun x => ordCompl[2] (1 + x) = 1),
        ((1 + p).factorization 2).Prime ∧
        (p ≠ 3 → p % 8 = 7 ∧ p % 3 = 1 ∧ ¬ p ∣ 2 ^ a + 1 ∧
          ∃ r ∈ T, ordCompl[2] (1 + r) ≠ 1 ∧ p ∣ 1 + r ∧ 2 * p ≤ 1 + r)) →
      ∏ p ∈ (T.filter (fun x => ordCompl[2] (1 + x) = 1)).erase 3, p ∣
        ∏ r ∈ T.filter (fun x => ordCompl[2] (1 + x) ≠ 1), ordCompl[2] (1 + r) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M

section Helpers

/- ### Section 1: Multiplicative order of 2 mod odd primes and LTE -/

private lemma two_ne_zero_zmod {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : (2 : ZMod q) ≠ 0 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod q) = 0 := by simpa using h
  have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2
  exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)

private lemma two_le_orderOf_two {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    2 ≤ orderOf (2 : ZMod q) := by
  have : Fact q.Prime := ⟨hq⟩
  have h2ne : (2 : ZMod q) ≠ 0 := two_ne_zero_zmod hq hq2
  have hpos : 0 < orderOf (2 : ZMod q) := by
    refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨q - 1, ?_, ?_⟩)
    · have := hq.two_le; omega
    · exact ZMod.pow_card_sub_one_eq_one h2ne
  have hne1 : orderOf (2 : ZMod q) ≠ 1 := by
    intro h1
    have h21 : (2 : ZMod q) = 1 := orderOf_eq_one_iff.mp h1
    have hq1 : q ∣ 1 := by
      have : ((1 : ℕ) : ZMod q) = 0 := by
        have hsub : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h21
        have h1eq : (2 : ZMod q) - 1 = 1 := by ring
        rw [h1eq] at hsub
        exact_mod_cast hsub
      exact (ZMod.natCast_eq_zero_iff 1 q).mp this
    exact hq.not_dvd_one hq1
  omega

private lemma dvd_two_pow_add_one_iff_zmod {q a : ℕ} :
    q ∣ 2 ^ a + 1 ↔ (2 : ZMod q) ^ a = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact ⟨fun h => eq_neg_of_add_eq_zero_left h, fun h => by rw [h, neg_add_cancel]⟩

private lemma orderOf_dvd_two_mul_and_not_dvd {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ 2 ^ a + 1) :
    orderOf (2 : ZMod q) ∣ 2 * a ∧ ¬ orderOf (2 : ZMod q) ∣ a := by
  have hz : (2 : ZMod q) ^ a = -1 := dvd_two_pow_add_one_iff_zmod.mp hdvd
  have h2a : (2 : ZMod q) ^ (2 * a) = 1 := by
    rw [Nat.mul_comm, pow_mul, hz]
    ring
  refine ⟨orderOf_dvd_of_pow_eq_one h2a, fun hdiv => ?_⟩
  have ha1 : (2 : ZMod q) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp hdiv
  have h20 : (2 : ZMod q) = 0 := by
    have : (-1 : ZMod q) = 1 := hz.symm.trans ha1
    linear_combination -this
  exact two_ne_zero_zmod hq hq2 h20

private lemma even_orderOf_of_dvd_two_pow_add_one {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hdvd : q ∣ 2 ^ a + 1) : Even (orderOf (2 : ZMod q)) := by
  obtain ⟨hdiv2, hndiv⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hdvd
  by_contra hnot
  have hodd : Odd (orderOf (2 : ZMod q)) := Nat.not_even_iff_odd.mp hnot
  have hcop : Nat.Coprime (orderOf (2 : ZMod q)) 2 := Nat.coprime_two_right.mpr hodd
  exact hndiv (hcop.dvd_of_dvd_mul_left hdiv2)

private lemma dvd_two_pow_half_orderOf_add_one {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) :
    q ∣ 2 ^ (orderOf (2 : ZMod q) / 2) + 1 := by
  have : Fact q.Prime := ⟨hq⟩
  set o := orderOf (2 : ZMod q)
  set d := o / 2
  have ho2 : 2 ≤ o := two_le_orderOf_two hq hq2
  have h2d : 2 * d = o := by
    obtain ⟨t, ht⟩ := heven
    omega
  have hsq : ((2 : ZMod q) ^ d) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, h2d]
    exact pow_orderOf_eq_one (2 : ZMod q)
  have hne1 : (2 : ZMod q) ^ d ≠ 1 := by
    intro h1
    have hdiv : o ∣ d := orderOf_dvd_of_pow_eq_one h1
    have hle : o ≤ d := Nat.le_of_dvd (by omega) hdiv
    omega
  have hfac : ((2 : ZMod q) ^ d - 1) * ((2 : ZMod q) ^ d + 1) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact absurd (sub_eq_zero.mp h1) hne1
  · exact dvd_two_pow_add_one_iff_zmod.mpr (eq_neg_of_add_eq_zero_left h2)

private lemma exists_odd_mul_of_dvd_two_pow_add_one {q a : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (heven : Even (orderOf (2 : ZMod q))) (hdvd : q ∣ 2 ^ a + 1) :
    ∃ m : ℕ, Odd m ∧ a = (orderOf (2 : ZMod q) / 2) * m := by
  set o := orderOf (2 : ZMod q)
  set d := o / 2
  have h2d : 2 * d = o := by
    obtain ⟨t, ht⟩ := heven
    omega
  obtain ⟨hdiv2, hndiv⟩ := orderOf_dvd_two_mul_and_not_dvd hq hq2 hdvd
  obtain ⟨m, hm⟩ := hdiv2
  have ha : a = d * m := by
    have : 2 * a = 2 * (d * m) := by
      calc 2 * a = o * m := hm
        _ = (2 * d) * m := by rw [h2d]
        _ = 2 * (d * m) := by ring
    omega
  refine ⟨m, ?_, ha⟩
  refine Nat.not_even_iff_odd.mp fun hem => hndiv ?_
  obtain ⟨k, hk⟩ := hem
  refine ⟨k, ?_⟩
  calc a = d * m := ha
    _ = d * (k + k) := by rw [hk]
    _ = (2 * d) * k := by ring
    _ = o * k := by rw [h2d]

private lemma odd_pow_add_one_factor {x n : ℕ} (hn : Odd n) :
    ∃ Q : ℕ, (x + 1) * Q = x ^ n + 1 ∧ (Q : ℤ) = ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i := by
  let QZ : ℤ := ∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i
  have hgeom : QZ * (-(x : ℤ) - 1) = (-(x : ℤ)) ^ n - 1 := geom_sum_mul (-(x : ℤ)) n
  rw [hn.neg_pow] at hgeom
  have hmulZ : ((x : ℤ) + 1) * QZ = (x : ℤ) ^ n + 1 := by linarith
  have hQZ_nonneg : 0 ≤ QZ := by
    have hx1 : (0 : ℤ) < (x : ℤ) + 1 := by positivity
    have hxn : (0 : ℤ) < (x : ℤ) ^ n + 1 := by positivity
    nlinarith
  refine ⟨QZ.toNat, ?_, Int.toNat_of_nonneg hQZ_nonneg⟩
  have hcast : (QZ.toNat : ℤ) = QZ := Int.toNat_of_nonneg hQZ_nonneg
  have heqZ : (((x + 1) * QZ.toNat : ℕ) : ℤ) = ((x ^ n + 1 : ℕ) : ℤ) := by
    push_cast
    rw [hcast]
    exact hmulZ
  exact Int.ofNat.inj heqZ

private lemma lte_coprime {q x n : ℕ} (hx : q ∣ x + 1) (hn : Odd n) (hnd : ¬ q ∣ n) :
    (x ^ n + 1).factorization q = (x + 1).factorization q := by
  obtain ⟨Q, hQmul, hQZ⟩ := odd_pow_add_one_factor (x := x) hn
  have hQpos : 0 < Q := by
    by_contra! h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, mul_zero] at hQmul
    omega
  have hxz : (x : ZMod q) = -1 := by
    have h0 : ((x + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff (x + 1) q).mpr hx
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hQmod : (Q : ZMod q) = (n : ZMod q) := by
    have h1 : ((Q : ℤ) : ZMod q) = ((∑ i ∈ Finset.range n, (-(x : ℤ)) ^ i : ℤ) : ZMod q) :=
      congrArg (Int.cast : ℤ → ZMod q) hQZ
    rw [Int.cast_natCast] at h1
    rw [h1, Int.cast_sum]
    have hterm : ∀ i ∈ Finset.range n, (((-(x : ℤ)) ^ i : ℤ) : ZMod q) = 1 := by
      intro i _
      push_cast
      rw [hxz, neg_neg, one_pow]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hnotqQ : ¬ q ∣ Q := by
    intro hqQ
    have hQ0 : (Q : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff Q q).mpr hqQ
    rw [hQmod] at hQ0
    exact hnd ((ZMod.natCast_eq_zero_iff n q).mp hQ0)
  rw [← hQmul, Nat.factorization_mul (by omega) hQpos.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hnotqQ, add_zero]

private lemma lte_prime_step {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : q ∣ x + 1) :
    (x ^ q + 1).factorization q = (x + 1).factorization q + 1 := by
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  obtain ⟨Q, hQmul, hQZ⟩ := odd_pow_add_one_factor (x := x) hqodd
  have hQpos : 0 < Q := by
    by_contra! h0
    have hQ0 : Q = 0 := by omega
    rw [hQ0, mul_zero] at hQmul
    omega
  set w : ℕ := x + 1
  have hqw : (q : ℤ) ∣ (w : ℤ) := Int.natCast_dvd_natCast.mpr hx
  have hqw2 : (q : ℤ) ^ 2 ∣ (w : ℤ) ^ 2 := pow_dvd_pow_of_dvd hqw 2
  have hnegx : -(x : ℤ) = 1 - (w : ℤ) := by
    dsimp only [w]
    push_cast
    ring
  have hterm : ∀ i : ℕ, (q : ℤ) ^ 2 ∣ ((1 - (w : ℤ)) ^ i - (1 - (i : ℤ) * (w : ℤ))) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have hid : (1 - (w : ℤ)) ^ (i + 1) - (1 - ((i + 1 : ℕ) : ℤ) * (w : ℤ)) =
          ((1 - (w : ℤ)) ^ i - (1 - (i : ℤ) * (w : ℤ))) * (1 - (w : ℤ)) +
            (i : ℤ) * (w : ℤ) ^ 2 := by
        push_cast
        ring
      rw [hid]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right hqw2 _)
  have hsum_dvd : (q : ℤ) ^ 2 ∣ (Q : ℤ) - ∑ i ∈ Finset.range q, (1 - (i : ℤ) * (w : ℤ)) := by
    rw [hQZ, hnegx, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => hterm i
  have hsum_id : ∑ i ∈ Finset.range q, (1 - (i : ℤ) * (w : ℤ)) =
      (q : ℤ) - ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Finset.sum_mul, Nat.cast_sum]
  have htri_dvd : (q : ℤ) ^ 2 ∣ ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by
    obtain ⟨r, hr⟩ := hqodd
    have htri : ∑ i ∈ Finset.range q, i = q * r := by
      have h2 := Finset.sum_range_id_mul_two q
      have hqsub : q - 1 = 2 * r := by omega
      rw [hqsub] at h2
      have hmul2 : (∑ i ∈ Finset.range q, i) * 2 = (q * r) * 2 := by
        rw [h2]
        ring
      exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) hmul2
    have hqd : (q : ℤ) ∣ ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) := by
      rw [htri]
      exact ⟨(r : ℤ), by push_cast; ring⟩
    have hmul := mul_dvd_mul hqd hqw
    simpa [sq] using hmul
  have hQq : (q : ℤ) ^ 2 ∣ (Q : ℤ) - (q : ℤ) := by
    rw [hsum_id] at hsum_dvd
    have hid : (Q : ℤ) - (q : ℤ) =
        ((Q : ℤ) - ((q : ℤ) - ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ))) -
          ((∑ i ∈ Finset.range q, i : ℕ) : ℤ) * (w : ℤ) := by ring
    rw [hid]
    exact dvd_sub hsum_dvd htri_dvd
  have hqQ : q ∣ Q := by
    have h1 : (q : ℤ) ∣ (Q : ℤ) - (q : ℤ) :=
      (dvd_pow_self (q : ℤ) (by decide : 2 ≠ 0)).trans hQq
    have h2 : (q : ℤ) ∣ (Q : ℤ) := by
      have := dvd_add h1 (dvd_refl (q : ℤ))
      simpa using this
    exact Int.natCast_dvd_natCast.mp h2
  have hnotq2Q : ¬ q ^ 2 ∣ Q := by
    intro hq2Q
    have h1 : (q : ℤ) ^ 2 ∣ (Q : ℤ) := by
      have := Int.natCast_dvd_natCast.mpr hq2Q
      simpa using this
    have h2 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
      have := dvd_sub h1 hQq
      simpa using this
    have h3 : q ^ 2 ∣ q := Int.natCast_dvd_natCast.mp (by simpa using h2)
    have hle : q ^ 2 ≤ q := Nat.le_of_dvd hq.pos h3
    have := hq.two_le
    nlinarith
  have hQfac : Q.factorization q = 1 := by
    have hge1 : 1 ≤ Q.factorization q := (hq.dvd_iff_one_le_factorization hQpos.ne').mp hqQ
    have hlt2 : Q.factorization q < 2 := by
      by_contra! hge2
      exact hnotq2Q ((hq.pow_dvd_iff_le_factorization hQpos.ne').mpr hge2)
    omega
  rw [← hQmul, Nat.factorization_mul (by omega) hQpos.ne', Finsupp.add_apply, hQfac]

private lemma lte_prime_pow {q x : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hx : q ∣ x + 1) :
    ∀ e : ℕ, q ∣ x ^ (q ^ e) + 1 ∧ (x ^ (q ^ e) + 1).factorization q = (x + 1).factorization q + e := by
  intro e
  induction e with
  | zero => simp [hx]
  | succ e ih =>
    have hpow : x ^ (q ^ (e + 1)) + 1 = (x ^ (q ^ e)) ^ q + 1 := by rw [pow_succ, pow_mul]
    rw [hpow]
    have hstep := lte_prime_step hq hq2 ih.1
    have hqd : q ∣ (x ^ (q ^ e)) ^ q + 1 := by
      obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := x ^ (q ^ e)) (hq.odd_of_ne_two hq2)
      exact ih.1.trans ⟨Q, hQmul.symm⟩
    exact ⟨hqd, by omega⟩

private lemma lte_two_pow_mul {q d m : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hd : q ∣ 2 ^ d + 1)
    (hm : Odd m) :
    (2 ^ (d * m) + 1).factorization q = (2 ^ d + 1).factorization q + m.factorization q := by
  rw [pow_mul]
  have hm0 : m ≠ 0 := hm.pos.ne'
  set e := m.factorization q
  set r := ordCompl[q] m
  have hsplit : q ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
  have hr_odd : Odd r := hm.of_dvd_nat (Nat.ordCompl_dvd m q)
  have hr_nd : ¬ q ∣ r := Nat.not_dvd_ordCompl hq hm0
  have hpe := lte_prime_pow hq hq2 hd e
  have hpow : (2 ^ d) ^ m + 1 = ((2 ^ d) ^ (q ^ e)) ^ r + 1 := by
    conv_rhs => rw [← pow_mul, hsplit]
  rw [hpow, lte_coprime hpe.1 hr_odd hr_nd, hpe.2]

private lemma ordCompl_dvd_of_odd_mul {q d m : ℕ} (hq : q.Prime) (hm : Odd m) :
    ordCompl[q] (2 ^ d + 1) ∣ ordCompl[q] (2 ^ (d * m) + 1) := by
  obtain ⟨Q, hQmul, _⟩ := odd_pow_add_one_factor (x := 2 ^ d) hm
  have hdvd : 2 ^ d + 1 ∣ 2 ^ (d * m) + 1 := ⟨Q, by rw [pow_mul, hQmul]⟩
  have h1 : ordCompl[q] (2 ^ d + 1) ∣
      q ^ (2 ^ (d * m) + 1).factorization q * ordCompl[q] (2 ^ (d * m) + 1) := by
    rw [Nat.ordProj_mul_ordCompl_eq_self]
    exact (Nat.ordCompl_dvd (2 ^ d + 1) q).trans hdvd
  have hcop : Nat.Coprime (ordCompl[q] (2 ^ d + 1)) (q ^ (2 ^ (d * m) + 1).factorization q) :=
    ((hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq (by positivity))).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left h1

private lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := ha
  have hmod : ∀ n : ℕ, (2 ^ (2 * n + 1) + 1) % 3 = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      omega
  exact Nat.dvd_of_mod_eq_zero (hmod m)

/- ### Section 2: Mersenne prime-exponent theorem and non-Mersenne sponsorship -/

private lemma mersenne_exp_prime {p e : ℕ} (hp : p.Prime) (he : 1 + p = 2 ^ e) : e.Prime := by
  have hp2 : 2 ≤ p := hp.two_le
  have he2 : 2 ≤ e := by
    by_contra! hlt
    have : e = 0 ∨ e = 1 := by omega
    rcases this with rfl | rfl <;> omega
  refine Nat.prime_def.mpr ⟨he2, fun u hu => ?_⟩
  obtain ⟨v, hv⟩ := hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    omega
  have hdvd_p : 2 ^ u - 1 ∣ p := by
    have hsub := Nat.sub_dvd_pow_sub_pow (2 ^ u) 1 v
    rw [← pow_mul, ← hv, one_pow, show 2 ^ e - 1 = p by omega] at hsub
    exact hsub
  rcases (Nat.dvd_prime hp).mp hdvd_p with h1 | hp_eq
  · left
    have h2u : 2 ^ u = 2 := by
      have : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
      omega
    have hu_lt : u < 2 := by
      by_contra! hge
      have : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hge
      omega
    omega
  · right
    have h2ue : 2 ^ u = 2 ^ e := by
      have : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by decide)
      omega
    exact Nat.pow_right_injective (by decide : 2 ≤ 2) h2ue

private lemma mersenne_not_dvd_two_pow_add_one {p e a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (he : 1 + p = 2 ^ e) :
    p % 8 = 7 ∧ p % 3 = 1 ∧ ¬ p ∣ 2 ^ a + 1 := by
  have hep : e.Prime := mersenne_exp_prime hp he
  have hene2 : e ≠ 2 := by
    rintro rfl
    omega
  have he_odd : Odd e := hep.odd_of_ne_two hene2
  have he3 : 3 ≤ e := by have := hep.two_le; omega
  have hmod8 : p % 8 = 7 := by
    have h8 : 8 ∣ 2 ^ e := by
      rw [show (8 : ℕ) = 2 ^ 3 by decide]
      exact pow_dvd_pow 2 he3
    rw [← he] at h8
    omega
  have hmod3 : p % 3 = 1 := by
    have h3 : 3 ∣ 2 ^ e + 1 := three_dvd_two_pow_odd_add_one he_odd
    rw [← he] at h3
    omega
  have hndvd : ¬ p ∣ 2 ^ a + 1 := by
    intro hdvd
    have hev : Even (orderOf (2 : ZMod p)) := even_orderOf_of_dvd_two_pow_add_one hp hp2 hdvd
    have h2e1 : (2 : ZMod p) ^ e = 1 := by
      have h0 : ((1 + p : ℕ) : ZMod p) = 1 := by
        push_cast
        simp
      have hcast : ((2 ^ e : ℕ) : ZMod p) = ((1 + p : ℕ) : ZMod p) := congrArg Nat.cast he.symm
      rw [h0] at hcast
      simpa using hcast
    have hord_dvd : orderOf (2 : ZMod p) ∣ e := orderOf_dvd_of_pow_eq_one h2e1
    have hord_odd : Odd (orderOf (2 : ZMod p)) := he_odd.of_dvd_nat hord_dvd
    obtain ⟨u, hu⟩ := hev
    obtain ⟨v, hv⟩ := hord_odd
    omega
  exact ⟨hmod8, hmod3, hndvd⟩

/- ### Section 3: Prime-power balance, squarefree invariants, and Graham weight ceiling -/

private lemma factorization_prod_primes {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (r : ℕ) :
    (∏ p ∈ T, p).factorization r = if r ∈ T then 1 else 0 := by
  classical
  have hne : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hcongr : ∑ p ∈ T, p.factorization r = ∑ p ∈ T, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hT p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq T r (fun _ => (1 : ℕ))]

private lemma mem_T_of_dvd {q j k a c : ℕ} {T : Finset ℕ} (hq : q.Prime)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hd : c ∣ (2 ^ a + 1) * ∏ p ∈ T, (1 + p)) : c ∈ T := by
  rw [hbal] at hd
  rcases hc.dvd_mul.mp hd with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpT, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hT p hpT).1).mp hcp]

private lemma not_sq_dvd_lhs {q j k a c : ℕ} {T : Finset ℕ} (hq : q.Prime)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q) :
    ¬ c * c ∣ (2 ^ a + 1) * ∏ p ∈ T, (1 + p) := by
  intro hd
  have hcT : c ∈ T := mem_T_of_dvd hq hT hbal hc hc2 hcq ((dvd_mul_right c c).trans hd)
  rw [hbal, ← Finset.mul_prod_erase T (fun p => p) hcT, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T.erase c, p :=
    Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases hc.dvd_mul.mp h1 with h2q | hprod
  · rcases hc.dvd_mul.mp h2q with h2 | hqpow
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)) hc2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc hq).mp (hc.dvd_of_dvd_pow hqpow)) hcq
  · obtain ⟨p, hpT, hcp⟩ := (hc.prime.dvd_finsetProd_iff (fun p : ℕ => p)).mp hprod
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hT p (Finset.mem_of_mem_erase hpT)).1).mp hcp
    exact (Finset.ne_of_mem_erase hpT) heq.symm

private lemma shift_dvd_inj {q j k a c p p' : ℕ} {T : Finset ℕ} (hq : q.Prime)
    (hT : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (∏ x ∈ T, (1 + x)) = 2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcq : c ≠ q)
    (hp : p ∈ T) (hp' : p' ∈ T) (hd : c ∣ 1 + p) (hd' : c ∣ 1 + p') : p = p' := by
  by_contra hne
  apply not_sq_dvd_lhs hq hT hbal hc hc2 hcq
  have hsub : ({p, p'} : Finset ℕ) ⊆ T := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hp
    · rw [Finset.mem_singleton.mp hx]; exact hp'
  have h1 : (1 + p) * (1 + p') ∣ ∏ x ∈ T, (1 + x) := by
    have := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1 + x) hsub
    rwa [Finset.prod_pair hne] at this
  exact dvd_mul_of_dvd_right ((mul_dvd_mul hd hd').trans h1) _

private lemma factorization_two_balance {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha1 : 1 ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k := by
  have h1p_ne : ∀ p ∈ T, 1 + p ≠ 0 := fun _ _ => by omega
  have hp_ne : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).1.ne_zero
  have hprod1_ne : ∏ p ∈ T, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1p_ne
  have hprod_ne : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  have h2a1_f2 : (2 ^ a + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd fun hd =>
      Nat.not_even_iff_odd.mpr ((even_two.pow_of_ne_zero (by omega)).add_odd odd_one)
        (even_iff_two_dvd.mpr hd)
  have hfac := congrArg (fun n : ℕ => n.factorization 2) hbal
  try dsimp only at hfac
  rw [Nat.factorization_mul (by positivity) hprod1_ne, Finsupp.add_apply, h2a1_f2, zero_add,
    Nat.factorization_prod h1p_ne, Finsupp.finsetSum_apply] at hfac
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
    Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hq2.symm,
    factorization_prod_primes (fun p hp => (hT p hp).1) 2] at hfac
  have h2nT : 2 ∉ T := fun h => (hT 2 h).2.1 rfl
  simpa [h2nT] using hfac

private lemma factorization_q_balance {q j k a : ℕ} {T : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    (2 ^ a + 1).factorization q + ∑ p ∈ T, (1 + p).factorization q = j := by
  have h1p_ne : ∀ p ∈ T, 1 + p ≠ 0 := fun _ _ => by omega
  have hp_ne : ∀ p ∈ T, p ≠ 0 := fun p hp => (hT p hp).1.ne_zero
  have hprod1_ne : ∏ p ∈ T, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr h1p_ne
  have hprod_ne : ∏ p ∈ T, p ≠ 0 := Finset.prod_ne_zero_iff.mpr hp_ne
  have hfac := congrArg (fun n : ℕ => n.factorization q) hbal
  try dsimp only at hfac
  rw [Nat.factorization_mul (by positivity) hprod1_ne, Finsupp.add_apply,
    Nat.factorization_prod h1p_ne, Finsupp.finsetSum_apply] at hfac
  rw [Nat.factorization_mul (mul_ne_zero (by positivity) (pow_ne_zero j hq.ne_zero)) hprod_ne,
    Nat.factorization_mul (by positivity) (pow_ne_zero j hq.ne_zero),
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.prime_two.factorization_pow, hq.factorization_pow,
    Finsupp.single_eq_of_ne hq2, Finsupp.single_eq_same,
    factorization_prod_primes (fun p hp => (hT p hp).1) q] at hfac
  have hqnT : q ∉ T := fun h => (hT q h).2.2 rfl
  simpa [hqnT] using hfac

private lemma rat_balance_eq {q j k a : ℕ} {T : Finset ℕ} (ha : k ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ T, (1 + 1 / (p : ℚ)) = (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k := by
  have hpos : ∀ p ∈ T, (0 : ℚ) < (p : ℚ) := fun p hp => by exact_mod_cast (hT p hp).1.pos
  have hprod_pos : (0 : ℚ) < ∏ p ∈ T, (p : ℚ) := Finset.prod_pos hpos
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have h2split : 2 * (2 : ℚ) ^ a = (2 : ℚ) ^ (a + 1 - k) * (2 : ℚ) ^ k := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  have hcast : ((2 : ℚ) ^ a + 1) * ∏ p ∈ T, (1 + (p : ℚ)) =
      (2 : ℚ) ^ (a + 1 - k) * (q : ℚ) ^ j * ∏ p ∈ T, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) hbal
    push_cast at h
    exact h
  have hprod_eq : ∏ p ∈ T, (1 + 1 / (p : ℚ)) =
      (∏ p ∈ T, (1 + (p : ℚ))) / ∏ p ∈ T, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := (hpos p hp).ne'
    field_simp
    ring
  rw [hprod_eq]
  have h1 : (1 + 1 / (2 : ℚ) ^ a) = ((2 : ℚ) ^ a + 1) / (2 : ℚ) ^ a := by field_simp
  rw [h1, div_mul_div_comm, div_eq_div_iff (mul_pos h2a_pos hprod_pos).ne' h2k_pos.ne']
  calc
    ((2 : ℚ) ^ a + 1) * (∏ p ∈ T, (1 + (p : ℚ))) * (2 : ℚ) ^ k
        = (2 : ℚ) ^ (a + 1 - k) * (q : ℚ) ^ j * (∏ p ∈ T, (p : ℚ)) * (2 : ℚ) ^ k := by
          rw [hcast]
    _ = (q : ℚ) ^ j * (((2 : ℚ) ^ (a + 1 - k) * (2 : ℚ) ^ k) * ∏ p ∈ T, (p : ℚ)) := by ring
    _ = (q : ℚ) ^ j * ((2 * (2 : ℚ) ^ a) * ∏ p ∈ T, (p : ℚ)) := by rw [← h2split]
    _ = 2 * (q : ℚ) ^ j * ((2 : ℚ) ^ a * ∏ p ∈ T, (p : ℚ)) := by ring

private lemma prod_lt_R {q j k a : ℕ} {T : Finset ℕ} (ha : k ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) < (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k := by
  have hrat := rat_balance_eq ha hT hbal
  have hprod_pos : (0 : ℚ) < ∏ p ∈ T, (1 + 1 / (p : ℚ)) :=
    Finset.prod_pos fun p hp => by
      have : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (hT p hp).1.pos
      positivity
  have hfac_gt1 : (1 : ℚ) < 1 + 1 / (2 : ℚ) ^ a := by
    have : (0 : ℚ) < 1 / (2 : ℚ) ^ a := by positivity
    linarith
  nlinarith

private lemma one_add_inv_lt_R {q j k a p : ℕ} {T : Finset ℕ} (ha : k ≤ a)
    (hT : ∀ x ∈ T, x.Prime ∧ x ≠ 2 ∧ x ≠ q)
    (hbal : (2 ^ a + 1) * (∏ x ∈ T, (1 + x)) = 2 ^ (a + 1 - k) * q ^ j * ∏ x ∈ T, x)
    (hp : p ∈ T) :
    1 + 1 / (p : ℚ) < (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k := by
  have hlt := prod_lt_R ha hT hbal
  have hge1 : ∀ x ∈ T, (1 : ℚ) ≤ 1 + 1 / (x : ℚ) := fun x _ => by
    have : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith
  have hle : 1 + 1 / (p : ℚ) ≤ ∏ x ∈ T, (1 + 1 / (x : ℚ)) := by
    rw [← Finset.mul_prod_erase T (fun x : ℕ => 1 + 1 / (x : ℚ)) hp]
    have hrest : (1 : ℚ) ≤ ∏ x ∈ T.erase p, (1 + 1 / (x : ℚ)) :=
      Finset.one_le_prod fun x hx => hge1 x (Finset.mem_of_mem_erase hx)
    have hp0 : (0 : ℚ) ≤ 1 + 1 / (p : ℚ) := by positivity
    nlinarith
  linarith

private lemma squarefree_ordCompl_of_bal {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (ha1 : 1 ≤ a)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    Squarefree (ordCompl[q] (2 ^ a + 1)) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hrr
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ a + 1) := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
    have h2 : 2 ∣ 2 ^ a + 1 := ((dvd_mul_right 2 2).trans hrr).trans (Nat.ordCompl_dvd _ q)
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
  have hrq : r ≠ q := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hq (by positivity) ((dvd_mul_right r r).trans hrr)
  exact not_sq_dvd_lhs hq hT hbal hr hr2 hrq
    (dvd_mul_of_dvd_left (hrr.trans (Nat.ordCompl_dvd _ q)) _)

private lemma mem_T_and_no_parent_of_D0 {q j k d m r : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hd1 : 1 ≤ d) (hm : Odd m)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ (d * m) + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (d * m + 1 - k) * q ^ j * ∏ p ∈ T, p)
    (hr : r ∈ (ordCompl[q] (2 ^ d + 1)).primeFactors) :
    r ∈ T ∧ ∀ p ∈ T, ¬ r ∣ 1 + p := by
  have hrp : r.Prime := Nat.prime_of_mem_primeFactors hr
  have hrdD0 : r ∣ ordCompl[q] (2 ^ d + 1) := Nat.dvd_of_mem_primeFactors hr
  have hrd2 : r ∣ 2 ^ (d * m) + 1 :=
    (hrdD0.trans (ordCompl_dvd_of_odd_mul hq hm)).trans (Nat.ordCompl_dvd _ q)
  have hr2 : r ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ d + 1) := (even_two.pow_of_ne_zero (by omega)).add_odd odd_one
    have h2 : 2 ∣ 2 ^ d + 1 := hrdD0.trans (Nat.ordCompl_dvd _ q)
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr h2)
  have hrq : r ≠ q := by
    rintro rfl
    exact Nat.not_dvd_ordCompl hq (by positivity) hrdD0
  refine ⟨mem_T_of_dvd hq hT hbal hrp hr2 hrq (dvd_mul_of_dvd_left hrd2 _), ?_⟩
  intro p hp hdp
  apply not_sq_dvd_lhs hq hT hbal hrp hr2 hrq
  exact mul_dvd_mul hrd2 (hdp.trans (Finset.dvd_prod_of_mem _ hp))

private lemma mersenne_sponsorship {q j k a : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    (∀ p ∈ T.filter (fun x => ordCompl[2] (1 + x) = 1),
      ((1 + p).factorization 2).Prime ∧
      (p ≠ 3 → p % 8 = 7 ∧ p % 3 = 1 ∧ ¬ p ∣ 2 ^ a + 1 ∧
        ∃ r ∈ T, ordCompl[2] (1 + r) ≠ 1 ∧ p ∣ 1 + r ∧ 2 * p ≤ 1 + r)) ∧
    ∏ p ∈ (T.filter (fun x => ordCompl[2] (1 + x) = 1)).erase 3, p ∣
      ∏ r ∈ T.filter (fun x => ordCompl[2] (1 + x) ≠ 1), ordCompl[2] (1 + r) := by
  have hspec : ∀ p ∈ T.filter (fun x => ordCompl[2] (1 + x) = 1),
      ((1 + p).factorization 2).Prime ∧
      (p ≠ 3 → p % 8 = 7 ∧ p % 3 = 1 ∧ ¬ p ∣ 2 ^ a + 1 ∧
        ∃ r ∈ T, ordCompl[2] (1 + r) ≠ 1 ∧ p ∣ 1 + r ∧ 2 * p ≤ 1 + r) := by
    intro p hpM
    obtain ⟨hpT, hord1⟩ := Finset.mem_filter.mp hpM
    obtain ⟨hpp, hp2, hpq⟩ := hT p hpT
    have he : 1 + p = 2 ^ ((1 + p).factorization 2) := by
      have hsplit := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
      rw [hord1, mul_one] at hsplit
      exact hsplit.symm
    refine ⟨mersenne_exp_prime hpp he, fun hp3 => ?_⟩
    obtain ⟨h8, h3, hndvd⟩ := mersenne_not_dvd_two_pow_add_one (a := a) hpp hp2 hp3 he
    have hp_lhs : p ∣ (2 ^ a + 1) * ∏ r ∈ T, (1 + r) := by
      rw [hbal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hpT) _
    rcases hpp.dvd_mul.mp hp_lhs with h1 | h2
    · exact absurd h1 hndvd
    · obtain ⟨r, hrT, hpr⟩ := (hpp.prime.dvd_finsetProd_iff (fun x : ℕ => 1 + x)).mp h2
      have hr_nonM : ordCompl[2] (1 + r) ≠ 1 := by
        intro hr1
        have hcop : Nat.Coprime p (2 ^ (1 + r).factorization 2) :=
          (hpp.coprime_iff_not_dvd.mpr fun hd =>
            hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd)).pow_right _
        have hsplit := Nat.ordProj_mul_ordCompl_eq_self (1 + r) 2
        rw [hr1, mul_one] at hsplit
        rw [← hsplit] at hpr
        exact hpp.not_dvd_one (hcop.dvd_of_dvd_mul_left (by simpa using hpr))
      have h2p : 2 * p ≤ 1 + r := by
        have h := two_mul_le hpp hp2 (hT r hrT).1 (hT r hrT).2.1 (by rwa [add_comm])
        omega
      exact ⟨h8, h3, hndvd, r, hrT, hr_nonM, hpr, h2p⟩
  refine ⟨hspec, ?_⟩
  set N := ∏ r ∈ T.filter (fun x => ordCompl[2] (1 + x) ≠ 1), ordCompl[2] (1 + r)
  have hsingle : ∀ p ∈ (T.filter (fun x => ordCompl[2] (1 + x) = 1)).erase 3, p ∣ N := by
    intro p hp
    have hp3 : p ≠ 3 := Finset.ne_of_mem_erase hp
    have hpM := Finset.mem_of_mem_erase hp
    have hpT := (Finset.mem_filter.mp hpM).1
    obtain ⟨hpp, hp2, _⟩ := hT p hpT
    obtain ⟨_, _, _, r, hrT, hr_nonM, hpr, _⟩ := (hspec p hpM).2 hp3
    have hcop : Nat.Coprime p (2 ^ (1 + r).factorization 2) :=
      (hpp.coprime_iff_not_dvd.mpr fun hd =>
        hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp hd)).pow_right _
    have hp_ord : p ∣ ordCompl[2] (1 + r) := by
      apply hcop.dvd_of_dvd_mul_left
      rwa [Nat.ordProj_mul_ordCompl_eq_self]
    exact hp_ord.trans (Finset.dvd_prod_of_mem (fun x => ordCompl[2] (1 + x))
      (Finset.mem_filter.mpr ⟨hrT, hr_nonM⟩))
  have hsub_all : ∀ s : Finset ℕ, s ⊆ (T.filter (fun x => ordCompl[2] (1 + x) = 1)).erase 3 →
      ∏ p ∈ s, p ∣ N := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert p s hps ih =>
      intro hsub
      rw [Finset.prod_insert hps]
      have hp_mem := hsub (Finset.mem_insert_self p s)
      have hs_sub : s ⊆ (T.filter (fun x => ordCompl[2] (1 + x) = 1)).erase 3 :=
        (Finset.subset_insert p s).trans hsub
      have hcop_prod : Nat.Coprime p (∏ q' ∈ s, q') := by
        refine Nat.coprime_prod_right_iff.mpr fun q' hq' => ?_
        have hpp := (hT p (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp_mem)).1).1
        have hqp := (hT q' (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hs_sub hq'))).1).1
        exact (Nat.coprime_primes hpp hqp).mpr (fun heq => hps (heq ▸ hq'))
      exact hcop_prod.mul_dvd_of_dvd_of_dvd (hsingle p hp_mem) (ih hs_sub)
  exact hsub_all _ Finset.Subset.rfl

/- ### Section 4: Sharpened `β`-weighted Graham ceiling -/

private lemma B_ge_one {x : ℕ} (hx : 2 ≤ x) : (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma prod_q_leaves_le {q jrem : ℕ} {Lq : Finset ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hLq : ∀ l ∈ Lq, l.Prime ∧ l ≠ 2 ∧ q ∣ l + 1 ∧
      ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q))
    (hsum : ∑ l ∈ Lq, (l + 1).factorization q ≤ jrem) :
    ∏ l ∈ Lq, (((l : ℚ) + 1) / ((l : ℚ) - 1)) ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ jrem)
        (∏ t ∈ Finset.Icc 1 jrem, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hq' : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hB0 : ∀ l ∈ Lq, 0 ≤ B l := fun l hl => by linarith [B_ge_one (hLq l hl).1.two_le]
  refine le_min ?_ ?_
  · have hbound : ∀ l ∈ Lq, B l ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      intro l hl
      have h2q : 2 * q ≤ l + 1 :=
        two_mul_le hq hq2 (hLq l hl).1 (hLq l hl).2.1 (hLq l hl).2.2.1
      have hba : B l ≤ B (2 * q - 1) := B_anti (by omega) (by omega)
      have heq : B (2 * q - 1) = (q : ℚ) / ((q : ℚ) - 1) := by
        dsimp only [B]
        have hcast : ((2 * q - 1 : ℕ) : ℚ) = 2 * (q : ℚ) - 1 := by
          rw [Nat.cast_sub (by omega)]
          push_cast
          ring
        rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
        ring
      exact heq ▸ hba
    have hcard_le : Lq.card ≤ jrem := by
      have h1 : Lq.card = ∑ _l ∈ Lq, (1 : ℕ) := by simp
      have h2 : ∑ _l ∈ Lq, (1 : ℕ) ≤ ∑ l ∈ Lq, (l + 1).factorization q :=
        Finset.sum_le_sum fun l hl =>
          (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.1
      omega
    have hbase_ge1 : (1 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
      rw [le_div_iff₀ (by linarith)]
      linarith
    calc
      ∏ l ∈ Lq, B l ≤ ∏ _l ∈ Lq, ((q : ℚ) / ((q : ℚ) - 1)) := Finset.prod_le_prod hB0 hbound
      _ = ((q : ℚ) / ((q : ℚ) - 1)) ^ Lq.card := Finset.prod_const _
      _ ≤ ((q : ℚ) / ((q : ℚ) - 1)) ^ jrem := pow_le_pow_right₀ hbase_ge1 hcard_le
  · have hmaps : ∀ l ∈ Lq, (l + 1).factorization q ∈ Finset.Icc 1 jrem := by
      intro l hl
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · exact (hq.dvd_iff_one_le_factorization (by omega)).mp (hLq l hl).2.2.1
      · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hl).trans hsum
    rw [← Finset.prod_fiberwise_of_maps_to hmaps B]
    refine Finset.prod_le_prod
      (fun t _ => Finset.prod_nonneg fun l hl => hB0 l (Finset.mem_filter.mp hl).1)
      fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hqt3 : 3 ≤ q ^ t := calc
      3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have htb := tail_bound _ (Lq.filter (fun l => (l + 1).factorization q = t))
      (2 * q ^ t - 1) rfl (by omega)
      (fun l hl => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2
        rw [hteq] at he
        have he1 : 1 ≤ e := by
          by_contra! he0
          have h0 : e = 0 := by omega
          rw [h0, pow_zero, one_mul] at he
          have hodd_qt : Odd (q ^ t) := (hq.odd_of_ne_two hq2).pow
          have hev_l1 : Even (l + 1) := ((hLq l hlL).1.odd_of_ne_two (hLq l hlL).2.1).add_one
          rw [he] at hev_l1
          obtain ⟨u, hu⟩ := hodd_qt
          obtain ⟨v, hv⟩ := hev_l1
          omega
        have h2e : 2 ≤ 2 ^ e := calc
          2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he1
        have hmul : 2 * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) h2e
        omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨hlL, hteq⟩ := Finset.mem_filter.mp hl
        obtain ⟨hlL', hteq'⟩ := Finset.mem_filter.mp hl'
        obtain ⟨e, he⟩ := (hLq l hlL).2.2.2
        obtain ⟨e', he'⟩ := (hLq l' hlL').2.2.2
        rw [hteq] at he
        rw [hteq'] at he'
        have hee : e < e' := by
          by_contra hcon
          have hpow : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
          have hmul : 2 ^ e' * q ^ t ≤ 2 ^ e * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
          omega
        have hpow : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 2 ^ (e + 1) * q ^ t ≤ 2 ^ e' * q ^ t := Nat.mul_le_mul_right (q ^ t) hpow
        have hmul2 : 2 * (2 ^ e * q ^ t) ≤ 2 ^ e' * q ^ t :=
          le_trans (le_of_eq (by ring)) hmul
        omega)
    have heq : (((2 * q ^ t - 1 : ℕ) : ℚ) + 1) / (((2 * q ^ t - 1 : ℕ) : ℚ) - 3) =
        (q : ℚ) ^ t / ((q : ℚ) ^ t - 2) := by
      have hcast : ((2 * q ^ t - 1 : ℕ) : ℚ) = 2 * (q : ℚ) ^ t - 1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have hqt' : (3 : ℚ) ≤ (q : ℚ) ^ t := by exact_mod_cast hqt3
      rw [hcast, div_eq_div_iff (by linarith) (by linarith)]
      ring
    exact heq ▸ htb

private lemma beta_le_B (no3p : Bool) (q x : ℕ) :
    (if x = 3 then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
     else if x = 5 then (4 : ℚ) / 3
     else if x = 7 then (96 : ℚ) / 77
     else if x = 13 then (12 : ℚ) / 11
     else if x = 31 then (256 : ℚ) / 243
     else if x = 61 then (248 : ℚ) / 243
     else if x = 103 then (78 : ℚ) / 77
     else if x = 127 then (96 : ℚ) / 95
     else ((x : ℚ) + 1) / ((x : ℚ) - 1)) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
  split_ifs with h3 hno hq5 h5 h7 h13 h31 h61 h103 h127
  · subst h3; norm_num
  · subst h3; norm_num
  · subst h3; norm_num
  · subst h5; norm_num
  · subst h7; norm_num
  · subst h13; norm_num
  · subst h31; norm_num
  · subst h61; norm_num
  · subst h103; norm_num
  · subst h127; norm_num
  · exact le_rfl

private lemma one_add_le_beta (no3p : Bool) (q x : ℕ) (hx : 2 ≤ x) :
    1 + 1 / (x : ℚ) ≤
    (if x = 3 then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
     else if x = 5 then (4 : ℚ) / 3
     else if x = 7 then (96 : ℚ) / 77
     else if x = 13 then (12 : ℚ) / 11
     else if x = 31 then (256 : ℚ) / 243
     else if x = 61 then (248 : ℚ) / 243
     else if x = 103 then (78 : ℚ) / 77
     else if x = 127 then (96 : ℚ) / 95
     else ((x : ℚ) + 1) / ((x : ℚ) - 1)) := by
  split_ifs with h3 hno hq5 h5 h7 h13 h31 h61 h103 h127
  · subst h3; norm_num
  · subst h3; norm_num
  · subst h3; norm_num
  · subst h5; norm_num
  · subst h7; norm_num
  · subst h13; norm_num
  · subst h31; norm_num
  · subst h61; norm_num
  · subst h103; norm_num
  · subst h127; norm_num
  · exact one_add_le_B hx

private lemma beta_step {no3p : Bool} {q p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpq : p ≠ q)
    (hc : c.Prime) (hc2 : c ≠ 2) (hd : c ∣ p + 1) (hno3 : no3p = true → ¬ 3 ∣ p + 1) :
    (1 + 1 / (c : ℚ)) *
      (if p = 3 then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
       else if p = 5 then (4 : ℚ) / 3
       else if p = 7 then (96 : ℚ) / 77
       else if p = 13 then (12 : ℚ) / 11
       else if p = 31 then (256 : ℚ) / 243
       else if p = 61 then (248 : ℚ) / 243
       else if p = 103 then (78 : ℚ) / 77
       else if p = 127 then (96 : ℚ) / 95
       else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
    (if c = 3 then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
     else if c = 5 then (4 : ℚ) / 3
     else if c = 7 then (96 : ℚ) / 77
     else if c = 13 then (12 : ℚ) / 11
     else if c = 31 then (256 : ℚ) / 243
     else if c = 61 then (248 : ℚ) / 243
     else if c = 103 then (78 : ℚ) / 77
     else if c = 127 then (96 : ℚ) / 95
     else ((c : ℚ) + 1) / ((c : ℚ) - 1)) := by
  have h2dvd : 2 ∣ p + 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two hp2
    exact ⟨t + 1, by omega⟩
  have h2c : 2 * c ∣ p + 1 :=
    (Nat.coprime_two_left.mpr (hc.odd_of_ne_two hc2)).mul_dvd_of_dvd_of_dvd h2dvd hd
  obtain ⟨k, hk⟩ := h2c
  have hk1 : 1 ≤ k := by
    by_contra! hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hleB : ∀ m : ℕ, 2 ≤ m → m ≤ p →
      (1 + 1 / (c : ℚ)) *
        (if p = 3 then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
         else if p = 5 then (4 : ℚ) / 3
         else if p = 7 then (96 : ℚ) / 77
         else if p = 13 then (12 : ℚ) / 11
         else if p = 31 then (256 : ℚ) / 243
         else if p = 61 then (248 : ℚ) / 243
         else if p = 103 then (78 : ℚ) / 77
         else if p = 127 then (96 : ℚ) / 95
         else ((p : ℚ) + 1) / ((p : ℚ) - 1)) ≤
      (1 + 1 / (c : ℚ)) * (((m : ℚ) + 1) / ((m : ℚ) - 1)) := fun m hm hmp =>
    mul_le_mul_of_nonneg_left ((beta_le_B no3p q p).trans (B_anti hm hmp)) (by positivity)
  by_cases hspec : c ∈ ({3, 5, 7, 13, 31, 61, 103, 127} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hspec
    rcases hspec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · cases no3p with
      | true => exact absurd hd (hno3 rfl)
      | false =>
        by_cases hk_1 : k = 1
        · have hp5 : p = 5 := by omega
          subst hp5
          have hq5 : q ≠ 5 := fun h => hpq h.symm
          simp [hq5]
          norm_num
        · have hp11 : 11 ≤ p := by omega
          refine (hleB 11 (by decide) hp11).trans ?_
          simp only [↓reduceIte, Bool.false_eq_true]
          split_ifs <;> norm_num
    · have hk2 : 2 ≤ k := by
        by_contra! hklt
        have := hp.eq_one_or_self_of_dvd 3 ⟨3, by omega⟩; omega
      have hp19 : 19 ≤ p := by omega
      exact (hleB 19 (by decide) hp19).trans (by norm_num)
    · by_cases hk_1 : k = 1
      · have hp13 : p = 13 := by omega
        subst hp13
        norm_num
      · have hk3 : 3 ≤ k := by
          by_contra! hklt
          have := hp.eq_one_or_self_of_dvd 3 ⟨9, by omega⟩; omega
        have hp41 : 41 ≤ p := by omega
        exact (hleB 41 (by decide) hp41).trans (by norm_num)
    · by_cases hk_4 : k = 4
      · have hp103 : p = 103 := by omega
        subst hp103
        norm_num
      · have hk7 : 7 ≤ k := by
          by_contra! hklt
          have hcases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 6 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl
          · have := hp.eq_one_or_self_of_dvd 5 ⟨5, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 3 ⟨17, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 7 ⟨11, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 3 ⟨43, by omega⟩; omega
          · have := hp.eq_one_or_self_of_dvd 5 ⟨31, by omega⟩; omega
        have hp181 : 181 ≤ p := by omega
        exact (hleB 181 (by decide) hp181).trans (by norm_num)
    · by_cases hk_1 : k = 1
      · have hp61 : p = 61 := by omega
        subst hp61
        norm_num
      · have hk3 : 3 ≤ k := by
          by_contra! hklt
          have := hp.eq_one_or_self_of_dvd 3 ⟨41, by omega⟩; omega
        have hp185 : 185 ≤ p := by omega
        exact (hleB 185 (by decide) hp185).trans (by norm_num)
    · have hk4 : 4 ≤ k := by
        by_contra! hklt
        have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases hcases with rfl | rfl | rfl
        · have := hp.eq_one_or_self_of_dvd 11 ⟨11, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 3 ⟨81, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 5 ⟨73, by omega⟩; omega
      have hp487 : 487 ≤ p := by omega
      exact (hleB 487 (by decide) hp487).trans (by norm_num)
    · have hk3 : 3 ≤ k := by
        by_contra! hklt
        have hcases : k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl
        · have := hp.eq_one_or_self_of_dvd 5 ⟨41, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 3 ⟨137, by omega⟩; omega
      have hp617 : 617 ≤ p := by omega
      exact (hleB 617 (by decide) hp617).trans (by norm_num)
    · have hk3 : 3 ≤ k := by
        by_contra! hklt
        have hcases : k = 1 ∨ k = 2 := by omega
        rcases hcases with rfl | rfl
        · have := hp.eq_one_or_self_of_dvd 11 ⟨23, by omega⟩; omega
        · have := hp.eq_one_or_self_of_dvd 3 ⟨169, by omega⟩; omega
      have hp761 : 761 ≤ p := by omega
      exact (hleB 761 (by decide) hp761).trans (by norm_num)
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hspec
    rcases hspec with ⟨hc3, hc5, hc7, hc13, hc31, hc61, hc103, hc127⟩
    simp only [hc3, hc5, hc7, hc13, hc31, hc61, hc103, hc127, ↓reduceIte]
    exact (mul_le_mul_of_nonneg_left (beta_le_B no3p q p) (by positivity)).trans
      (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

private lemma graham_beta_ceiling {no3p : Bool} {q j k a v₀ : ℕ} {T : Finset ℕ}
    (hq : q.Prime) (hq2 : q ≠ 2) (hv₀ : v₀ ≤ (2 ^ a + 1).factorization q)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hno3p : no3p = true → ∀ p ∈ T, ¬ 3 ∣ 1 + p)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤
      ((if 3 ∈ T then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
       (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
       (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
       (if 127 ∈ T then (96 : ℚ) / 95 else 1) *
       (2048 / 2047)) *
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  let g : ℕ → ℕ := fun p => Nat.minFac (ordCompl[q] (ordCompl[2] (p + 1)))
  let B : ℕ → ℚ := fun x => ((x : ℚ) + 1) / ((x : ℚ) - 1)
  let β : ℕ → ℚ := fun x =>
    if x = 3 then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
    else if x = 5 then (4 : ℚ) / 3
    else if x = 7 then (96 : ℚ) / 77
    else if x = 13 then (12 : ℚ) / 11
    else if x = 31 then (256 : ℚ) / 243
    else if x = 61 then (248 : ℚ) / 243
    else if x = 103 then (78 : ℚ) / 77
    else if x = 127 then (96 : ℚ) / 95
    else B x
  have hβ_le_B : ∀ x : ℕ, 2 ≤ x → β x ≤ B x := fun x _ => beta_le_B no3p q x
  have hone_le_β : ∀ x : ℕ, 2 ≤ x → 1 + 1 / (x : ℚ) ≤ β x := fun x hx =>
    one_add_le_beta no3p q x hx
  have hβ_ge_one : ∀ x : ℕ, 2 ≤ x → (1 : ℚ) ≤ β x := fun x hx => by
    have h0 : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
    linarith [hone_le_β x hx]
  have hg_dvd : ∀ p : ℕ, g p ∣ p + 1 := fun p =>
    (Nat.minFac_dvd _).trans ((Nat.ordCompl_dvd _ q).trans (Nat.ordCompl_dvd _ 2))
  have hg_eq_one : ∀ p : ℕ, g p = 1 → ∃ e, p + 1 = 2 ^ e * q ^ ((p + 1).factorization q) := by
    intro p h1
    set m := ordCompl[2] (p + 1)
    have hcomp1 : ordCompl[q] m = 1 := Nat.minFac_eq_one_iff.mp h1
    have hsplit2 : 2 ^ (p + 1).factorization 2 * m = p + 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    have hsplitq : q ^ m.factorization q * ordCompl[q] m = m :=
      Nat.ordProj_mul_ordCompl_eq_self m q
    rw [hcomp1, mul_one] at hsplitq
    have hm_pos : m ≠ 0 := (Nat.ordCompl_pos 2 (by omega)).ne'
    have hfacq : m.factorization q = (p + 1).factorization q := by
      have hf := congrArg (fun n : ℕ => n.factorization q) hsplit2
      try dsimp only at hf
      rw [Nat.factorization_mul (by positivity) hm_pos, Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq2, zero_add] at hf
      exact hf
    refine ⟨(p + 1).factorization 2, ?_⟩
    have hqm : q ^ (p + 1).factorization q = m := by rw [← hfacq]; exact hsplitq
    rw [hqm]
    exact hsplit2.symm
  have hg_ne_one : ∀ p : ℕ, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ q := by
    intro p hne
    have ho1 : ordCompl[q] (ordCompl[2] (p + 1)) ≠ 1 :=
      fun h => hne (Nat.minFac_eq_one_iff.mpr h)
    refine ⟨Nat.minFac_prime ho1, ?_, ?_⟩
    · intro h2
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [h2] at h3
      have hd : 2 ∣ ordCompl[2] (p + 1) := h3.trans (Nat.ordCompl_dvd _ q)
      exact Nat.not_dvd_ordCompl Nat.prime_two (by omega) hd
    · intro hqeq
      have h3 : g p ∣ ordCompl[q] (ordCompl[2] (p + 1)) := Nat.minFac_dvd _
      rw [hqeq] at h3
      exact Nat.not_dvd_ordCompl hq (Nat.ordCompl_pos 2 (by omega)).ne' h3
  have hg_mem_of_ne_one : ∀ p ∈ T, g p ≠ 1 → g p ∈ T := by
    intro p hp hne
    obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p hne
    have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
    exact mem_T_of_dvd hq hT hbal hgp hg2 hgq
      (dvd_mul_of_dvd_right (hd1.trans (Finset.dvd_prod_of_mem _ hp)) _)
  have hg_ne_one_of_mem : ∀ p ∈ T, g p ∈ T → g p ≠ 1 := by
    intro p _ hmem h1
    have hprime := (hT (g p) hmem).1
    rw [h1] at hprime
    exact Nat.not_prime_one hprime
  have hpath : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ T.filter (fun l => g l ∉ T), β l := by
    refine path_bound g β T.card T rfl
      (fun p hp => (hT p hp).1.pos)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have h2m := two_mul_le hgp hg2 (hT p hp).1 (hT p hp).2.1 (hg_dvd p)
        have := hgp.two_le
        omega)
      (fun p hp p' hp' hgmem heq => by
        obtain ⟨hgp, hg2, hgq⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        have hd1 : g p ∣ 1 + p := by rw [add_comm]; exact hg_dvd p
        have hd2 : g p ∣ 1 + p' := by rw [heq, add_comm]; exact hg_dvd p'
        exact shift_dvd_inj hq hT hbal hgp hg2 hgq hp hp' hd1 hd2)
      (fun p hp => hone_le_β p (hT p hp).1.two_le)
      (fun p hp hgmem => by
        obtain ⟨hgp, hg2, _⟩ := hg_ne_one p (hg_ne_one_of_mem p hp hgmem)
        exact beta_step (hT p hp).1 (hT p hp).2.1 (hT p hp).2.2 hgp hg2 (hg_dvd p)
          fun htr hd3 => hno3p htr p hp (by rwa [add_comm]))
  set L := T.filter (fun l => g l ∉ T)
  have hleaf_form : ∀ l ∈ L, ∃ e, l + 1 = 2 ^ e * q ^ ((l + 1).factorization q) := by
    intro l hl
    obtain ⟨hlT, hgl⟩ := Finset.mem_filter.mp hl
    by_cases h1 : g l = 1
    · exact hg_eq_one l h1
    · exact absurd (hg_mem_of_ne_one l hlT h1) hgl
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun l => q ∣ l + 1) β
  set Lq := L.filter (fun l => q ∣ l + 1)
  set L₀ := L.filter (fun l => ¬ q ∣ l + 1)
  have hL0_mers : ∀ l ∈ L₀, l.Prime ∧ l ∈ T ∧ ∃ e, l + 1 = 2 ^ e := by
    intro l hl
    obtain ⟨hlL, hnq⟩ := Finset.mem_filter.mp hl
    have hlT : l ∈ T := (Finset.mem_filter.mp hlL).1
    obtain ⟨e, he⟩ := hleaf_form l hlL
    rw [Nat.factorization_eq_zero_of_not_dvd hnq, pow_zero, mul_one] at he
    exact ⟨(hT l hlT).1, hlT, e, he⟩
  have hL0_split := Finset.prod_filter_mul_prod_filter_not L₀ (fun l => l < 8191) β
  have hL0_tail : ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), β l ≤ 2048 / 2047 := by
    have hleB : ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), β l ≤
        ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), B l :=
      Finset.prod_le_prod
        (fun l hl => by linarith [hβ_ge_one l (hL0_mers l (Finset.mem_filter.mp hl).1).1.two_le])
        (fun l hl => hβ_le_B l (hL0_mers l (Finset.mem_filter.mp hl).1).1.two_le)
    have htb := tail_bound _ (L₀.filter (fun l => ¬ l < 8191)) 8191 rfl (by norm_num)
      (fun l hl => by have := (Finset.mem_filter.mp hl).2; omega)
      (fun l hl l' hl' hlt => by
        obtain ⟨e, he⟩ := (hL0_mers l (Finset.mem_filter.mp hl).1).2.2
        obtain ⟨e', he'⟩ := (hL0_mers l' (Finset.mem_filter.mp hl').1).2.2
        have hee : e < e' := by
          by_contra hcon
          have : 2 ^ e' ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        have : 2 ^ (e + 1) ≤ 2 ^ e' := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [pow_succ] at this
        omega)
    exact hleB.trans (htb.trans (by norm_num))
  have hL0_small : ∏ l ∈ L₀.filter (fun l => l < 8191), β l ≤
      (if 3 ∈ T then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
      (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
      (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
      (if 127 ∈ T then (96 : ℚ) / 95 else 1) := by
    let f : ℕ → ℚ := fun x => if x ∈ T then β x else 1
    have heq_f : ∏ l ∈ L₀.filter (fun l => l < 8191), β l =
        ∏ l ∈ L₀.filter (fun l => l < 8191), f l :=
      Finset.prod_congr rfl fun l hl => by
        dsimp only [f]
        rw [if_pos (hL0_mers l (Finset.mem_filter.mp hl).1).2.1]
    have hsub : L₀.filter (fun l => l < 8191) ⊆ ({3, 7, 31, 127} : Finset ℕ) := by
      intro l hl
      obtain ⟨hl0, hlt⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlp, _, e, he⟩ := hL0_mers l hl0
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact mersenne_small hlp he hlt
    have hf1 : ∀ x ∈ ({3, 7, 31, 127} : Finset ℕ), (1 : ℚ) ≤ f x := by
      intro x hx
      dsimp only [f]
      split_ifs
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> exact hβ_ge_one _ (by decide)
      · exact le_rfl
    have hle := Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
      (fun i hi => by linarith [hf1 i (hsub hi)])
      (fun i hi _ => hf1 i hi)
    have heval : ∏ l ∈ ({3, 7, 31, 127} : Finset ℕ), f l =
        (if 3 ∈ T then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
        (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
        (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
        (if 127 ∈ T then (96 : ℚ) / 95 else 1) := by
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_singleton]
      dsimp only [f, β]
      norm_num
    rw [heq_f]
    exact hle.trans (le_of_eq heval)
  have hL0_le : ∏ l ∈ L₀, β l ≤
      (if 3 ∈ T then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
      (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
      (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
      (if 127 ∈ T then (96 : ℚ) / 95 else 1) *
      (2048 / 2047) := by
    rw [← hL0_split]
    have htail0 : 0 ≤ ∏ l ∈ L₀.filter (fun l => ¬ l < 8191), β l :=
      Finset.prod_nonneg fun l hl => by
        linarith [hβ_ge_one l (hL0_mers l (Finset.mem_filter.mp hl).1).1.two_le]
    have hsm0 : (0 : ℚ) ≤
        (if 3 ∈ T then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
        (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
        (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
        (if 127 ∈ T then (96 : ℚ) / 95 else 1) := by
      refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_ <;> (split_ifs <;> norm_num)
    exact mul_le_mul hL0_small hL0_tail htail0 hsm0
  have hLq_sum : ∑ l ∈ Lq, (l + 1).factorization q ≤ j - v₀ := by
    have hsub : Lq ⊆ T := fun l hl => (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    have hsum1 : ∑ l ∈ Lq, (l + 1).factorization q ≤ ∑ p ∈ T, (1 + p).factorization q := by
      have hcongr : ∑ l ∈ Lq, (l + 1).factorization q = ∑ l ∈ Lq, (1 + l).factorization q :=
        Finset.sum_congr rfl fun l _ => by rw [add_comm]
      rw [hcongr]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
    have hbalq := factorization_q_balance hq hq2 hT hbal
    omega
  have hLq_le : ∏ l ∈ Lq, β l ≤
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
        (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
    have hleB : ∏ l ∈ Lq, β l ≤ ∏ l ∈ Lq, B l :=
      Finset.prod_le_prod
        (fun l hl => by
          have hlT := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
          linarith [hβ_ge_one l (hT l hlT).1.two_le])
        (fun l hl => by
          have hlT := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
          exact hβ_le_B l (hT l hlT).1.two_le)
    refine hleB.trans (prod_q_leaves_le hq hq2 (fun l hl => ?_) hLq_sum)
    obtain ⟨hlL, hqd⟩ := Finset.mem_filter.mp hl
    have hlT : l ∈ T := (Finset.mem_filter.mp hlL).1
    exact ⟨(hT l hlT).1, (hT l hlT).2.1, hqd, hleaf_form l hlL⟩
  have hLq0 : 0 ≤ ∏ l ∈ Lq, β l := Finset.prod_nonneg fun l hl => by
    have hlT := (Finset.mem_filter.mp (Finset.mem_filter.mp hl).1).1
    linarith [hβ_ge_one l (hT l hlT).1.two_le]
  have hM0_nn : (0 : ℚ) ≤
      (if 3 ∈ T then (if no3p then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
      (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
      (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
      (if 127 ∈ T then (96 : ℚ) / 95 else 1) *
      (2048 / 2047) := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) (by norm_num) <;>
      (split_ifs <;> norm_num)
  calc
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ ∏ l ∈ L, β l := hpath
    _ = (∏ l ∈ L₀, β l) * (∏ l ∈ Lq, β l) := by rw [← hsplit, mul_comm]
    _ ≤ _ := mul_le_mul hL0_le hLq_le hLq0 hM0_nn

/- ### Section 5: Weight-gap bound directly bounding `M_T.card` -/

private lemma nat_lt_two_pow : ∀ n : ℕ, n < 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    omega

private lemma card_le_of_weight_lt {q j k a : ℕ} {T : Finset ℕ} {W : ℚ}
    (hq : q.Prime) (hq2 : q ≠ 2) (ha : max 5 k ≤ a)
    (hW_lt : W < (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q)
    (hbal : (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p)
    (hprod_le : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ W) :
    (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤
      Nat.ceil (W / ((2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k - W)) + 1 := by
  set R : ℚ := (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k
  have hka : k ≤ a := le_trans (le_max_right 5 k) ha
  have hrat : (1 + 1 / (2 : ℚ) ^ a) * ∏ p ∈ T, (1 + 1 / (p : ℚ)) = R :=
    rat_balance_eq hka hT hbal
  have hR_le : R ≤ (1 + 1 / (2 : ℚ) ^ a) * W := by
    rw [← hrat]
    exact mul_le_mul_of_nonneg_left hprod_le (by positivity)
  have h2a_pos : (0 : ℚ) < (2 : ℚ) ^ a := by positivity
  have hRW_pos : (0 : ℚ) < R - W := by linarith
  have h2a_le : (2 : ℚ) ^ a ≤ W / (R - W) := by
    have h1 : R - W ≤ W / (2 : ℚ) ^ a := by
      linarith [show (1 + 1 / (2 : ℚ) ^ a) * W = W + W / (2 : ℚ) ^ a by ring]
    have h2 : (R - W) * (2 : ℚ) ^ a ≤ W := (le_div_iff₀ h2a_pos).mp h1
    rw [le_div_iff₀ hRW_pos]
    linarith
  have ha_lt : (a : ℚ) < (2 : ℚ) ^ a := by exact_mod_cast nat_lt_two_pow a
  have hceil : W / (R - W) ≤ (Nat.ceil (W / (R - W)) : ℚ) := Nat.le_ceil _
  have ha_le : a ≤ Nat.ceil (W / (R - W)) := by
    have : (a : ℚ) < (Nat.ceil (W / (R - W)) : ℚ) + 1 := by linarith
    have hnat : a < Nat.ceil (W / (R - W)) + 1 := by exact_mod_cast this
    omega
  have h2bal : ∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k :=
    factorization_two_balance hq hq2 (by omega) hT hbal
  have hT_le : T.card ≤ ∑ p ∈ T, (1 + p).factorization 2 := by
    have h1 : T.card = ∑ _p ∈ T, (1 : ℕ) := by simp
    rw [h1]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨t, ht⟩ := (hT p hp).1.odd_of_ne_two (hT p hp).2.1
    exact (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp ⟨t + 1, by omega⟩
  have hM_le : (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ T.card :=
    Finset.card_filter_le _ _
  omega

private lemma Wq_nonneg {q b : ℕ} (hq3 : 3 ≤ q) :
    0 ≤ min (((q : ℚ) / ((q : ℚ) - 1)) ^ b)
      (∏ t ∈ Finset.Icc 1 b, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2))) := by
  refine le_min ?_ ?_
  · have hq3' : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq3
    exact pow_nonneg (div_nonneg (by linarith) (by linarith)) _
  · refine Finset.prod_nonneg fun t ht => ?_
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have hqt3 : 3 ≤ q ^ t := calc
      3 ≤ q := hq3
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht1
    have hqt' : (3 : ℚ) ≤ (q : ℚ) ^ t := by exact_mod_cast hqt3
    exact div_nonneg (by linarith) (by linarith)

end Helpers

/- ### Section 6: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro h1 h2 q j k hq hq2 hj hlo hhi hne
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  set R : ℚ := (2 * (q : ℚ) ^ j) / (2 : ℚ) ^ k
  -- Stratum 1: q ∣ 2 ^ a + 1.
  have hS1 : ∃ M₁ : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a → q ∣ 2 ^ a + 1 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M₁ := by
    by_cases ho_even : Even (orderOf (2 : ZMod q))
    · set d := orderOf (2 : ZMod q) / 2
      set v₀ := (2 ^ d + 1).factorization q
      set D₀ := ordCompl[q] (2 ^ d + 1)
      set M₀ : ℚ :=
        (if q ≠ 3 ∧ (4 : ℚ) / 3 < R then
          (if Odd d then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) *
        (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) *
        (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) *
        (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) * (2048 / 2047)
      set Wq : ℚ :=
        min (((q : ℚ) / ((q : ℚ) - 1)) ^ (j - v₀))
          (∏ t ∈ Finset.Icc 1 (j - v₀), ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
      have ho2 : 2 ≤ orderOf (2 : ZMod q) := two_le_orderOf_two hq hq2
      have hd1 : 1 ≤ d := by obtain ⟨t, ht⟩ := ho_even; omega
      have hqd : q ∣ 2 ^ d + 1 := dvd_two_pow_half_orderOf_add_one hq hq2 ho_even
      by_cases hv₀_le : v₀ ≤ j
      · by_cases hsqD0 : Squarefree D₀
        · by_cases hD0_lt : (∏ r ∈ D₀.primeFactors, (1 + 1 / (r : ℚ))) < R
          · have hW_bound : ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a → q ∣ 2 ^ a + 1 →
                (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
                (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
                ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ M₀ * Wq := by
              intro a T ha hqa hT hbal
              have hka : k ≤ a := le_trans (le_max_right 5 k) ha
              obtain ⟨m, hm, rfl⟩ := exists_odd_mul_of_dvd_two_pow_add_one hq hq2 ho_even hqa
              have hlte := lte_two_pow_mul hq hq2 hqd hm
              have hv₀_a : v₀ ≤ (2 ^ (d * m) + 1).factorization q := by omega
              have hgb := graham_beta_ceiling (no3p := decide (Odd d ∧ q ≠ 3))
                hq hq2 hv₀_a hT
                (fun htr p hp hd3 => by
                  obtain ⟨hodd_d, hq3ne⟩ := of_decide_eq_true htr
                  have h3pow : 3 ∣ 2 ^ (d * m) + 1 :=
                    three_dvd_two_pow_odd_add_one (hodd_d.mul hm)
                  exact not_sq_dvd_lhs hq hT hbal Nat.prime_three (by decide) (Ne.symm hq3ne)
                    (mul_dvd_mul h3pow (hd3.trans (Finset.dvd_prod_of_mem _ hp))))
                hbal
              have h3 : (if 3 ∈ T then (if decide (Odd d ∧ q ≠ 3) then (4 : ℚ) / 3
                    else if q = 5 then 8 / 5 else 16 / 9) else 1) ≤
                  (if q ≠ 3 ∧ (4 : ℚ) / 3 < R then
                    (if Odd d then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9) else 1) := by
                by_cases h3T : 3 ∈ T
                · have hq3ne : q ≠ 3 := fun h => (hT 3 h3T).2.2 h.symm
                  have hlt3 := one_add_inv_lt_R hka hT hbal h3T
                  have h4R : (4 : ℚ) / 3 < R := by
                    have : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
                    linarith
                  by_cases hodd_d : Odd d
                  · simp [h3T, hq3ne, h4R, hodd_d]
                  · simp [h3T, hq3ne, h4R, hodd_d]
                · rw [if_neg h3T]
                  split_ifs <;> norm_num
              have h7 : (if 7 ∈ T then (96 : ℚ) / 77 else 1) ≤
                  (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) := by
                by_cases h7T : 7 ∈ T
                · have hlt7 := one_add_inv_lt_R hka hT hbal h7T
                  have h8R : (8 : ℚ) / 7 < R := by
                    have : (1 : ℚ) + 1 / ((7 : ℕ) : ℚ) = 8 / 7 := by norm_num
                    linarith
                  rw [if_pos h7T, if_pos h8R]
                · rw [if_neg h7T]
                  split_ifs <;> norm_num
              have h31 : (if 31 ∈ T then (256 : ℚ) / 243 else 1) ≤
                  (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) := by
                by_cases h31T : 31 ∈ T
                · have hlt31 := one_add_inv_lt_R hka hT hbal h31T
                  have h32R : (32 : ℚ) / 31 < R := by
                    have : (1 : ℚ) + 1 / ((31 : ℕ) : ℚ) = 32 / 31 := by norm_num
                    linarith
                  rw [if_pos h31T, if_pos h32R]
                · rw [if_neg h31T]
                  split_ifs <;> norm_num
              have h127 : (if 127 ∈ T then (96 : ℚ) / 95 else 1) ≤
                  (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) := by
                by_cases h127T : 127 ∈ T
                · have hlt127 := one_add_inv_lt_R hka hT hbal h127T
                  have h128R : (128 : ℚ) / 127 < R := by
                    have : (1 : ℚ) + 1 / ((127 : ℕ) : ℚ) = 128 / 127 := by norm_num
                    linarith
                  rw [if_pos h127T, if_pos h128R]
                · rw [if_neg h127T]
                  split_ifs <;> norm_num
              have hMle :
                  ((if 3 ∈ T then (if decide (Odd d ∧ q ≠ 3) then (4 : ℚ) / 3
                      else if q = 5 then 8 / 5 else 16 / 9) else 1) *
                   (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
                   (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
                   (if 127 ∈ T then (96 : ℚ) / 95 else 1) * (2048 / 2047)) ≤ M₀ := by
                dsimp only [M₀]
                gcongr
              exact hgb.trans (mul_le_mul_of_nonneg_right hMle (Wq_nonneg hq3))
            by_cases hR_le : R ≤ M₀ * Wq
            · obtain ⟨M, hM⟩ := h1 q j k hq hq2 hj hlo hhi hne ho_even hv₀_le hsqD0 hD0_lt hR_le
              set W3 : ℚ := (536870912 : ℚ) / 404292735 * Wq
              refine ⟨max M (Nat.ceil (W3 / (R - W3)) + 1), ?_⟩
              intro a T ha hqa hT hbal
              have hka : k ≤ a := le_trans (le_max_right 5 k) ha
              obtain ⟨m, hm, rfl⟩ := exists_odd_mul_of_dvd_two_pow_add_one hq hq2 ho_even hqa
              have hlte := lte_two_pow_mul hq hq2 hqd hm
              have hqbal := factorization_q_balance hq hq2 hT hbal
              by_cases h3exc : W3 < R ∧ 3 ∉ T
              · have hv₀_a : v₀ ≤ (2 ^ (d * m) + 1).factorization q := by omega
                have hgb := graham_beta_ceiling (no3p := false) hq hq2 hv₀_a hT
                  (fun h => by cases h) hbal
                have hcoef :
                    ((if 3 ∈ T then (if false then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
                        else 1) *
                     (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
                     (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
                     (if 127 ∈ T then (96 : ℚ) / 95 else 1) * (2048 / 2047)) ≤
                    536870912 / 404292735 := by
                  rw [if_neg h3exc.2, one_mul]
                  have h7le : (if 7 ∈ T then (96 : ℚ) / 77 else 1) ≤ 96 / 77 := by
                    split_ifs <;> norm_num
                  have h31le : (if 31 ∈ T then (256 : ℚ) / 243 else 1) ≤ 256 / 243 := by
                    split_ifs <;> norm_num
                  have h127le : (if 127 ∈ T then (96 : ℚ) / 95 else 1) ≤ 96 / 95 := by
                    split_ifs <;> norm_num
                  calc
                    (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
                        (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
                        (if 127 ∈ T then (96 : ℚ) / 95 else 1) * (2048 / 2047)
                        ≤ (96 / 77) * (256 / 243) * (96 / 95) * (2048 / 2047) := by gcongr
                    _ = 536870912 / 404292735 := by norm_num
                have hprod_le : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ W3 :=
                  hgb.trans (mul_le_mul_of_nonneg_right hcoef (Wq_nonneg hq3))
                exact (card_le_of_weight_lt hq hq2 ha h3exc.1 hT hbal hprod_le).trans
                  (le_max_right _ _)
              · have hforce3 : W3 < R → 3 ∈ T := by
                  intro hlt
                  by_contra h3n
                  exact h3exc ⟨hlt, h3n⟩
                have hT_ext : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ 1 + 1 / (p : ℚ) < R :=
                  fun p hp => ⟨(hT p hp).1, (hT p hp).2.1, (hT p hp).2.2,
                    one_add_inv_lt_R hka hT hbal hp⟩
                have hD0_lock : ∀ r ∈ D₀.primeFactors, r ∈ T ∧ ∀ p ∈ T, ¬ r ∣ 1 + p :=
                  fun r hr => mem_T_and_no_parent_of_D0 hq hd1 hm hT hbal hr
                have hbudg : m.factorization q + ∑ p ∈ T, (1 + p).factorization q = j - v₀ := by
                  rw [hlte] at hqbal
                  omega
                have hmfq : m.factorization q ≤ j - v₀ := by omega
                have h2bal := factorization_two_balance hq hq2 (by omega) hT hbal
                obtain ⟨hmspec, hmprod⟩ := mersenne_sponsorship hq hT hbal
                exact (hM m T hm ha hmfq hT_ext hD0_lock hbudg h2bal hforce3 hmspec hmprod hbal).trans
                  (le_max_left _ _)
            · push Not at hR_le
              refine ⟨Nat.ceil (M₀ * Wq / (R - M₀ * Wq)) + 1, ?_⟩
              intro a T ha hqa hT hbal
              exact card_le_of_weight_lt hq hq2 ha hR_le hT hbal (hW_bound a T ha hqa hT hbal)
          · refine ⟨0, ?_⟩
            intro a T ha hqa hT hbal
            exfalso
            have hka : k ≤ a := le_trans (le_max_right 5 k) ha
            obtain ⟨m, hm, rfl⟩ := exists_odd_mul_of_dvd_two_pow_add_one hq hq2 ho_even hqa
            have hsub : D₀.primeFactors ⊆ T := fun r hr =>
              (mem_T_and_no_parent_of_D0 hq hd1 hm hT hbal hr).1
            have hle_prod : ∏ r ∈ D₀.primeFactors, (1 + 1 / (r : ℚ)) ≤
                ∏ p ∈ T, (1 + 1 / (p : ℚ)) :=
              Finset.prod_le_prod_of_subset_of_one_le hsub
                (fun _ _ => by positivity)
                (fun x _ _ => by
                  have h0 : (0 : ℚ) ≤ 1 / (x : ℚ) := by positivity
                  linarith)
            exact hD0_lt (lt_of_le_of_lt hle_prod (prod_lt_R hka hT hbal))
        · refine ⟨0, ?_⟩
          intro a T ha hqa hT hbal
          exfalso
          obtain ⟨m, hm, rfl⟩ := exists_odd_mul_of_dvd_two_pow_add_one hq hq2 ho_even hqa
          have hsqa := squarefree_ordCompl_of_bal hq (by omega) hT hbal
          exact hsqD0 (hsqa.squarefree_of_dvd (ordCompl_dvd_of_odd_mul hq hm))
      · refine ⟨0, ?_⟩
        intro a T _ hqa hT hbal
        exfalso
        obtain ⟨m, hm, rfl⟩ := exists_odd_mul_of_dvd_two_pow_add_one hq hq2 ho_even hqa
        have hlte := lte_two_pow_mul hq hq2 hqd hm
        have hqbal := factorization_q_balance hq hq2 hT hbal
        rw [hlte] at hqbal
        omega
    · refine ⟨0, ?_⟩
      intro a _ _ hqa _ _
      exact absurd (even_orderOf_of_dvd_two_pow_add_one hq hq2 hqa) ho_even
  -- Stratum 2: ¬ q ∣ 2 ^ a + 1.
  have hS2 : ∃ M₂ : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a → ¬ q ∣ 2 ^ a + 1 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
      (T.filter (fun p => ordCompl[2] (1 + p) = 1)).card ≤ M₂ := by
    set M₀ : ℚ :=
      (if q ≠ 3 ∧ (4 : ℚ) / 3 < R then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) *
      (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) *
      (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) *
      (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) * (2048 / 2047)
    set Wq : ℚ :=
      min (((q : ℚ) / ((q : ℚ) - 1)) ^ j)
        (∏ t ∈ Finset.Icc 1 j, ((q : ℚ) ^ t / ((q : ℚ) ^ t - 2)))
    have hW_bound : ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
        (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
        (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * q ^ j * ∏ p ∈ T, p →
        ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ M₀ * Wq := by
      intro a T ha hT hbal
      have hka : k ≤ a := le_trans (le_max_right 5 k) ha
      have hgb := graham_beta_ceiling (no3p := false) (v₀ := 0) hq hq2 (Nat.zero_le _) hT
        (fun h => by cases h) hbal
      have h3 : (if 3 ∈ T then (if false then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
            else 1) ≤
          (if q ≠ 3 ∧ (4 : ℚ) / 3 < R then (if q = 5 then (8 : ℚ) / 5 else 16 / 9) else 1) := by
        by_cases h3T : 3 ∈ T
        · have hq3ne : q ≠ 3 := fun h => (hT 3 h3T).2.2 h.symm
          have hlt3 := one_add_inv_lt_R hka hT hbal h3T
          have h4R : (4 : ℚ) / 3 < R := by
            have : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
            linarith
          simp [h3T, hq3ne, h4R]
        · rw [if_neg h3T]
          split_ifs <;> norm_num
      have h7 : (if 7 ∈ T then (96 : ℚ) / 77 else 1) ≤
          (if (8 : ℚ) / 7 < R then (96 : ℚ) / 77 else 1) := by
        by_cases h7T : 7 ∈ T
        · have hlt7 := one_add_inv_lt_R hka hT hbal h7T
          have h8R : (8 : ℚ) / 7 < R := by
            have : (1 : ℚ) + 1 / ((7 : ℕ) : ℚ) = 8 / 7 := by norm_num
            linarith
          rw [if_pos h7T, if_pos h8R]
        · rw [if_neg h7T]
          split_ifs <;> norm_num
      have h31 : (if 31 ∈ T then (256 : ℚ) / 243 else 1) ≤
          (if (32 : ℚ) / 31 < R then (256 : ℚ) / 243 else 1) := by
        by_cases h31T : 31 ∈ T
        · have hlt31 := one_add_inv_lt_R hka hT hbal h31T
          have h32R : (32 : ℚ) / 31 < R := by
            have : (1 : ℚ) + 1 / ((31 : ℕ) : ℚ) = 32 / 31 := by norm_num
            linarith
          rw [if_pos h31T, if_pos h32R]
        · rw [if_neg h31T]
          split_ifs <;> norm_num
      have h127 : (if 127 ∈ T then (96 : ℚ) / 95 else 1) ≤
          (if (128 : ℚ) / 127 < R then (96 : ℚ) / 95 else 1) := by
        by_cases h127T : 127 ∈ T
        · have hlt127 := one_add_inv_lt_R hka hT hbal h127T
          have h128R : (128 : ℚ) / 127 < R := by
            have : (1 : ℚ) + 1 / ((127 : ℕ) : ℚ) = 128 / 127 := by norm_num
            linarith
          rw [if_pos h127T, if_pos h128R]
        · rw [if_neg h127T]
          split_ifs <;> norm_num
      have hMle :
          ((if 3 ∈ T then (if false then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
              else 1) *
           (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
           (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
           (if 127 ∈ T then (96 : ℚ) / 95 else 1) * (2048 / 2047)) ≤ M₀ := by
        dsimp only [M₀]
        gcongr
      rw [Nat.sub_zero] at hgb
      exact hgb.trans (mul_le_mul_of_nonneg_right hMle (Wq_nonneg hq3))
    by_cases hR_le : R ≤ M₀ * Wq
    · obtain ⟨M, hM⟩ := h2 q j k hq hq2 hj hlo hhi hne hR_le
      set W3 : ℚ := (536870912 : ℚ) / 404292735 * Wq
      refine ⟨max M (Nat.ceil (W3 / (R - W3)) + 1), ?_⟩
      intro a T ha hnq hT hbal
      have hka : k ≤ a := le_trans (le_max_right 5 k) ha
      by_cases h3exc : W3 < R ∧ 3 ∉ T
      · have hgb := graham_beta_ceiling (no3p := false) (v₀ := 0) hq hq2 (Nat.zero_le _) hT
          (fun h => by cases h) hbal
        rw [Nat.sub_zero] at hgb
        have hcoef :
            ((if 3 ∈ T then (if false then (4 : ℚ) / 3 else if q = 5 then 8 / 5 else 16 / 9)
                else 1) *
             (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
             (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
             (if 127 ∈ T then (96 : ℚ) / 95 else 1) * (2048 / 2047)) ≤
            536870912 / 404292735 := by
          rw [if_neg h3exc.2, one_mul]
          have h7le : (if 7 ∈ T then (96 : ℚ) / 77 else 1) ≤ 96 / 77 := by
            split_ifs <;> norm_num
          have h31le : (if 31 ∈ T then (256 : ℚ) / 243 else 1) ≤ 256 / 243 := by
            split_ifs <;> norm_num
          have h127le : (if 127 ∈ T then (96 : ℚ) / 95 else 1) ≤ 96 / 95 := by
            split_ifs <;> norm_num
          calc
            (if 7 ∈ T then (96 : ℚ) / 77 else 1) *
                (if 31 ∈ T then (256 : ℚ) / 243 else 1) *
                (if 127 ∈ T then (96 : ℚ) / 95 else 1) * (2048 / 2047)
                ≤ (96 / 77) * (256 / 243) * (96 / 95) * (2048 / 2047) := by gcongr
            _ = 536870912 / 404292735 := by norm_num
        have hprod_le : ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ W3 :=
          hgb.trans (mul_le_mul_of_nonneg_right hcoef (Wq_nonneg hq3))
        exact (card_le_of_weight_lt hq hq2 ha h3exc.1 hT hbal hprod_le).trans (le_max_right _ _)
      · have hforce3 : W3 < R → 3 ∈ T := by
          intro hlt
          by_contra h3n
          exact h3exc ⟨hlt, h3n⟩
        have hT_ext : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≠ q ∧ 1 + 1 / (p : ℚ) < R :=
          fun p hp => ⟨(hT p hp).1, (hT p hp).2.1, (hT p hp).2.2,
            one_add_inv_lt_R hka hT hbal hp⟩
        have hqbal := factorization_q_balance hq hq2 hT hbal
        have hfq0 : (2 ^ a + 1).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hnq
        have hsumq : ∑ p ∈ T, (1 + p).factorization q = j := by omega
        have hqdiv1 : 1 ≤ (T.filter (fun p => q ∣ 1 + p)).card := by
          refine Finset.card_pos.mpr ?_
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have h0 : ∑ p ∈ T, (1 + p).factorization q = 0 := by
            refine Finset.sum_eq_zero fun p hp => ?_
            refine Nat.factorization_eq_zero_of_not_dvd fun hqd => ?_
            have hmem : p ∈ T.filter (fun x => q ∣ 1 + x) := Finset.mem_filter.mpr ⟨hp, hqd⟩
            rw [hemp] at hmem
            exact Finset.notMem_empty p hmem
          omega
        have h2bal := factorization_two_balance hq hq2 (by omega) hT hbal
        have hodd3 : Odd a → q ≠ 3 → 3 ∈ T ∧ ∀ p ∈ T, ¬ 3 ∣ 1 + p := by
          intro hodd hq3ne
          have h3pow : 3 ∣ 2 ^ a + 1 := three_dvd_two_pow_odd_add_one hodd
          refine ⟨mem_T_of_dvd hq hT hbal Nat.prime_three (by decide) (Ne.symm hq3ne)
              (dvd_mul_of_dvd_left h3pow _), fun p hp hd3 => ?_⟩
          exact not_sq_dvd_lhs hq hT hbal Nat.prime_three (by decide) (Ne.symm hq3ne)
            (mul_dvd_mul h3pow (hd3.trans (Finset.dvd_prod_of_mem _ hp)))
        obtain ⟨hmspec, hmprod⟩ := mersenne_sponsorship hq hT hbal
        exact (hM a T ha hnq hT_ext hsumq hqdiv1 h2bal hforce3 hodd3 hmspec hmprod hbal).trans
          (le_max_left _ _)
    · push Not at hR_le
      refine ⟨Nat.ceil (M₀ * Wq / (R - M₀ * Wq)) + 1, ?_⟩
      intro a T ha _ hT hbal
      exact card_le_of_weight_lt hq hq2 ha hR_le hT hbal (hW_bound a T ha hT hbal)
  -- Combine both strata.
  obtain ⟨M₁, hM₁⟩ := hS1
  obtain ⟨M₂, hM₂⟩ := hS2
  refine ⟨max M₁ M₂, ?_⟩
  intro a T ha hT hbal
  by_cases hqa : q ∣ 2 ^ a + 1
  · exact (hM₁ a T ha hqa hT hbal).trans (le_max_left _ _)
  · exact (hM₂ a T ha hqa hT hbal).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R2
