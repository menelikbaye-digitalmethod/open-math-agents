import OMAReductions.R_Erdos1052_erdos_1052_R4

-- Reduction Erdos1052.erdos_1052.R4.H2.R1 of step Erdos1052.erdos_1052.R4.H2
-- Credit: @Dolcruz

/-!
# Parity, 2-adic lifting, and mod-3 obstruction reduction for repeated odd prime factors

This reduction attacks `Erdos1052.erdos_1052.R4.H2` (uniformly bounding the number of repeated odd
prime factors `q^e ∥ n` with `e ≥ 2` in a unitary perfect number `n`) by establishing unconditionally
the arithmetic dichotomy between even and odd exponents:

1. **Even-exponent arithmetic obstruction (`2 ≤ e`, `Even e`)**: For every odd prime `q` and every
   even exponent `e`, `q^e ≡ 1 (mod 4)` forces the exact 2-adic valuation `(1 + q^e).factorization 2 = 1`,
   while `q^e = (q^{e/2})^2 ≡ 0, 1 (mod 3)` forces the 3-adic obstruction `¬ 3 ∣ 1 + q^e`. Thus even
   powers contribute minimal 2-adic weight and can never supply factors of `3` to the unitary balance
   equation.

2. **Odd-exponent lifting and factorization (`3 ≤ e`, `Odd e`)**: For every odd prime `q` and every
   odd exponent `e = 2m + 1`, induction yields an explicit odd quotient `t` with
   `1 + q^e = (1 + q) * t`. Consequently `1 + q ∣ 1 + q^e` and the 2-adic valuation lifts exactly:
   `(1 + q^e).factorization 2 = (1 + q).factorization 2`.

This splits `Erdos1052.erdos_1052.R4.H2` cleanly into:
- `H1`: uniform bound on even-exponent repeated odd prime factors (with exact 2-adic valuation `1`
  and `3 ∤ 1 + q^e`), and
- `H2`: uniform bound on odd-exponent repeated odd prime factors (`3 ≤ e`, carrying the divisor
  `1 + q ∣ 1 + q^e` and exact 2-adic lifting `(1 + q^e).factorization 2 = (1 + q).factorization 2`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1

/-- Uniform bound on even-exponent repeated odd prime factors of a unitary perfect number,
carrying their exact 2-adic valuation `1` and mod-3 non-divisibility `¬ 3 ∣ 1 + q ^ e`. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
        (1 + q ^ n.factorization q).factorization 2 = 1 ∧
        ¬ 3 ∣ 1 + q ^ n.factorization q)).card ≤ B₁

/-- Uniform bound on odd-exponent repeated odd prime factors (`3 ≤ e`) of a unitary perfect number,
carrying the factor `1 + q ∣ 1 + q ^ e` and exact 2-adic lifting. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        (1 + q) ∣ 1 + q ^ n.factorization q ∧
        (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2)).card ≤ B₂

lemma two_val_one_add_odd_pow_even {q e : ℕ} (hq : Odd q) (he : Even e) :
    (1 + q ^ e).factorization 2 = 1 := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨t, rfl⟩ := hq
  have hmod4 : ∀ j : ℕ, (2 * t + 1) ^ (j + j) % 4 = 1 := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih =>
      have hstep : (2 * t + 1) ^ (j + 1 + (j + 1)) =
          (2 * t + 1) ^ (j + j) * (4 * (t * t + t) + 1) := by ring
      rw [hstep, Nat.mul_mod, ih]
      omega
  have h1mod4 : (1 + (2 * t + 1) ^ (m + m)) % 4 = 2 := by
    have := hmod4 m
    omega
  have hne : 1 + (2 * t + 1) ^ (m + m) ≠ 0 := by positivity
  have h2dvd : 2 ^ 1 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + (2 * t + 1) ^ (m + m) := by omega
  have hge1 : 1 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2dvd
  have hlt2 : ¬ 2 ≤ (1 + (2 * t + 1) ^ (m + m)).factorization 2 := fun h =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
  omega

lemma not_three_dvd_one_add_pow_even (q : ℕ) {e : ℕ} (he : Even e) :
    ¬ 3 ∣ 1 + q ^ e := by
  obtain ⟨m, rfl⟩ := he
  have hsq : q ^ (m + m) = (q ^ m) * (q ^ m) := by rw [pow_add]
  rw [hsq]
  have hr : (q ^ m) % 3 = 0 ∨ (q ^ m) % 3 = 1 ∨ (q ^ m) % 3 = 2 := by omega
  have hmul : (q ^ m * q ^ m) % 3 = ((q ^ m % 3) * (q ^ m % 3)) % 3 := Nat.mul_mod _ _ 3
  intro h3
  have h0 : (1 + q ^ m * q ^ m) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  rcases hr with h | h | h <;> rw [h] at hmul <;> omega

lemma one_add_pow_odd_eq_mul_odd {q e : ℕ} (hq : Odd q) (he : Odd e) :
    ∃ t : ℕ, Odd t ∧ 1 + q ^ e = (1 + q) * t := by
  obtain ⟨m, rfl⟩ := he
  obtain ⟨r, rfl⟩ := hq
  induction m with
  | zero =>
    exact ⟨1, ⟨0, by ring⟩, by ring⟩
  | succ m ih =>
    obtain ⟨t, ⟨k, rfl⟩, ht⟩ := ih
    refine ⟨(2 * k + 1) + (2 * r + 1) ^ (2 * m + 1) * (2 * r), ?_, ?_⟩
    · exact ⟨k + (2 * r + 1) ^ (2 * m + 1) * r, by ring⟩
    · have hid :
          1 + (2 * r + 1) ^ (2 * (m + 1) + 1) =
            (1 + (2 * r + 1) ^ (2 * m + 1)) +
              (1 + (2 * r + 1)) * ((2 * r + 1) ^ (2 * m + 1) * (2 * r)) := by ring
      rw [hid, ht]
      ring

lemma two_val_one_add_odd_pow_odd {q e : ℕ} (hq : Odd q) (he : Odd e) :
    (1 + q) ∣ 1 + q ^ e ∧ (1 + q ^ e).factorization 2 = (1 + q).factorization 2 := by
  obtain ⟨t, ht_odd, ht_eq⟩ := one_add_pow_odd_eq_mul_odd hq he
  refine ⟨⟨t, ht_eq⟩, ?_⟩
  have hq0 : 1 + q ≠ 0 := by omega
  have ht0 : t ≠ 0 := by
    obtain ⟨k, rfl⟩ := ht_odd
    omega
  have ht2 : ¬ 2 ∣ t := by
    obtain ⟨k, rfl⟩ := ht_odd
    omega
  rw [ht_eq, Nat.factorization_mul hq0 ht0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd ht2, add_zero]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4.H2 := by
  intro h1 h2
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  refine ⟨B₁ + B₂, fun n hn => ?_⟩
  let S₁ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q) ∧
      (1 + q ^ n.factorization q).factorization 2 = 1 ∧
      ¬ 3 ∣ 1 + q ^ n.factorization q)
  let S₂ := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q) ∣ 1 + q ^ n.factorization q ∧
      (1 + q ^ n.factorization q).factorization 2 = (1 + q).factorization 2)
  have hsub : n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q) ⊆ S₁ ∪ S₂ := by
    intro q hq
    obtain ⟨hqm, hq2, hqe⟩ := Finset.mem_filter.mp hq
    have hqOdd : Odd q := (Nat.prime_of_mem_primeFactors hqm).odd_of_ne_two hq2
    rcases Nat.even_or_odd (n.factorization q) with heven | hodd
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨hqm, hq2, hqe, heven,
          two_val_one_add_odd_pow_even hqOdd heven,
          not_three_dvd_one_add_pow_even q heven⟩)
    · have h3 : 3 ≤ n.factorization q := by
        obtain ⟨k, hk⟩ := hodd
        omega
      have hlte := two_val_one_add_odd_pow_odd hqOdd hodd
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨hqm, hq2, h3, hodd, hlte.1, hlte.2⟩)
  have hle : (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q)).card ≤
      S₁.card + S₂.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le S₁ S₂)
  have hb1 : S₁.card ≤ B₁ := hB₁ n hn
  have hb2 : S₂.card ≤ B₂ := hB₂ n hn
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1
