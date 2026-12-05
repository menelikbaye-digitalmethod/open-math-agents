import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R2.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R2.H3
-- Credit: @tsik2011-dev

/-!
# 3-divisibility dichotomy and global 2-mod-3 prime-power budget for R2.H3

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R2.H3` by instantiating the `H2` factorization
inequality on `P = n.primeFactors` and `e = n.factorization` together with
`∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n`.

Proved unconditionally before `def H1`:
- `mod3_class_budget`:
  `(n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3`.

Splitting on `3 ∣ n` decomposes `H3` cleanly into:
- `H1`: `¬ 3 ∣ n` branch, where the `3`-budget forces `Even (n.factorization p)` for EVERY prime
  `p ∈ n.primeFactors` with `p % 3 = 2` (so no simple odd `2 mod 3` prime can divide `n`, and
  even `2` must have even 2-adic valuation).
- `H2`: `3 ∣ n` branch equipped explicitly with the `3`-budget bound
  `(n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤ n.factorization 3`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2_H3_R1

open Finset
open scoped BigOperators

private theorem mod3_class_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
        (∏ p ∈ P, (1 + p ^ e p)).factorization 3) :
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 := by
  have hspec := h2 n.primeFactors n.factorization
  have hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  rw [hprod, Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply] at hspec
  have h23 : (2 : ℕ).factorization 3 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (by decide)
  simpa [h23] using hspec

private theorem even_mod3_of_not_three_dvd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h2 : ∀ (P : Finset ℕ) (e : ℕ → ℕ),
      (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
        (∏ p ∈ P, (1 + p ^ e p)).factorization 3)
    (hn3 : ¬ 3 ∣ n) :
    ∀ p ∈ n.primeFactors, p % 3 = 2 → Even (n.factorization p) := by
  have hbud := mod3_class_budget hn h2
  have hfac3 : n.factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd hn3
  rw [hfac3] at hbud
  have hzero : (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))) = ∅ :=
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hbud)
  intro p hp hmod
  by_contra heven
  have hodd : Odd (n.factorization p) := Nat.not_even_iff_odd.mp heven
  have hmem : p ∈ n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p)) :=
    Finset.mem_filter.mpr ⟨hp, hmod, hodd⟩
  rw [hzero] at hmem
  exact absurd hmem (Finset.notMem_empty p)

/-- Coprime-to-3 branch (`¬ 3 ∣ n`), where every `2 mod 3` prime factor of `n` has even exponent. -/
def H1 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∀ K z : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors, p % 3 = 2 → Even (n.factorization p)) →
    padicValNat 2 n ≤ A

/-- `3 ∣ n` branch equipped with the `3`-adic budget on `2 mod 3` odd-exponent prime factors. -/
def H2 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  (∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3) →
  ∀ K z : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ q ∈ S, 128 ≤ q ∧ S.card + 3 ≤ q) ∧
      ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → z ∈ S → 3 ∣ n →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      n.factorization 3 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2.H3 := by
  intro h1 h2 hc1 hc2 K z
  obtain ⟨A₁, hA₁⟩ := h1 hc1 hc2 K z
  obtain ⟨A₂, hA₂⟩ := h2 hc1 hc2 K z
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hnsq S hS hbad hK hz
  by_cases h3 : 3 ∣ n
  · exact (hA₂ n hn hnsq S hS hbad hK hz h3 (mod3_class_budget hn hc2)).trans (le_max_right _ _)
  · exact (hA₁ n hn hnsq S hS hbad hK hz h3 (even_mod3_of_not_three_dvd hn hc2 h3)).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R2_H3_R1
