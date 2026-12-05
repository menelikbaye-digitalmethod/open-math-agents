import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3
import Mathlib

/-!
# Modulo-3 Cyclotomic Dichotomy and 3-Adic Prime-Class Control for `Erdos1052.R1.H2.R3.H2`

We reduce `OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2` via 3-adic valuation analysis
on the odd prime factors `P = n.primeFactors.erase 2`:

1. `H1`: modulo-3 divisibility dichotomy (`3 ∣ 1 + p^e` when `p % 3 = 2 ∧ Odd e`,
   and `¬ 3 ∣ 1 + p^e` when `p % 3 = 1` or `p % 3 = 2 ∧ Even e`).
2. `H2`: the number of primes `p ∈ P` with `p % 3 = 2` and `Odd (e p)` is bounded
   above by `(∏ p ∈ P, (1 + p ^ e p)).factorization 3`.
3. `H3`: boundedness of `|n.primeFactors.erase 2|` given the modulo-3 cyclotomic
   dichotomy and 3-adic class bound.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2

open Finset
open scoped BigOperators

/-- Modulo-3 cyclotomic divisibility dichotomy for `1 + p^e`. -/
def H1 : Prop :=
  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Cardinality bound on the `(p ≡ 2 mod 3, Odd e_p)` prime class via `.factorization 3`. -/
def H2 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Odd-prime count bound equipped with modulo-3 dichotomy and 3-adic prime-class cap. -/
def H3 : Prop :=
  (∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)) →
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    1 ≤ padicValNat 2 n →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ 2 ≤ n.factorization p) →
    (1 + 2 ^ padicValNat 2 n) * ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) =
      2 ^ (padicValNat 2 n + 1) * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p →
    ((n.primeFactors.erase 2).filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization 3 →
    (n.primeFactors.erase 2).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R3.H2 := by
  intro h1 h2 h3
  obtain ⟨K, hK⟩ := h3 h1
  refine ⟨K, fun n hn ha hrep hbal => ?_⟩
  exact hK n hn ha hrep hbal (h2 (n.primeFactors.erase 2) n.factorization)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R2
