import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3

/-!
# Self-Coprimality, Mod-3 Dichotomy, and 3-Adic Class Cardinality Cap (`R3`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H3` by isolating three structural arithmetic invariants of unitary perfect numbers `n`:
1. `H1`: Self-coprimality `Nat.Coprime (1 + p ^ e) (p ^ e)` for all unitary prime-power factors.
2. `H2`: Exact mod-3 divisibility dichotomy on `1 + p ^ e`.
3. `H3`: 3-adic valuation lower bound on the number of primes with `p % 3 = 2` and odd exponent.
4. `H4`: Target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H3` equipped with all three invariants instantiated on `n`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R3

open scoped Classical

/-- Self-coprimality of unitary prime-power factors `1 + p ^ e` and `p ^ e`. -/
def H1 : Prop :=
  ∀ p e : ℕ, Nat.Coprime (1 + p ^ e) (p ^ e)

/-- Exact mod-3 divisibility dichotomy for `1 + p ^ e`. -/
def H2 : Prop :=
  ∀ p e : ℕ,
    (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧
    ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

/-- Cardinality cap on primes with `p % 3 = 2` and odd exponent via 3-adic valuation. -/
def H3 : Prop :=
  ∀ (P : Finset ℕ) (e : ℕ → ℕ),
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤
      (∏ p ∈ P, (1 + p ^ e p)).factorization 3

/-- Target `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R3.H3` equipped with self-coprimality, mod-3 dichotomy, and 3-adic class cap. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors, Nat.Coprime (1 + p ^ n.factorization p) (p ^ n.factorization p)) →
    (∀ p ∈ n.primeFactors,
      (p % 3 = 2 ∧ Odd (n.factorization p) → 3 ∣ 1 + p ^ n.factorization p) ∧
      ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even (n.factorization p))) → ¬ 3 ∣ 1 + p ^ n.factorization p)) →
    (n.primeFactors.filter (fun p => p % 3 = 2 ∧ Odd (n.factorization p))).card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 3 → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ∉ S → p % 3 = 1) →
    let P := (n.primeFactors.erase 2) \ S
    (P.filter (fun p => ¬ p ∣ 2 ^ padicValNat 2 n + 1 ∧
      (∀ z ∈ S, ¬ p ∣ 1 + z ^ n.factorization z) ∧
      ∃ r ∈ P, p < r ∧ p ∣ 1 + r ∧ ∀ r' ∈ P.erase r, ¬ p ∣ 1 + r')).card ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro h1 h2 h3 h4
  obtain ⟨A, hA⟩ := h4
  refine ⟨A, fun n hn =>
    hA n hn
      (fun p _ => h1 p (n.factorization p))
      (fun p _ => h2 p (n.factorization p))
      (h3 n.primeFactors (fun p => n.factorization p))⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R3_H3_R3
