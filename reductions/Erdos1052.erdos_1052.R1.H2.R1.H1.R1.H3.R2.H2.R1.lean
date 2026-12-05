import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2

/-!
# Mod-4 Shift Parity, Mod-12 Shift Divisibility, and 2-Adic Seed Order Lock (`R1`)

Reduces `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2` by isolating three proved arithmetic invariants (`H1`, `H2`, `H3`) and equipping the target bound (`H4`) with all three on `n.primeFactors`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

open scoped Classical
open scoped BigOperators

/-- Structural arithmetic invariant `H1`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p →
    1 ≤ (1 + p).factorization 2 ∧
      (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧
      (p % 4 = 1 → (1 + p).factorization 2 = 1)

/-- Structural arithmetic invariant `H2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p →
    (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
      ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧
      ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)

/-- Structural arithmetic invariant `H3`. -/
def H3 : Prop :=
  ∀ a r : ℕ, 1 ≤ a → r.Prime → 3 ≤ r → r ∣ 2 ^ a + 1 →
    2 ^ (a.factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7

/-- Target `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2` equipped with `H1`, `H2`, and `H3`. -/
def H4 : Prop :=
  ∀ K p : ℕ, p.Prime → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p ∈ n.primeFactors, 3 ≤ p → 1 ≤ (1 + p).factorization 2 ∧
      (p % 4 = 3 → 2 ≤ (1 + p).factorization 2) ∧ (p % 4 = 1 → (1 + p).factorization 2 = 1)) →
    (∀ p ∈ n.primeFactors, 5 ≤ p → (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧
      ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧ ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)) →
    (∀ r ∈ n.primeFactors, 1 ≤ n.factorization 2 → 3 ≤ r → r ∣ 2 ^ n.factorization 2 + 1 →
      2 ^ ((n.factorization 2).factorization 2 + 1) ∣ r - 1 ∧ r % 8 ≠ 7) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    S.card ≤ K → p ∈ S → (∀ r ∈ S, p ≤ r) → n.factorization p ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2.H2 := by
  intro h1 h2 h3 h4 K p hp_2
  obtain ⟨A, hA⟩ := h4 K p hp_2
  exact ⟨A, fun n hn => hA n hn
    (fun p hp hp3 => h1 p (Nat.prime_of_mem_primeFactors hp) hp3)
    (fun p hp hp5 => h2 p (Nat.prime_of_mem_primeFactors hp) hp5)
    (fun r hr ha hr3 hrd => h3 (n.factorization 2) r ha (Nat.prime_of_mem_primeFactors hr) hr3 hrd)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1
