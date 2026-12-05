import OMAReductions.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1

-- Reduction PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2.R1 of step PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Pointwise Admissibility and Individual Coprimality Normalization (`PrimeTuplesConjecture`)

Replaces product admissibility `¬ p ∣ ∏ i, (a i * n + b i)` by pointwise non-divisibility
`∀ i, ¬ p ∣ (a i * n + b i)`, extracts individual form coprimality
`∀ i, Nat.Coprime (a i : ℕ) (b i)`, witnesses non-degeneracy as
`∃ i j, a i ≠ a j ∨ b i ≠ b j`, and unpacks `Set.Infinite` into explicit unboundedness
`∀ N, ∃ n, N < n ∧ ∀ i, (a i * n + b i).Prime`.
-/

namespace OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i)) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i)) →
    (∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i : Fin k, ((a i : ℕ) * n + b i).Prime) →
  (∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ p : ℕ, p.Prime → ∃ n, ¬ p ∣ ∏ i, (a i * n + b i)) →
    ¬ (∀ i j, a i = a j ∧ b i = b j) →
    Set.Infinite {n : ℕ | ∀ i : Fin k, (a i * n + b i).Prime})

def H2 : Prop :=
  ∀ {k : ℕ}, 2 ≤ k → ∀ (a : Fin k → ℕ+) (b : Fin k → ℕ),
    (∀ i : Fin k, Nat.Coprime (a i : ℕ) (b i)) →
    (∀ p : ℕ, p.Prime → ∃ n : ℕ, ∀ i : Fin k, ¬ p ∣ ((a i : ℕ) * n + b i)) →
    (∃ i j : Fin k, a i ≠ a j ∨ b i ≠ b j) →
    ∀ N : ℕ, ∃ n : ℕ, N < n ∧ ∀ i : Fin k, ((a i : ℕ) * n + b i).Prime

theorem main : H1 → H2 → OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_PrimeTuplesConjecture_prime_tuples_conjecture_R1_H2_R1
