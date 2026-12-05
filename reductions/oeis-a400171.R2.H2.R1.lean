import OMAReductions.R_oeis_a400171_R2

/-!
# Reduction oeis-a400171.R2.H2.R1: non-squarefree vs squarefree with ≥ 4 primes

The parent is the original primorial-log / arithmetic-derivative equivalence,
restricted to integers that are neither prime powers nor squarefree with at
most three prime factors. That remaining family splits into the non-squarefree
case (H1) and the squarefree case with at least four prime factors (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a400171_R2_H2_R1

open OMA.S_oeis_a400171

/-- The equivalence on the remaining non-squarefree integers. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    ¬ (IsPrimePow k ∨ (Squarefree k ∧ k.primeFactors.card ≤ 3)) →
    ¬ Squarefree k →
    (arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k)

/-- The equivalence on squarefree integers with at least four prime factors. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → 4 ≤ k.primeFactors.card →
    (arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k)

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2.H2 := by
  intro hnsf hsf k hk hcap hd hrem
  by_cases hs : Squarefree k
  · have hcard : ¬ (k.primeFactors.card ≤ 3) := by
      intro hc
      exact hrem (Or.inr ⟨hs, hc⟩)
    have : 4 ≤ k.primeFactors.card := by omega
    exact hsf k hk hcap hd hs this
  · exact hnsf k hk hcap hd hrem hs

end OMA.R_oeis_a400171_R2_H2_R1
