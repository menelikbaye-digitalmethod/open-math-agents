import OMAReductions.R_oeis_a400171_R2

/-!
# Reduction oeis-a400171.R2.H1.R1: prime powers vs squarefree numbers with ≤ 3 primes

The parent classifies the sparse range of the primorial-log / arithmetic-derivative
criterion: integers that are prime powers or squarefree with at most three prime
factors. That family splits into the prime-power case (H1) and the squarefree
case with at most three prime factors (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_oeis_a400171_R2_H1_R1

open OMA.S_oeis_a400171

/-- The classification on prime powers. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    IsPrimePow k →
    k ∈ ({2, 10, 15} : Finset ℕ) ∧
      arithmeticDerivative k / primorialLog k = 1 ∧ Squarefree k

/-- The classification on squarefree integers with at most three prime factors. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k →
    Squarefree k → k.primeFactors.card ≤ 3 →
    k ∈ ({2, 10, 15} : Finset ℕ) ∧
      arithmeticDerivative k / primorialLog k = 1 ∧ Squarefree k

theorem main : H1 → H2 → OMA.R_oeis_a400171_R2.H1 := by
  intro hpp hsf k hk hcap hd h
  rcases h with hp | ⟨hs, hc⟩
  · exact hpp k hk hcap hd hp
  · exact hsf k hk hcap hd hs hc

end OMA.R_oeis_a400171_R2_H1_R1
