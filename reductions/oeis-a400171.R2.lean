import OMAStatements.S_oeis_a400171
import Mathlib.Algebra.IsPrimePow

namespace OMA.R_oeis_a400171_R2

open OMA.S_oeis_a400171

/-- In the sparse range, the divisibility and exponent hypotheses force one of
three explicit squarefree numbers and quotient one. -/
def H1 : Prop := ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k → (IsPrimePow k ∨ (Squarefree k ∧ k.primeFactors.card ≤ 3)) →
    k ∈ ({2, 10, 15} : Finset ℕ) ∧
      arithmeticDerivative k / primorialLog k = 1 ∧ Squarefree k

/-- The original equivalence for the remaining prime supports. -/
def H2 : Prop := ∀ k : ℕ, 1 < k →
    (∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k) →
    primorialLog k ∣ arithmeticDerivative k → ¬ (IsPrimePow k ∨ (Squarefree k ∧ k.primeFactors.card ≤ 3)) →
    (arithmeticDerivative k / primorialLog k = 1 ↔ Squarefree k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400171.main := by
  intro sparse remaining k hk hcap hd
  by_cases h : (IsPrimePow k ∨ (Squarefree k ∧ k.primeFactors.card ≤ 3))
  · obtain ⟨_, hq, hs⟩ := sparse k hk hcap hd h
    exact ⟨fun _ => hs, fun _ => hq⟩
  · exact remaining k hk hcap hd h

end OMA.R_oeis_a400171_R2
