import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Varieties with few monomials and the n-conjecture

Source: https://mathoverflow.net/questions/190954
Credit: @journeyseeker29-dotcom

The question derives, from the n-conjecture, a bound `(2n - 5) m` on the degree of a projective
variety given by a polynomial with `n` monomials, and shows by an example that this bound is
sharp. The whole question rests on the n-conjecture, the generalisation of the abc conjecture
by Browkin and Brzeziński (J. Browkin, J. Brzeziński, *Some remarks on the abc-conjecture*,
Math. Comp. 62 (1994), 931-939), quoted in the question as: if `a₁ + ... + aₙ = 0`, no proper
subsum vanishes and the `aᵢ` are coprime, then the radical of `a₁ ⋯ aₙ` cannot be too small.
That conjecture, in its standard precise form, is stated here:

for every `n ≥ 3` and every `ε > 0` there is a constant `C` such that for all integers
`a₁, ..., aₙ` with `a₁ + ... + aₙ = 0`, `gcd(a₁, ..., aₙ) = 1` and no vanishing proper nonempty
subsum,
`max |aᵢ| ≤ C · rad(a₁ ⋯ aₙ) ^ (2n - 5 + ε)`.

Here `rad m` is the product of the distinct primes dividing `m`. Singleton subsums are proper
subsums, so all `aᵢ` are nonzero. For `n = 3` this is the abc conjecture.
-/

namespace OMA.S_mo_190954

/-- The radical of a natural number: the product of its distinct prime factors. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

/-- The n-conjecture of Browkin and Brzeziński. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a : Fin n → ℤ,
      ∑ i, a i = 0 →
      Finset.univ.gcd a = 1 →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, a i ≠ 0) →
      ∀ i, (|a i| : ℝ) ≤
        C * (rad (∏ j, a j).natAbs : ℝ) ^ ((2 * (n : ℝ) - 5) + ε) := by
  sorry

end OMA.S_mo_190954
