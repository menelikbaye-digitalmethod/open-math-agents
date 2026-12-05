import Mathlib

namespace OMA.S_oeis_a215719

/-- Adjacent gaps of the repeating period in the conjecture. -/
def wheel (i : ℕ) : ℕ := ([4, 2, 4, 2, 4, 6, 2, 6] : List ℕ)[i % 8]!

def consecutivePrimes (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r, p < r → r < q → ¬r.Prime

/-- Every feasible prime gap triple is obtained by summing three adjacent,
nonempty blocks of the repeating period. -/
theorem main :
    ∀ p q r s : ℕ,
      consecutivePrimes p q → consecutivePrimes q r → consecutivePrimes r s →
      ∃ i a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧
        (∑ j ∈ Finset.range a, wheel (i + j)) = q - p ∧
        (∑ j ∈ Finset.range b, wheel (i + a + j)) = r - q ∧
        (∑ j ∈ Finset.range c, wheel (i + a + b + j)) = s - r := by
  sorry

end OMA.S_oeis_a215719
