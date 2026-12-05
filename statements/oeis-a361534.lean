import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Function
import Mathlib.Order.Bounds.Basic

/-!
# A361534: A greedy permutation with prime terms in increasing order

Source: https://oeis.org/A361534 (David James Sycamore)
Credit: @Alienchisel

Start with 1, 2, and 3. Among primes dividing at least one of the last
three terms, choose a prime dividing the fewest of them, breaking ties
in favor of the greatest prime. The next term is its least unused
positive multiple. The conjecture says every positive integer occurs
exactly once and the prime terms occur in increasing order.
-/

namespace OMA.S_oeis_a361534

/-- How many of the last three terms p divides. -/
def divisibilityCount (x y z p : ℕ) : ℕ :=
  (if p ∣ x then 1 else 0) + (if p ∣ y then 1 else 0) + (if p ∣ z then 1 else 0)

def IsChosenPrime (x y z p : ℕ) : Prop :=
  p.Prime ∧ 0 < divisibilityCount x y z p ∧
    ∀ q : ℕ, q.Prime → 0 < divisibilityCount x y z q →
      divisibilityCount x y z p < divisibilityCount x y z q ∨
        (divisibilityCount x y z p = divisibilityCount x y z q ∧ q ≤ p)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      (∀ n : ℕ, ∃ p : ℕ, IsChosenPrime (a n) (a (n + 1)) (a (n + 2)) p ∧
        IsLeast {v : ℕ | 0 < v ∧ p ∣ v ∧ ∀ j < n + 3, a j ≠ v} (a (n + 3))) ∧
      Set.BijOn a Set.univ (Set.Ioi 0) ∧
      ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a361534
