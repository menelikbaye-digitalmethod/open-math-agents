import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Set.Function
import Mathlib.Order.Bounds.Basic

/-!
# A361133: A greedy permutation from differences between prime divisor sets

Source: https://oeis.org/A361133 (David James Sycamore)
Credit: @Alienchisel

Start with 1, 2, and 3. Consider the primes dividing exactly one of the
first and third of the last three terms. If there is such a prime, the
next term is the least unused positive multiple of the greatest one.
Otherwise it is the least unused positive integer sharing a factor
greater than 1 with the middle term. The conjecture says the sequence
is a permutation of the positive integers with its primes in increasing order.
-/

namespace OMA.S_oeis_a361133

/-- A prime dividing exactly one of the two numbers. -/
def InPrimeDifference (h j p : ℕ) : Prop :=
  p.Prime ∧ ((p ∣ h ∧ ¬ (p ∣ j)) ∨ (p ∣ j ∧ ¬ (p ∣ h)))

def AllowedByDivisibility (h i j v : ℕ) : Prop :=
  (∃ p : ℕ, IsGreatest {q : ℕ | InPrimeDifference h j q} p ∧ p ∣ v) ∨
    ((∀ p : ℕ, ¬ InPrimeDifference h j p) ∧ 1 < Nat.gcd v i)

theorem main :
    ∃ a : ℕ → ℕ, a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 3 ∧
      (∀ n : ℕ, IsLeast {v : ℕ | 0 < v ∧ (∀ k < n + 3, a k ≠ v) ∧
        AllowedByDivisibility (a n) (a (n + 1)) (a (n + 2)) v} (a (n + 3))) ∧
      Set.BijOn a Set.univ (Set.Ioi 0) ∧
      ∀ i j : ℕ, i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a361133
