import Mathlib

/-!
# A298003: Solution b( ) of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, and (b(n)) is the increasing sequence of positive integers not in (a(n)).  See Comments.

Source: https://oeis.org/A298003

Comments of A298003 (entry by Clark Kimberling):
  The increasing complementary sequences a() and b() are uniquely determined by the titular
  equation and initial values. The solution a( ) is given at A297830, which includes a guide to
  related sequences.
  Conjecture:  3/5 < a(n) - n*sqrt(2)*n < 3 for n >= 1.
Offset is 0; data 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, ... (the sequence a(n) itself is A297830).

Reading of the conjecture. In this entry the sequence is b, so the a(n) of the conjecture is the
entry's own sequence b(n) = A298003(n). The term n*sqrt(2)*n is a typo for sqrt(2)*n: the
densities of the complementary pair are 1/(2 + sqrt 2) + 1/sqrt 2 = 1, so b(n) - sqrt(2)*n stays
bounded (its values on the data lie between 0.62 and 2.59), while b(n) - sqrt(2)*n^2 tends to minus
infinity and could not exceed 3/5. The sister entries A298004 and A298005 state the same bound as
a(n) - n*L with L the density of b. So the conjecture is stated as 3/5 < b(n) - sqrt(2)*n < 3 for
n >= 1.

IsSolution states the defining conditions exactly as in the statement for A297830: the initial
values a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, the equation for n >= 2 (the lowest index where
n - 2 >= 0), both sequences strictly increasing, and b the increasing sequence of positive integers
not in a. The conjecture is stated for every pair satisfying them, for all n >= 1.
-/

namespace OMA.S_oeis_a298003

/-- The defining conditions of the pair (a, b) = (A297830, A298003). -/
def IsSolution (a b : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧ b 1 = 4 ∧
  (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a 1 * b (n - 1) - a 0 * b (n - 2) + 2 * n) ∧
  StrictMono a ∧ StrictMono b ∧
  (∀ m : ℕ, 1 ≤ m → (m ∈ Set.range b ↔ m ∉ Set.range a))

/-- The comment's conjecture for b(n) = A298003(n): 3/5 < b(n) - sqrt(2) * n < 3 for n >= 1. -/
theorem main : ∀ a b : ℕ → ℕ, IsSolution a b → ∀ n : ℕ, 1 ≤ n →
    3 / 5 < (b n : ℝ) - Real.sqrt 2 * n ∧ (b n : ℝ) - Real.sqrt 2 * n < 3 := by
  sorry

end OMA.S_oeis_a298003
