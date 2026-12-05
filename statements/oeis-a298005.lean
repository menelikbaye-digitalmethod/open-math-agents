import Mathlib

/-!
# A298005: Solution b( ) of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 4*n, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, and (b(n)) is the increasing sequence of positive integers not in (a(n)).  See Comments.

Source: https://oeis.org/A298005

Comments of A298005 (entry by Clark Kimberling):
  The increasing complementary sequences a() and b() are uniquely determined by the titular
  equation and initial values. The solution a( ) is given at A297837.  See A297830 for a guide to
  related sequences.
  Conjecture: 7/10 < a(n) - n*L < 3 for n >= 1, where L = -1 + sqrt(5).
Offset is 0; data 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, ... (the sequence a(n) itself is A297837).

Reading of the conjecture. In this entry the sequence is b, so the a(n) of the conjecture is the
entry's own sequence b(n) = A298005(n), and L = -1 + sqrt 5 is its density (the densities of the
complementary pair are 1/(3 + sqrt 5) + 1/(-1 + sqrt 5) = 1). So the conjecture is stated as
7/10 < b(n) - n*L < 3 for n >= 1.

IsSolution states the defining conditions: the initial values a(0) = 1, a(1) = 2, b(0) = 3,
b(1) = 4, the equation for n >= 2 (the lowest index where n - 2 >= 0), both sequences strictly
increasing, and b the increasing sequence of positive integers not in a. The conjecture is stated
for every pair satisfying them, for all n >= 1.
-/

namespace OMA.S_oeis_a298005

/-- The defining conditions of the pair (a, b) = (A297837, A298005). -/
def IsSolution (a b : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧ b 1 = 4 ∧
  (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a 1 * b (n - 1) - a 0 * b (n - 2) + 4 * n) ∧
  StrictMono a ∧ StrictMono b ∧
  (∀ m : ℕ, 1 ≤ m → (m ∈ Set.range b ↔ m ∉ Set.range a))

/-- The comment's conjecture for b(n) = A298005(n): 7/10 < b(n) - n * L < 3 for n >= 1, where
L = -1 + sqrt 5. -/
theorem main : ∀ a b : ℕ → ℕ, IsSolution a b → ∀ n : ℕ, 1 ≤ n →
    7 / 10 < (b n : ℝ) - n * (-1 + Real.sqrt 5) ∧ (b n : ℝ) - n * (-1 + Real.sqrt 5) < 3 := by
  sorry

end OMA.S_oeis_a298005
