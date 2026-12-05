import Mathlib

/-!
# A298111: Solution b( ) of the complementary equation a(n) = a(1)*b(n) - a(0)*b(n-1) + 2*n, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, b(2) = 5, and (b(n)) is the increasing sequence of positive integers not in (a(n)).  See Comments.

Source: https://oeis.org/A298111

Comments of A298111 (entry by Clark Kimberling):
  The increasing complementary sequences a() and b() are uniquely determined by the titular
  equation and initial values. The solution a( ) is given at A298000.  See A297830 for a guide to
  related sequences.
  Conjecture:  1/5 < a(n) - n*sqrt(2) < 3 for n >= 1.
Offset is 0; data 3, 4, 5, 6, 7, 8, 9, 11, 12, 14, ... (the sequence a(n) itself is A298000).

Reading of the conjecture. In this entry the sequence is b, so the a(n) of the conjecture is the
entry's own sequence b(n) = A298111(n); sqrt 2 is its density (the densities of the complementary
pair are 1/(2 + sqrt 2) + 1/sqrt 2 = 1). So the conjecture is stated as
1/5 < b(n) - n*sqrt(2) < 3 for n >= 1.

IsSolution states the defining conditions: the initial values a(0) = 1, a(1) = 2, b(0) = 3,
b(1) = 4, b(2) = 5, the equation for n >= 2 (for n = 1 it would give a(1) = 7), both sequences
strictly increasing, and b the increasing sequence of positive integers not in a. The conjecture
is stated for every pair satisfying them, for all n >= 1.
-/

namespace OMA.S_oeis_a298111

/-- The defining conditions of the pair (a, b) = (A298000, A298111). -/
def IsSolution (a b : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧ b 1 = 4 ∧ b 2 = 5 ∧
  (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a 1 * b n - a 0 * b (n - 1) + 2 * n) ∧
  StrictMono a ∧ StrictMono b ∧
  (∀ m : ℕ, 1 ≤ m → (m ∈ Set.range b ↔ m ∉ Set.range a))

/-- The comment's conjecture for b(n) = A298111(n): 1/5 < b(n) - n * sqrt 2 < 3 for n >= 1. -/
theorem main : ∀ a b : ℕ → ℕ, IsSolution a b → ∀ n : ℕ, 1 ≤ n →
    1 / 5 < (b n : ℝ) - n * Real.sqrt 2 ∧ (b n : ℝ) - n * Real.sqrt 2 < 3 := by
  sorry

end OMA.S_oeis_a298111
