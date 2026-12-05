import Mathlib

/-!
# A298108: Solution b( ) of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 3, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, and (b(n)) is the increasing sequence of positive integers not in (a(n)).  See Comments.

Source: https://oeis.org/A298108

Comments of A298108 (entry by Clark Kimberling):
  The increasing complementary sequences a() and b() are uniquely determined by the titular
  equation and initial values. The solution a( ) is given at A297832.  See A297830 for a guide to
  related sequences.
  Conjecture:  3/2 < a(n) - n*sqrt(2) < 4 for n >= 1.
Offset is 0; data 3, 4, 5, 7, 8, 10, 11, 12, 13, 15, ... The solution a( ) of this titular
equation (with the term 2*n - 3) is in fact A297833, data 1, 2, 6, 9, 14, 16, 21, 23, ...; the
reference to A297832 above is to the entry for the term 2*n - 2. The data above are those of the
titular equation.

Reading of the conjecture. In this entry the sequence is b, so the a(n) of the conjecture is the
entry's own sequence b(n) = A298108(n); sqrt 2 is its density (the densities of the complementary
pair are 1/(2 + sqrt 2) + 1/sqrt 2 = 1). So the conjecture is stated as
3/2 < b(n) - n*sqrt(2) < 4 for n >= 1.

IsSolution states the defining conditions: the initial values a(0) = 1, a(1) = 2, b(0) = 3,
b(1) = 4, the equation for n >= 2 (the lowest index where n - 2 >= 0), both sequences strictly
increasing, and b the increasing sequence of positive integers not in a. The conjecture is stated
for every pair satisfying them, for all n >= 1.
-/

namespace OMA.S_oeis_a298108

/-- The defining conditions of the pair (a, b) = (A297833, A298108). -/
def IsSolution (a b : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧ b 1 = 4 ∧
  (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a 1 * b (n - 1) - a 0 * b (n - 2) + 2 * n - 3) ∧
  StrictMono a ∧ StrictMono b ∧
  (∀ m : ℕ, 1 ≤ m → (m ∈ Set.range b ↔ m ∉ Set.range a))

/-- The comment's conjecture for b(n) = A298108(n): 3/2 < b(n) - n * sqrt 2 < 4 for n >= 1. -/
theorem main : ∀ a b : ℕ → ℕ, IsSolution a b → ∀ n : ℕ, 1 ≤ n →
    3 / 2 < (b n : ℝ) - n * Real.sqrt 2 ∧ (b n : ℝ) - n * Real.sqrt 2 < 4 := by
  sorry

end OMA.S_oeis_a298108
