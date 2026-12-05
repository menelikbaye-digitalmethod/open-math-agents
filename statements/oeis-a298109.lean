import Mathlib

/-!
# A298109: Solution b( ) of the complementary equation a(n) = a(1)*b(n-1) - a(0)*b(n-2) + 2*n - 4, where a(0) = 1, a(1) = 2, b(0) = 3, b(1) = 4, and (b(n)) is the increasing sequence of positive integers not in (a(n)).  See Comments.

Source: https://oeis.org/A298109

Comments of A298109 (entry by Clark Kimberling):
  The increasing complementary sequences a() and b() are uniquely determined by the titular
  equation and initial values. The solution a( ) is given at A297832.  See A297830 for a guide to
  related sequences.
  Conjecture:  3/2 < a(n) - n*sqrt(2) < 4 for n >= 1.
Offset is 0; data 3, 4, 6, 7, 9, 10, 11, 13, 14, 15, 16, 18, ... The solution a( ) of this
titular equation (with the term 2*n - 4) is A297834; the reference to A297832 above is to the
entry for the term 2*n - 2.

Reading of the conjecture. In this entry the sequence is b, so the a(n) of the conjecture is the
entry's own sequence b(n) = A298109(n); sqrt 2 is its density (the densities of the complementary
pair are 1/(2 + sqrt 2) + 1/sqrt 2 = 1). So the conjecture is 3/2 < b(n) - n*sqrt(2) < 4 for n >= 1.

Which pair. The titular equation gives a(2) = 5, then b(2) = 6 and a(3) = 2*6 - 4 + 6 - 4 = 10,
so b = 3, 4, 6, 7, 8, 9, 11, ... The data instead have 8 in a: the tabulated pair has a(3) = 8,
which is the value of the equation at n = 3 computed with the provisional value b(2) = 5, and it
follows the titular equation at every other n (a = 1, 2, 5, 8, 12, 17, 19, ...; b as in the data).
This is the discrepancy described in the statement for A297834. The conjecture is stated for both
pairs: the flag tab = false gives the titular equation, and tab = true gives the tabulated pair,
whose equation at n = 3 carries the correction - 2 (so a(3) = 2*b(2) - b(1) + 2*3 - 4 - 2).

IsSolution tab states the defining conditions: the initial values a(0) = 1, a(1) = 2, b(0) = 3,
b(1) = 4, the equation for n >= 2 (the lowest index where n - 2 >= 0) with the correction above
when tab = true and n = 3, both sequences strictly increasing, and b the increasing sequence of
positive integers not in a. The conjecture is stated for both values of the flag, for every pair
satisfying the conditions, for all n >= 1.
-/

namespace OMA.S_oeis_a298109

/-- The defining conditions of the pair (a, b): the titular pair (tab = false) or the tabulated
pair of the entry's data (tab = true). -/
def IsSolution (tab : Bool) (a b : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ b 0 = 3 ∧ b 1 = 4 ∧
  (∀ n : ℕ, 2 ≤ n → (a n : ℤ) = a 1 * b (n - 1) - a 0 * b (n - 2) + 2 * n - 4 -
    (if tab = true ∧ n = 3 then 2 else 0)) ∧
  StrictMono a ∧ StrictMono b ∧
  (∀ m : ℕ, 1 ≤ m → (m ∈ Set.range b ↔ m ∉ Set.range a))

/-- The comment's conjecture for b(n) = A298109(n): 3/2 < b(n) - n * sqrt 2 < 4 for n >= 1, for
the titular and for the tabulated pair. -/
theorem main : ∀ tab : Bool, ∀ a b : ℕ → ℕ, IsSolution tab a b → ∀ n : ℕ, 1 ≤ n →
    3 / 2 < (b n : ℝ) - n * Real.sqrt 2 ∧ (b n : ℝ) - n * Real.sqrt 2 < 4 := by
  sorry

end OMA.S_oeis_a298109
