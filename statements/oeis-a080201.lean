import Mathlib

/-!
# OEIS A080201: Conjectured missing differences in a greedy sequence

Source: https://oeis.org/A080201

The underlying sequence A051788 begins with 1 and 3. Each later term
is chosen to preserve uniqueness of all positive pairwise differences.
The conjecture concerns absence of the values listed in A080201.
-/

namespace OMA.S_oeis_a080201

def HasDistinctDifferencesThrough (a : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ i j k l : ℕ, i < j → j ≤ n → k < l → l ≤ n →
    a j - a i = a l - a k → i = k ∧ j = l

def IsVariant (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 3 ∧
    ∀ n : ℕ, 2 ≤ n →
      IsLeast {x | a (n - 1) < x ∧ HasDistinctDifferencesThrough (Function.update a n x) n}
        (a n)

def conjecturedMissing : Finset ℕ :=
  {49, 50, 71, 72, 76, 82, 90, 93, 95, 96, 119, 128, 139, 143, 152, 162, 172, 173,
    180, 182, 185, 188}

theorem main :
    ∃ a : ℕ → ℕ, IsVariant a ∧
      ∀ i j : ℕ, i < j → a j - a i ∉ conjecturedMissing := by
  sorry

end OMA.S_oeis_a080201
