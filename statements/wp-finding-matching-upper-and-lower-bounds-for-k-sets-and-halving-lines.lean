import Mathlib

/-!
# All halving chords of an even-sized parabolic point set

Source: https://en.wikipedia.org/wiki/K-set_(geometry)
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

For the points (k,k squared) at the first 2n integer abscissae,
we count the points strictly on each side of every chord.
The halving chords are exactly the pairs with index difference n.
This gives an explicit configuration for the halving-line problem.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines

def orient (i j k : ℕ) : ℤ :=
  ((j : ℤ)-i)*((k : ℤ)^2-(i : ℤ)^2) -
    ((j : ℤ)^2-(i : ℤ)^2)*((k : ℤ)-i)

def below (n i j : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter fun k => orient i j k < 0

def above (n i j : ℕ) : Finset ℕ :=
  (Finset.range (2*n)).filter fun k => 0 < orient i j k

theorem main : ∀ (n i j : ℕ), i < j → j < 2*n →
    (below n i j).card = j-i-1 ∧
    (above n i j).card = i+(2*n-(j+1)) ∧
    ((below n i j).card = (above n i j).card ↔ j = i+n) := by
  sorry

end OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines
