import Mathlib

/-!
# Simplest form for a sum of binomial expressions

Source: https://mathoverflow.net/questions/187854
Credit: @flash631

Phylliida asks for a shortest sum and asks whether one can compute it. This
statement treats the primary version with unscaled shifts. A list keeps repeated
terms, and the empty list represents zero. Both variables range above or at
every shift in both lists. The optional scaled variant is not included, and no
running-time bound is claimed.
-/

namespace OMA.S_mo_187854

/-- The sum represented by a list of pairs of nonnegative shifts. -/
def binomialSum (shifts : List (ℕ × ℕ)) (s r : ℕ) : ℕ :=
  (shifts.map fun p => Nat.choose (s - p.1) (r - p.2)).sum

/-- Both arguments bound both coordinates of each shift in the list. -/
def boundsShifts (shifts : List (ℕ × ℕ)) (s r : ℕ) : Prop :=
  ∀ p ∈ shifts, p.1 ≤ s ∧ p.2 ≤ s ∧ p.1 ≤ r ∧ p.2 ≤ r

/-- Equality on the common domain specified by both lists of shifts. -/
def equivalent (xs ys : List (ℕ × ℕ)) : Prop :=
  ∀ s r, boundsShifts xs s r → boundsShifts ys s r →
    binomialSum xs s r = binomialSum ys s r

/-- A single computable algorithm returns a minimum-length equivalent list. -/
theorem main :
    ∃ f : List (ℕ × ℕ) → List (ℕ × ℕ), Computable f ∧
      ∀ xs, equivalent xs (f xs) ∧
        ∀ ys, equivalent xs ys → (f xs).length ≤ ys.length := by
  sorry

end OMA.S_mo_187854