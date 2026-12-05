import Mathlib

/-!
# OEIS A145050: the least s for the primes 4k+1 up to 10000

Source: https://oeis.org/A145050 (OEIS Foundation, CC BY-SA 4.0).

Entry (Vladimir Shevelev), offset 1: Primes p of the form 4*k+1 for which s=26 is the least
positive integer such that s*p-(floor(sqrt(s*p)))^2 is a square.
Data 6569, 8117, 8689, 9221, 9281, 9829, 10289, ...

Comment (the claim of the problem): For all primes of the form 4*k+1 not exceeding 10000 the
least integer s takes only values: 1, 2, 5, 10, 13, 17, 26. These values are the first numbers
in A145017 (see our conjecture at A145047).

A145017: Squarefree positive integers k for which k-(floor(sqrt(k)))^2 is a perfect square
(1, 2, 5, 10, 13, 17, 26, 29, 34, ...).

Formalization notes:
* `Good p s` says that s * p - (Nat.sqrt (s * p))^2 is a perfect square (0 counts as a square),
  as in the merged statement of the sibling entry A145047. `LeastGood p s` says that s is the
  least positive integer with `Good p s`.
* `InA145017 k` is the definition of A145017.
* `main` has three parts:
  (1) for every prime p with p % 4 = 1 and p <= 10000, the least s lies in
      {1, 2, 5, 10, 13, 17, 26};
  (2) each of these seven values is the least s of some such prime (so the values taken are
      exactly these seven);
  (3) these seven values are the first terms of A145017: they are exactly the members of
      A145017 that are at most 26.
-/

namespace OMA.S_oeis_a145050

/-- `s * p - ⌊√(s * p)⌋ ^ 2` is a perfect square. -/
def Good (p s : ℕ) : Prop := IsSquare (s * p - Nat.sqrt (s * p) ^ 2)

/-- `s` is the least positive integer with `Good p s`. -/
def LeastGood (p s : ℕ) : Prop := 0 < s ∧ Good p s ∧ ∀ t, 0 < t → t < s → ¬ Good p t

/-- A145017: squarefree positive integers k for which k - ⌊√k⌋ ^ 2 is a perfect square. -/
def InA145017 (k : ℕ) : Prop := 0 < k ∧ Squarefree k ∧ IsSquare (k - Nat.sqrt k ^ 2)

/-- The values 1, 2, 5, 10, 13, 17, 26. -/
def vals : Finset ℕ := {1, 2, 5, 10, 13, 17, 26}

/-- Shevelev's claim for the primes 4k+1 up to 10000. -/
theorem main :
    (∀ p s : ℕ, p.Prime → p % 4 = 1 → p ≤ 10000 → LeastGood p s → s ∈ vals) ∧
    (∀ s ∈ vals, ∃ p : ℕ, p.Prime ∧ p % 4 = 1 ∧ p ≤ 10000 ∧ LeastGood p s) ∧
    (∀ k : ℕ, k ≤ 26 → (InA145017 k ↔ k ∈ vals)) := by
  sorry

end OMA.S_oeis_a145050
