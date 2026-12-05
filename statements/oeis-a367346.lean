import Mathlib

/-!
# A367346: Numbers k such that there is more than one possible solution for A367338(k)

Source: https://oeis.org/A367346

Conjecture (from the entry, Michael S. Branicky, Nov 16 2023): "The sequence begins with the
four exceptional terms 14, 33, 52, 71. It also includes all numbers with decimal expansions of
the form d 9^i d (9-d), where juxtaposition is concatenation, ^ denotes repeated concatenation
of digits, 1 <= d <= 8, and i >= 0, with associated next terms in the commas sequence being
either d 9^(i+2) or (d+1) 0^(i+2). It is conjectured that there are no other terms."
The entry adds (Nov 21 2023): "The conjecture is true; see link."

Formalization notes.
* A367338(n) is the comma-successor of n. Following A367338, a comma-child of n is any number
  m with m - n = 10*x + y, where x is the least significant digit of n and y is the most
  significant digit of m; the possible solutions for A367338(k) are the comma-children of k.
  `IsCommaChild k m` is `m = k + 10 * (k % 10) + lead m`, with `lead m` the most significant
  decimal digit (the last entry of `Nat.digits 10 m`, which lists digits from the least
  significant one).
* "More than one possible solution" is the existence of two distinct comma-children.
* The terms are positive (offset 1). `InFamily k` is the conjectured list of terms: the four
  exceptional terms, or a number whose decimal expansion is d 9^i d (9-d) with 1 <= d <= 8 and
  i >= 0; written least significant digit first, that digit list is
  `[9 - d, d] ++ List.replicate i 9 ++ [d]`.
* The statement is that, for positive k, k is a term exactly when it is in that list
  (the listed numbers are terms, and there are no other terms).
-/

namespace OMA.S_oeis_a367346

/-- The most significant decimal digit of `m` (0 for `m = 0`). -/
def lead (m : ℕ) : ℕ := (Nat.digits 10 m).getLastD 0

/-- `m` is a comma-child of `k`: `m - k = 10 * (last digit of k) + (first digit of m)`. -/
def IsCommaChild (k m : ℕ) : Prop := m = k + 10 * (k % 10) + lead m

/-- The conjectured terms: 14, 33, 52, 71 and the numbers d 9^i d (9-d), 1 <= d <= 8. -/
def InFamily (k : ℕ) : Prop :=
  k = 14 ∨ k = 33 ∨ k = 52 ∨ k = 71 ∨
    ∃ d i : ℕ, 1 ≤ d ∧ d ≤ 8 ∧ Nat.digits 10 k = [9 - d, d] ++ List.replicate i 9 ++ [d]

theorem main : ∀ k : ℕ, 0 < k →
    ((∃ m₁ m₂ : ℕ, m₁ ≠ m₂ ∧ IsCommaChild k m₁ ∧ IsCommaChild k m₂) ↔ InFamily k) := by
  sorry

end OMA.S_oeis_a367346
