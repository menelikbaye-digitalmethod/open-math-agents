import Mathlib

/-!
# OEIS A389927: Termination of greedy prime digit edits

Source: https://oeis.org/A389927

From a positive starting value, repeatedly take the least unused prime
obtained by inserting or deleting one decimal digit at any position.
When a digit edit yields leading zeros, evaluate the edited digits as
an integer, as in the source program. The conjecture is that no trajectory
continues indefinitely.
-/

namespace OMA.S_oeis_a389927

def OneDigitEdit (n m : ℕ) : Prop :=
  ∃ before after : List ℕ, ∃ d : ℕ, d < 10 ∧
    ((Nat.digits 10 n = before ++ after ∧
        Nat.ofDigits 10 (before ++ (d :: after)) = m) ∨
      (Nat.digits 10 n = before ++ (d :: after) ∧
        Nat.ofDigits 10 (before ++ after) = m))

theorem main : ∀ n : ℕ, 0 < n → ¬ ∃ a : ℕ → ℕ,
    a 0 = n ∧ ∀ i : ℕ,
      IsLeast {p : ℕ | p.Prime ∧ OneDigitEdit (a i) p ∧ ∀ j ≤ i, a j ≠ p}
        (a (i + 1)) := by
  sorry

end OMA.S_oeis_a389927
