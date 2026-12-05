import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Order.PiLex

/-!
# Negative terms of the first differences of OEIS A328190

Sources: https://oeis.org/A328982, https://oeis.org/A328196, https://oeis.org/A328190
Credit: @nickLayman

Index zero here corresponds to OEIS index one for both the original sequence
and its first differences. As in the published A328190 table and the project's
A328196 statement, the differences themselves are pairwise distinct. This
condition first matters at 1, 3: choosing 5 would repeat the difference 2,
whereas the table continues with 7.
-/

namespace OMA.S_oeis_a328982

/-- A328196 is the sequence of signed first differences of A328190. -/
def difference (s : ℕ → ℕ) (i : ℕ) : ℤ := (s (i + 1) : ℤ) - (s i : ℤ)

/-- A328190 is selected from infinite sequences of distinct positive integers
with distinct first differences and no value in common with those differences. -/
def admissible (s : ℕ → ℕ) : Prop :=
  (∀ i, 0 < s i) ∧ Function.Injective s ∧ Function.Injective (difference s) ∧
    ∀ i j, (s i : ℤ) ≠ difference s j

/-- The two families whose sorted union is A328982. For positive m, the
exponent of 2 in m counts the trailing zeros in its binary expansion. -/
def occursInA328982 (k : ℕ) : Prop :=
  (∃ m : ℕ, k = 5 * m + 2) ∨
  ∃ m : ℕ, 1 ≤ m ∧ k = 5 * m - 2 + (m.factorization 2 % 2)

/-- The negative first differences of the lexicographically earliest admissible
sequence have precisely the magnitudes in A328982. -/
theorem main :
    ∃ s : ℕ → ℕ, admissible s ∧
      (∀ t : ℕ → ℕ, admissible t → t = s ∨ Pi.Lex (· < ·) (· < ·) s t) ∧
      ∀ k : ℕ, occursInA328982 k ↔ ∃ i : ℕ, difference s i = -(k : ℤ) := by
  sorry

end OMA.S_oeis_a328982
