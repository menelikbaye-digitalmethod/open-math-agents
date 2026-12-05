import Mathlib

/-!
# Decimal digit words among the partial sums of A102659

Sources: https://oeis.org/A135255 and https://oeis.org/A102659.
The initial partial sum is already the one-letter Lyndon word `1`. The
questions about another occurrence therefore concern partial sums after it.
-/

namespace OMA.S_oeis_a135255

def decimalWord (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

def usesOnlyOneAndTwo (n : ℕ) : Prop :=
  0 < n ∧ ∀ d ∈ decimalWord n, d = 1 ∨ d = 2

def isLyndonNumber (n : ℕ) : Prop :=
  usesOnlyOneAndTwo n ∧
    ∀ k, 0 < k → k < (decimalWord n).length →
      List.Lex (· < ·) (decimalWord n) ((decimalWord n).rotate k)

/-- Length-then-lexicographic order of these words is decimal numeric order. -/
noncomputable def partialSum (lastWord : ℕ) : ℕ := by
  classical
  exact ∑ n ∈ (Finset.Icc 1 lastWord).filter isLyndonNumber, n

theorem main :
    (∃ lastWord, 1 < lastWord ∧ isLyndonNumber lastWord ∧
      usesOnlyOneAndTwo (partialSum lastWord)) ∧
    (∃ lastWord, 1 < lastWord ∧ isLyndonNumber lastWord ∧
      isLyndonNumber (partialSum lastWord)) := by
  sorry

end OMA.S_oeis_a135255
