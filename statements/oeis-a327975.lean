import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Infinite paths in the arithmetic-derivative subtree rooted at 5

Source: Antti Karttunen, OEIS A327975, https://oeis.org/A327975 (CC BY-SA 4.0).
Credit: @OriRune

An edge from a parent to a child means that the parent's value is the arithmetic
derivative of the child. An infinite path is an injective sequence starting at 5.
The OEIS entry asks whether such paths exist and how many there are. The theorem
formalizes existence via a positive cardinal, without guessing that cardinal's value.
-/

namespace OMA.S_oeis_a327975

open scoped BigOperators

/-- The arithmetic derivative (OEIS A003415) on natural numbers. -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- Infinite simple paths starting at the root and following child edges. -/
def InfinitePaths : Set (ℕ → ℕ) :=
  {a | a 0 = 5 ∧ Function.Injective a ∧ ∀ n, arithDeriv (a (n + 1)) = a n}

/-- The number of infinite paths, which the source also asks to determine. -/
noncomputable def infinitePathCount : Cardinal := Cardinal.mk ↥InfinitePaths

theorem main : 0 < infinitePathCount := by
  sorry

end OMA.S_oeis_a327975
