import Mathlib

/-!
# Guessing game with guess cost

Source: https://mathoverflow.net/questions/80267
Credit: @xor2k

The question (MathOverflow 80267) is about Problem 328 of Project Euler (Lowest-cost Search): a
hidden number is chosen from 1, ..., n; each question is a number p, it costs p, and the answer is
that p is the hidden number, or that the guess is higher, or that it is lower than the hidden
number; a best-worst-case strategy minimizes the total cost of the questions in the worst case.
The question reads:
  Define C(a,b) to be the best-worst-case cost of searching through interval [a,b]. [...]
  From here on, i'll refer to the first guess p as the 'pivot.' Notice that any strategy of
  guesses can be defined as a binary tree T where a leftward branch represents 'your guess is
  higher than the hidden number' and the rightward represents 'your guess is lower than the
  hidden number.' In this way we can catalog the best-worst-case strategies, T_1,...,T_k.
  Question 1: can it be shown that the pivots of T_i are all the same?

What is stated: Question 1 for the interval [1, n], as the claim that for every n any two
best-worst-case strategies for [1, n] have the same first guess (the root of the tree). The
asker adds that the answer is likely no without further assumptions; the vague variant with a
reorganization of subtrees, Question 2 (on the growth of the pivots and the drop points) and the
remaining requests for analytic results are not stated.

Conventions (reading choices):
* A strategy is a binary tree: `leaf` means that the hidden number is known without a further
  question, `guess p lo hi` asks p and continues with `lo` if the guess is higher than the
  hidden number (the hidden number lies in [a, p - 1]) and with `hi` if it is lower (the hidden
  number lies in [p + 1, b]).
* `Valid a b t`: t is a strategy for the interval [a, b]. A leaf is allowed exactly when the
  interval has at most one element (b <= a), as in Project Euler 328, where for n = 3 the best
  cost is 2 (ask 2): once a single number remains it need not be asked. A guess must lie in
  [a, b].
* `cost t` is the worst-case total cost: 0 for a leaf, and p + max (cost lo) (cost hi) for a
  guess p (the case that p is the hidden number costs only p).
* A best-worst-case strategy for [1, n] is a valid strategy of least cost among all valid ones;
  its pivot is `root t`.
-/

namespace OMA.S_mo_80267

/-- A strategy of the guessing game as a binary decision tree. -/
inductive Strategy where
  | leaf : Strategy
  | guess (p : ℕ) (lo hi : Strategy) : Strategy

/-- `Valid a b t`: `t` is a strategy that finds a hidden number of the interval `[a, b]`. -/
def Valid : ℕ → ℕ → Strategy → Prop
  | a, b, .leaf => b ≤ a
  | a, b, .guess p lo hi => a ≤ p ∧ p ≤ b ∧ Valid a (p - 1) lo ∧ Valid (p + 1) b hi

/-- The worst-case total cost of the questions asked by a strategy. -/
def cost : Strategy → ℕ
  | .leaf => 0
  | .guess p lo hi => p + max (cost lo) (cost hi)

/-- The first guess (the pivot) of a strategy, if any. -/
def root : Strategy → Option ℕ
  | .leaf => none
  | .guess p _ _ => some p

/-- `t` is a best-worst-case strategy for the interval `[1, n]`. -/
def IsOptimal (n : ℕ) (t : Strategy) : Prop :=
  Valid 1 n t ∧ ∀ t' : Strategy, Valid 1 n t' → cost t ≤ cost t'

/-- Question 1: all best-worst-case strategies for `[1, n]` have the same pivot. -/
theorem main : ∀ (n : ℕ) (t t' : Strategy), IsOptimal n t → IsOptimal n t' → root t = root t' := by
  sorry

end OMA.S_mo_80267
