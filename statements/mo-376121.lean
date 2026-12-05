import Mathlib

/-!
Source: https://mathoverflow.net/questions/376121
Credit: @joaonevess

Question: Given parameters $r < n$, define $m = {n \choose r}$ and let $A$ be
the $n\times m$ matrix whose columns are all the vectors with $r$ $1$'s and
$n-r$ $0$'s. Let $b$ be a positive $n$-vector. Is there a simple solution to
the linear program $\max \sum_i x_i$ subject to $Ax \le b$ and $x\ge 0$?

The answer gives the attained optimum as the minimum, over 0 ≤ j < r,
of the sum of the n-j smallest capacities divided by r-j. This is its
formula for the maximum of the 1-norm of Ax, divided by r as specified
in the answer. Equivalently, minimize over subsets S of fewer than r rows
the sum of the capacities outside S divided by r minus the size of S.
For each size j the smallest such sum removes the j largest capacities.

The columns are indexed by the r-element subsets of Fin n, in bijection
with the r-ones columns of A. The row of Ax sums the weights of columns
containing that row. All weights and capacities are real and the
inequalities are coordinatewise. When r = 0, the only column is zero
and the objective is unbounded above. The question provides no numerical data.
-/
namespace OMA.S_mo_376121

open Finset Set
open scoped BigOperators

abbrev Column (n r : ℕ) := {s : Finset (Fin n) // s.card = r}

def ObjectiveValues {n : ℕ} (r : ℕ) (b : Fin n → ℝ) : Set ℝ :=
  {t | ∃ x : Column n r → ℝ, (∀ s, 0 ≤ x s) ∧
    (∀ i, (∑ s, if i ∈ s.val then x s else 0) ≤ b i) ∧ ∑ s, x s = t}

noncomputable def CutBound {n : ℕ} (r : ℕ) (b : Fin n → ℝ) (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ Sᶜ, b i) / ((r : ℝ) - S.card)

theorem main :
    ∀ n r : ℕ, r < n → ∀ b : Fin n → ℝ, (∀ i, 0 < b i) →
      (r = 0 → ¬ BddAbove (ObjectiveValues r b)) ∧
      (0 < r → ∃ t : ℝ,
        IsLeast (range (fun S : {S : Finset (Fin n) // S.card < r} => CutBound r b S.val)) t ∧
        IsGreatest (ObjectiveValues r b) t) := by
  sorry

end OMA.S_mo_376121
