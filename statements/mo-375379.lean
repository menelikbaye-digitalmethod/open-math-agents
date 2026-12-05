import Mathlib

/-!
# Dimension of the k-independence set

Source: https://mathoverflow.net/questions/375379
Credit: @MattGaiser

The coordinates are indexed by all subsets of the n events.  The moment of J
is the sum of the atom probabilities indexed by its supersets.  The empty
moment equation is normalization; singleton equations are tautologies.  The
strict positivity and the equations for all sets of cardinality at most k are
exactly those in the question.  Hausdorff dimension agrees with semialgebraic
dimension here, and the finite-dimensional sup norm used by Lean is
bi-Lipschitz equivalent to the Euclidean norm.  The range 1 ≤ k ≤ n is the
range in the question.
-/

open Finset Set MeasureTheory
open scoped BigOperators

namespace OMA.S_mo_375379

abbrev Index (n : ℕ) := Finset (Fin n)

def moment {n : ℕ} (x : Index n → ℝ) (s : Index n) : ℝ :=
  ∑ t ∈ Finset.Ici s, x t

def valid {n k : ℕ} (x : Index n → ℝ) : Prop :=
  (∀ s, 0 < x s) ∧ ∀ s, s.card ≤ k →
    moment x s = ∏ i ∈ s, moment x {i}

theorem main :
    ∀ (n k : ℕ), 1 ≤ k → k ≤ n →
      dimH {x : Index n → ℝ | valid (k := k) x} =
        (2 ^ n - ((∑ j ∈ Finset.range (k + 1), Nat.choose n j) - n) : ℕ) := by
  sorry

end OMA.S_mo_375379
