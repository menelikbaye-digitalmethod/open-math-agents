import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Real.Basic

/-!
# Expected prefix overlap under unreliable comparisons

Source: https://mathoverflow.net/questions/226377
Credit: @davidNbreslauer

The input permutation maps each original item index to its true rank. A leaf
lists original indices in output order. A finite deterministic comparison tree
can choose its next pair using all preceding answers. Independent flips have
probability p at each comparison, including repeated comparisons of the same
items. A randomized choice of a tree can be averaged over its random seed.

The question cites the analysis of noisy Quicksort in
https://arxiv.org/abs/math/0312437, which concerns inversions. Here the
statistic counts the correctly selected items in the first m output places.
-/

namespace OMA.S_mo_226377

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

inductive Tree (n : ℕ) where
  | leaf (out : Order n)
  | ask (i j : Fin n) (distinct : i ≠ j) (yes no : Tree n)

/-- Trace a noiseless execution. -/
def Tree.run {n : ℕ} (rank : Order n) : Tree n → Order n
  | .leaf out => out
  | .ask i j _ yes no => if rank i < rank j then yes.run rank else no.run rank

def Correct {n : ℕ} (A : Tree n) : Prop :=
  ∀ (rank : Order n) (i : Fin n), rank (A.run rank i) = i

/-- Number of indices among the first m positions whose true rank is below m.
Both ranks and positions are numbered from zero. -/
def overlap {n : ℕ} (m : ℕ) (rank out : Order n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => i.val < m ∧ (rank (out i)).val < m)).card

/-- Conditional probability of a particular complete output. -/
noncomputable def Tree.mass {n : ℕ} (rank : Order n) (p : ℝ) (out : Order n) : Tree n → ℝ
  | .leaf result => if result = out then 1 else 0
  | .ask i j _ yes no =>
    if rank i < rank j then (1-p)*yes.mass rank p out + p*no.mass rank p out
    else p*yes.mass rank p out + (1-p)*no.mass rank p out

/-- Average of the overlap with respect to the output law and uniform input. -/
noncomputable def expected {n : ℕ} (A : Tree n) (m : ℕ) (p : ℝ) : ℝ :=
  (∑ rank : Order n, ∑ out : Order n, A.mass rank p out * overlap m rank out) /
    (Fintype.card (Order n) : ℝ)

/-- A weighted traversal visits each leaf once for each input permutation,
and needs no enumeration of the possible output permutations. -/
noncomputable def Tree.traverse {n : ℕ} (rank : Order n) (p : ℝ)
    (reward : Order n → ℝ) : Tree n → ℝ
  | .leaf out => reward out
  | .ask i j _ yes no =>
    if rank i < rank j then (1-p)*yes.traverse rank p reward + p*no.traverse rank p reward
    else p*yes.traverse rank p reward + (1-p)*no.traverse rank p reward

/-- Exact expectation for each fixed algorithm, followed by two correct
algorithms with different expectations for the same n, m and noise rate. -/
theorem main :
    (∀ (n m : ℕ), m ≤ n → ∀ (A : Tree n), Correct A → ∀ (p : ℝ), 0 ≤ p → p ≤ 1 →
      (∀ rank, (∀ out, 0 ≤ A.mass rank p out) ∧ (∑ out, A.mass rank p out) = 1) ∧
      expected A m p = (∑ rank : Order n, A.traverse rank p (fun out => overlap m rank out)) /
        (Fintype.card (Order n) : ℝ)) ∧
    ∃ A B : Tree 2, Correct A ∧ Correct B ∧ ∀ (p : ℝ), 0 < p → p < 1/2 →
      expected A 1 p = 1-p ∧ expected B 1 p = 1-3*p^2+2*p^3 ∧
        expected A 1 p < expected B 1 p := by
  sorry

end OMA.S_mo_226377
