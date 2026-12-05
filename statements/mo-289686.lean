import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Set.Operations
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Space used when traversing permutations by inversion count
Source: https://mathoverflow.net/questions/289686 (CC BY-SA).
Credit: @davidNbreslauer

Letters are numbered from zero. Each step removes the pending word with
the fewest inversions (lexicographic tie-break) and inserts every successor
obtained by swapping an adjacent ascent. The estimate “roughly 1.25 times”
is expressed as convergence of the exact maximum-to-central-layer ratio.
-/

noncomputable section
namespace OMA.S_mo_289686
open Filter
open scoped Topology

abbrev Word := List ℕ

def valid (n : ℕ) (w : Word) : Prop := w.Perm (List.range n)

def invCount : Word → ℕ
  | [] => 0
  | a :: w => (w.filter fun x => x < a).length + invCount w

def Up (u v : Word) : Prop :=
  ∃ pre a b post, a < b ∧ u = pre ++ a :: b :: post ∧ v = pre ++ b :: a :: post

def level (n k : ℕ) : Set Word := {w | valid n w ∧ invCount w = k}

def advance (A : Set Word) (u : Word) : Set Word := (A \ {u}) ∪ {v | Up u v}

/-- Inversion rank, then the lexicographic order on the word. -/
def firstIn (A : Set Word) (u : Word) : Prop :=
  u ∈ A ∧ ∀ v ∈ A, invCount u < invCount v ∨ (invCount u = invCount v ∧ u ≤ v)

def next (A : Set Word) : Set Word := by
  classical
  exact if h : ∃ u, firstIn A u then advance A h.choose else A

def pending (n : ℕ) : ℕ → Set Word
  | 0 => {List.range n}
  | t+1 => next (pending n t)

def maxSpace (n : ℕ) : ℕ :=
  sSup (Set.range (fun t : ℕ => Nat.card (pending n t)))

def middleSize (n : ℕ) : ℕ :=
  Nat.card (level n (n*(n-1)/4))

theorem main : Tendsto (fun n : ℕ => (maxSpace n : ℝ)/(middleSize n : ℝ)) atTop (𝓝 (5/4 : ℝ)) := by
  sorry

end OMA.S_mo_289686
