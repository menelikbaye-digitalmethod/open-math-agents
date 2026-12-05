import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Lex
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The separation statistic of the prime factorization tree

Vertex `v` labels the integer `v.val + 1`. Its nondecreasing prime factors
are its path from the root. Depth-first traversal with children in increasing
prime order visits the opening and closing events in lexicographic order of
their keys. A terminal zero precedes all child primes, and the closing
sentinel exceeds every possible child prime.

The separation distance counts arbitrary transpositions of bits. Exchanging
an occupied and an unoccupied position is precisely one such transposition.
Swaps of identical bits can be deleted from a shortest sorting sequence. This
is the transposition distance used in the question.

Source: https://mathoverflow.net/questions/460964

Credit: @sachii-z
-/

open Finset Filter
open scoped Topology

namespace OMA.S_mo_460964

abbrev Event (n : ℕ) := Fin n × Bool

def path {n : ℕ} (v : Fin n) : List ℕ := (v.val + 1).primeFactorsList

/-- The Boolean is false at an opening event and true at a closing event. -/
def key {n : ℕ} (e : Event n) : List ℕ :=
  path e.1 ++ [if e.2 then n+2 else 0]

def rank {n : ℕ} (e : Event n) : ℕ :=
  (univ.filter fun f : Event n => key f < key e).card

def early (n : ℕ) : Finset (Event n) := univ.filter fun e => rank e < n
def ones (n : ℕ) : Finset (Event n) := univ.filter fun e => e.2 = false

/-- A word is represented by its set of one positions. -/
inductive Swaps {α : Type*} [DecidableEq α] (target : Finset α) : ℕ → Finset α → Prop
  | done : Swaps target 0 target
  | move {k : ℕ} {s : Finset α} (x y : α) (hx : x ∈ s) (hy : y ∉ s)
      (rest : Swaps target k (insert y (s.erase x))) : Swaps target (k+1) s

noncomputable def separation (n : ℕ) : ℕ :=
  sInf {k | Swaps (early n)ᶜ k (ones n)}

/-- Twice the negative of the proposed error `Z(w_n) - 2n`. -/
noncomputable def scaledError (n : ℕ) : ℕ := 4*n - 2*separation n

/-- Empirical count for the sample `n = 1, ..., N`, at lattice threshold
`k / N` after dividing the scaled error by `3N`. -/
noncomputable def countBelow (N k : ℕ) : ℕ :=
  ((range N).filter fun j => scaledError (j+1) ≤ 3*k).card

theorem main :
    (∀ n : ℕ, 3*n ≤ scaledError n + (1 + Nat.log 2 n) ∧ scaledError n ≤ 3*n) ∧
    (∀ N k : ℕ, k ≤ N → k ≤ countBelow N k ∧ countBelow N k ≤ k + (1 + Nat.log 2 N)) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ k ≤ N,
      |(countBelow N k : ℝ) / N - (k : ℝ) / N| < ε) := by
  sorry

end OMA.S_mo_460964
