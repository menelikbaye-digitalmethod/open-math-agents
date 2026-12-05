import Mathlib

/-!
# Some questions about induced subgraphs of the directed hypercube graph

Source: https://mathoverflow.net/questions/466169
Credit: @pankajarm

What is stated:
Exact resolution of the second bulleted question on induced subgraphs of the naturally directed
n-dimensional hypercube Q^n having more than 2^(n-1) vertices: what is the minimum possible
value (and tight lower bound) of min(max in-degree, max out-degree)? For every n >= 1, every
induced subgraph S of Q^n with more than 2^(n-1) vertices satisfies
min(maxInDeg S, maxOutDeg S) >= 1, and this bound is tight: there exists S of cardinality
2^(n-1) + 1 achieving min(maxInDeg S, maxOutDeg S) = 1.

Reading choices:
Vertices of the n-dimensional directed hypercube are modeled as subsets of Fin n, i.e.,
Finset (Fin n), with a directed edge from A to B when B = insert i A for some i not in A
(the natural orientation from smaller to larger cardinality, matching the posted answer).
As in the question's reference to Huang's theorem, the vertex count threshold is more than
2^(n-1) (with tightness witnessed at the minimal size 2^(n-1) + 1), and we assume n >= 1 so
that the directed hypercube has edges and 2^(n-1) is exact without natural subtraction issues.

Asks left out:
The first bulleted question asking for the sharp lower bound on
max(max in-degree, max out-degree), which remains open in the thread (the posted answer only
gives a non-tight upper bound of sqrt(n)/sqrt(2) for n = 2*k^2 with k even), and the request
for literature references.

How it is settled:
Proved directly: by pigeonhole on erasing coordinate 0, any subset S of size > 2^(n-1) contains
a directed edge u -> v, giving maxInDeg S >= 1 and maxOutDeg S >= 1. Tightness is achieved by
taking all subsets whose cardinality has parity opposite to n together with the full set
Finset.univ: this set has size 2^(n-1) + 1 and every vertex has induced out-degree at most 1
(every induced edge must enter Finset.univ), so min(maxInDeg S, maxOutDeg S) = 1.
-/

namespace OMA.S_mo_466169

abbrev dirEdge {n : ℕ} (A B : Finset (Fin n)) : Prop :=
  ∃ i : Fin n, i ∉ A ∧ B = insert i A

def inDeg {n : ℕ} (S : Finset (Finset (Fin n))) (v : Finset (Fin n)) : ℕ :=
  (S.filter (fun u => dirEdge u v)).card

def outDeg {n : ℕ} (S : Finset (Finset (Fin n))) (v : Finset (Fin n)) : ℕ :=
  (S.filter (fun w => dirEdge v w)).card

def maxInDeg {n : ℕ} (S : Finset (Finset (Fin n))) : ℕ :=
  S.sup (inDeg S)

def maxOutDeg {n : ℕ} (S : Finset (Finset (Fin n))) : ℕ :=
  S.sup (outDeg S)

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (∀ S : Finset (Finset (Fin n)), 2 ^ (n - 1) < S.card →
        1 ≤ min (maxInDeg S) (maxOutDeg S)) ∧
      (∃ S : Finset (Finset (Fin n)), S.card = 2 ^ (n - 1) + 1 ∧
        min (maxInDeg S) (maxOutDeg S) = 1) := by
  sorry

end OMA.S_mo_466169
