import Mathlib

/-!
# A327234: Smallest BII-number of a set-system with cut-connectivity n.

Source: https://oeis.org/A327234
Credit: @timlantin (AI-assisted: drafted with Claude Code)

## Problem statement

The OEIS entry A327234 (Gus Wiseman, Sep 2019; offset 0; data 0, 1, 4, 52, 2868) is the
smallest BII-number of a set-system with cut-connectivity n.  Its comments read:

> A binary index of n is any position of a 1 in its reversed binary expansion. The binary
> indices of n are row n of A048793. We define the set-system with BII-number n to be obtained
> by taking the binary indices of each binary index of n. Every set-system (finite set of
> finite nonempty sets) has a different BII-number. For example, 18 has reversed binary
> expansion (0,1,0,0,1), and since the binary indices of 2 and 5 are {2} and {1,3}
> respectively, the BII-number of {{2},{1,3}} is 18. Elements of a set-system are sometimes
> called edges.
>
> We define the cut-connectivity (A326786) of a set-system to be the minimum number of
> vertices that must be removed (along with any resulting empty edges) to obtain a
> disconnected or empty set-system, with the exception that a set-system with one vertex has
> cut-connectivity 1. Except for cointersecting set-systems (A326853), this is the same as
> vertex-connectivity (A327051).
>
> Conjecture: a(n > 1) = A327373(n) = the BII-number of K_n.

A327373 (BII-numbers of complete simple graphs) starts 0, 1, 4, 52, 2868, 9112372, and for
`n > 1` it is the BII-number of the set-system of all 2-element subsets of `{1, …, n}`.

## Conventions

* Binary indices are 1-based positions (A048793: the binary indices of 5 are {1, 3}), so
  `binIdx n` shifts Mathlib's 0-based `Nat.bitIndices` by one.
* A set-system is a `Finset (Finset ℕ)`; the vertices are the union of the edges.
* Removing a vertex set `D` replaces each edge `e` by `e \ D` and discards the empty result;
  equal results merge, as in A326786 (which removes resulting empty or duplicate edges).
* A set-system is connected when it is nonempty and any two edges are joined by a chain of
  edges in which consecutive edges intersect.  The empty system and a system with at least
  two components are exactly the ones the source calls empty or disconnected.  This is the
  test `Length[csm[...]] != 1` of the Mathematica program in A326786.
* The cut-connectivity is the least size of a vertex set `D` whose removal leaves a
  set-system that is not connected.  `D` may be empty, so a disconnected or empty system
  has cut-connectivity 0, and `D` may be the whole vertex set, so the minimum exists.  The
  exception in the source (a set-system with one vertex has cut-connectivity 1) needs no
  special case: for such a system, which is {{v}}, this definition already gives 1.  With
  these definitions the cut-connectivities of the BII-numbers 0, …, 86 are the 87 terms
  listed in A326786, and the first BII-numbers with cut-connectivity 0, …, 4 are
  0, 1, 4, 52, 2868.
* The value a(n) is stated with `IsLeast`: the BII-number of K_n is the least number whose
  set-system has cut-connectivity n.  The range is exactly the one of the source, n > 1.
-/

namespace OMA.S_oeis_a327234

/-- The binary indices of `n` (row `n` of A048793): the 1-based positions of the ones in the
reversed binary expansion of `n`. -/
def binIdx (n : ℕ) : Finset ℕ := n.bitIndices.toFinset.image (· + 1)

/-- The set-system with BII-number `n`: the binary indices of each binary index of `n`. -/
def setSystem (n : ℕ) : Finset (Finset ℕ) := (binIdx n).image binIdx

/-- The BII-number of a set-system of nonempty sets of positive integers: the inverse of
`setSystem`.  The edge `e` is the set of binary indices of `∑ v ∈ e, 2 ^ (v - 1)`. -/
def bii (S : Finset (Finset ℕ)) : ℕ := ∑ e ∈ S, 2 ^ ((∑ v ∈ e, 2 ^ (v - 1)) - 1)

/-- The vertices of a set-system. -/
def vertices (S : Finset (Finset ℕ)) : Finset ℕ := S.biUnion id

/-- Remove the vertices in `D` from every edge, and discard the resulting empty edge. -/
def removeVertices (S : Finset (Finset ℕ)) (D : Finset ℕ) : Finset (Finset ℕ) :=
  (S.image (· \ D)).erase ∅

/-- A set-system is connected when it is nonempty and any two of its edges are joined by a
chain of edges in which consecutive edges intersect. -/
def IsConnected (S : Finset (Finset ℕ)) : Prop :=
  S.Nonempty ∧ ∀ e ∈ S, ∀ f ∈ S,
    Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ (a ∩ b).Nonempty) e f

/-- The cut-connectivity (A326786) of a set-system: the minimum number of vertices whose
removal leaves a disconnected or empty set-system. -/
noncomputable def cutConnectivity (S : Finset (Finset ℕ)) : ℕ :=
  sInf {k | ∃ D ⊆ vertices S, D.card = k ∧ ¬ IsConnected (removeVertices S D)}

/-- The complete simple graph `K_n` on the vertices `1, …, n`, as a set-system. -/
def completeGraph (n : ℕ) : Finset (Finset ℕ) := (Finset.Icc 1 n).powersetCard 2

/-- Conjecture in A327234: for `n > 1`, the smallest BII-number of a set-system with
cut-connectivity `n` is the BII-number of `K_n`, which is A327373(n). -/
theorem main : ∀ n : ℕ, 1 < n →
    IsLeast {m : ℕ | cutConnectivity (setSystem m) = n} (bii (completeGraph n)) := by
  sorry

end OMA.S_oeis_a327234
