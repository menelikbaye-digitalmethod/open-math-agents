import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Real.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Greedy approximation for bounded-block optimal set partition

Source: student007, https://mathoverflow.net/questions/485372 (5 January 2025).
Credit: @DanielSiwecki (AI-assisted).

The source asks for polynomial-time approximation of the maximum sum of
nonnegative block weights, in particular for partitions with block sizes
at most k. In the bounded-block version, enumerate all nonempty subsets
of size at most k, order them by nonincreasing weight, and greedily select
sets disjoint from all previously selected sets. Complete the packing
with singleton blocks. For fixed positive k this enumerates O(n^k) sets;
sorting and a disjointness scan are polynomial in n, given efficient
weight evaluation and comparison. No polynomial-time claim for variable
k or for arbitrary real-number oracle computation is intended.

The charging proof: each optimal block is either chosen or intersects an
earlier selected block of at least its weight. Assign each optimal block
to the first such selected block. Since optimal blocks are disjoint and
each selected block contains at most k elements, at most k optimal
blocks can be assigned to one selected block. Sum these inequalities;
completion with nonnegative singleton weights can only improve the value.
The theorem states the approximation guarantee, not a formal proof or
machine-level runtime bound. For unbounded blocks an arbitrary value
oracle may hide its only positive value on a single unqueried subset,
as observed in the source discussion; the same polynomial guarantee is
not asserted for that regime.
-/

namespace OMA.S_mo_485372

abbrev Block (n : Nat) := Finset (Fin n)

noncomputable def greedy (n : Nat) (used : Block n) : List (Block n) -> Finset (Block n)
  | [] => ∅
  | A :: rest => if Disjoint A used then
      insert A (greedy n (used ∪ A) rest)
    else greedy n used rest

noncomputable def complete (n : Nat) (P : Finset (Block n)) : Finset (Block n) :=
  P ∪ ((Finset.univ \ P.biUnion id).image (fun i : Fin n => {i}))

def boundedPartition (n k : Nat) (P : Finset (Block n)) : Prop :=
  (forall A : Block n, A ∈ P -> A.Nonempty /\ A.card <= k) /\
  (forall A : Block n, A ∈ P -> forall B : Block n, B ∈ P -> A ≠ B -> Disjoint A B) /\
  P.biUnion id = Finset.univ

def total (n : Nat) (f : Block n -> Real) (P : Finset (Block n)) : Real := P.sum f

theorem main : forall (n k : Nat) (f : Block n -> Real) (L : List (Block n)),
    0 < k -> (forall A, 0 <= f A) ->
    (forall A : Block n, A ∈ L <-> A.Nonempty /\ A.card <= k) ->
    L.Pairwise (fun A B => f B <= f A) ->
    let P := complete n (greedy n ∅ L)
    boundedPartition n k P /\
    forall Q : Finset (Block n), boundedPartition n k Q ->
      total n f Q <= (k : Real) * total n f P := by
  sorry

end OMA.S_mo_485372