import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Exact simplicity probabilities in the configuration model

Source: Matthieu Latapy, https://mathoverflow.net/questions/360848 (20 May 2020).
Credit: @DanielSiwecki (AI-assisted).

Following Brendan McKay's counting observation in the comments, each
simple graph with degree sequence d corresponds to product_i d_i!
pairings of labelled half-edges. There are (2m)!/(2^m*m!) pairings
of 2m labelled half-edges. Equivalently a uniformly random permutation
of 2m half-edges gives the uniform pairing model by pairing successive
slots. Each pairing is represented by exactly 2^m*m! permutations.
For bipartite configurations use a uniformly random bijection of the
left and right labelled half-edges; each simple bipartite graph has
product_i d_i! * product_j e_j! such bijections out of m! total.
The graph counts can be computed by enumerating Boolean adjacency
matrices with the required row/column sums. This is exact, not a
linear-time algorithm, and is not uniform sampling of multigraphs.
For the source's example (1,1,2,2,3,3), Python enumeration of the
15 possible edges taken 6 at a time found 17 simple labelled graphs,
so the uniform pairing probability is 272/1155 (about 0.235498).
The theorem is a formal statement of the counting identities, not
 a verified proof or a formal computation of that example.
-/

namespace OMA.S_mo_360848

abbrev Stub (m : Nat) := Fin m × Bool

noncomputable def ordinaryCount (n : Nat) (d : Fin n -> Nat) : Nat := by
  classical
  exact (Finset.univ.filter (fun A : Fin n -> Fin n -> Bool =>
    (forall i, A i i = false) /\ (forall i j, A i j = A j i) /\
    (forall i, (Finset.univ.filter (fun j : Fin n => A i j = true)).card = d i))).card

def ordinarySimple (n m : Nat) (v : Stub m -> Fin n)
    (p : Equiv.Perm (Stub m)) : Prop :=
  (forall i : Fin m, v (p (i,false)) ≠ v (p (i,true))) /\
  (forall i j : Fin m, i ≠ j ->
    Not ((v (p (i,false)) = v (p (j,false)) /\ v (p (i,true)) = v (p (j,true))) \/
      (v (p (i,false)) = v (p (j,true)) /\ v (p (i,true)) = v (p (j,false)))))

noncomputable def ordinaryGood (n m : Nat) (v : Stub m -> Fin n) : Nat := by
  classical
  exact (Finset.univ.filter (ordinarySimple n m v)).card

noncomputable def bipCount (n r : Nat) (d : Fin n -> Nat) (e : Fin r -> Nat) : Nat := by
  classical
  exact (Finset.univ.filter (fun A : Fin n -> Fin r -> Bool =>
    (forall i, (Finset.univ.filter (fun j : Fin r => A i j = true)).card = d i) /\
    (forall j, (Finset.univ.filter (fun i : Fin n => A i j = true)).card = e j))).card

noncomputable def bipGood (n r m : Nat) (v : Fin m -> Fin n) (w : Fin m -> Fin r) : Nat := by
  classical
  exact (Finset.univ.filter (fun p : Equiv.Perm (Fin m) =>
    forall i j : Fin m, i ≠ j -> Not (v i = v j /\ w (p i) = w (p j)))).card

theorem main :
    (forall (n m : Nat) (d : Fin n -> Nat) (v : Stub m -> Fin n),
      (forall i, (Finset.univ.filter (fun s : Stub m => v s = i)).card = d i) ->
      ordinaryGood n m v = ordinaryCount n d * (Finset.univ.prod (fun i : Fin n => (d i).factorial)) *
        2^m * m.factorial) /\
    (forall (n r m : Nat) (d : Fin n -> Nat) (e : Fin r -> Nat)
      (v : Fin m -> Fin n) (w : Fin m -> Fin r),
      (forall i, (Finset.univ.filter (fun s : Fin m => v s = i)).card = d i) ->
      (forall j, (Finset.univ.filter (fun s : Fin m => w s = j)).card = e j) ->
      bipGood n r m v w = bipCount n r d e *
        (Finset.univ.prod (fun i : Fin n => (d i).factorial)) *
        (Finset.univ.prod (fun j : Fin r => (e j).factorial))) := by
  sorry

end OMA.S_mo_360848