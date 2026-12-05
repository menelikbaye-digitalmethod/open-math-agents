import Mathlib

/-!
# number of ribbon structures (or punctured surfaces) on a graph

Source: https://mathoverflow.net/questions/61595
Credit: @marcusbuffett

Valencies alone do not determine the possible boundary counts. The
two triangles joined by a bridge and the theta graph with path lengths
2, 2, 3 have the same valencies. In the dart model the boundary circles
are the cycles of the vertex rotation composed with edge reversal.
Each graph has exactly two trivalent vertices, each with two choices of
cyclic order. The remaining vertices have unique cyclic orders.
-/

namespace OMA.S_mo_61595

abbrev Dart := Fin 14

def barbell : Fin 6 → List Dart :=
  ![[0,5,6], [1,2], [3,4], [7,8,13], [9,10], [11,12]]

def thetaGraph : Fin 6 → List Dart :=
  ![[0,4,8], [1,2], [5,6], [3,7,13], [9,10], [11,12]]

def edgeReversal : Equiv.Perm Dart :=
  [0,1].formPerm * [2,3].formPerm * [4,5].formPerm * [6,7].formPerm *
    [8,9].formPerm * [10,11].formPerm * [12,13].formPerm

def vertexRotation (darts : Fin 6 → List Dart) (a b : Bool) : Equiv.Perm Dart :=
  (if a then (darts 0).reverse else darts 0).formPerm *
    (darts 1).formPerm * (darts 2).formPerm *
    (if b then (darts 3).reverse else darts 3).formPerm *
    (darts 4).formPerm * (darts 5).formPerm

def boundaryCount (darts : Fin 6 → List Dart) (a b : Bool) : ℕ :=
  let walk : Equiv.Perm Dart := vertexRotation darts a b * edgeReversal
  (Finset.univ.filter fun i : Dart => ∀ j : Dart, i ≤ walk^[j.val] i).card

theorem main :
    (∀ i, (barbell i).length = (thetaGraph i).length) ∧
    (∀ a b, boundaryCount barbell a b = 3) ∧
    (∀ a b, boundaryCount thetaGraph a b = 1 ∨ boundaryCount thetaGraph a b = 3) ∧
    boundaryCount thetaGraph false false = 1 ∧ boundaryCount thetaGraph false true = 3 := by
  sorry

end OMA.S_mo_61595
