import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# When two marked-edge characteristic polynomials agree

Source: https://mathoverflow.net/questions/247416 (JustThinking).
Chris Godsil's answer describes the one-edge weight update in terms of
vertex-deleted polynomials. This formulation gives the full rank-two update
in terms of its value at one and the complementary principal minor. At one
the marked edge is deleted from the original graph.

The second clause says that marking a single edge need not determine its
automorphism orbit even in a connected six-vertex simple graph. The equality
is stated over every commutative ring and therefore includes formal
bivariate characteristic polynomials.
-/

namespace OMA.S_mo_247416

open Matrix

def marked {V R : Type} [DecidableEq V] [AddMonoid R]
    (A : Matrix V V R) (u v : V) (x : R) : Matrix V V R :=
  Matrix.of fun i j => A i j + if (i = u ∧ j = v) ∨ (i = v ∧ j = u) then x else 0

noncomputable def minor {V R : Type} [Fintype V] [DecidableEq V] [CommRing R]
    (A : Matrix V V R) (u v : V) : R :=
  (A.toSquareBlockProp (fun i => ¬ (i = u ∨ i = v))).det

noncomputable def charMatrix {V R : Type} [DecidableEq V] [CommRing R]
    (G : SimpleGraph V) (t : R) : Matrix V V R := by
  classical
  exact Matrix.of fun i j => if i = j then t else if G.Adj i j then -1 else 0

theorem main :
    (∀ (V R : Type) [Fintype V] [DecidableEq V] [CommRing R]
      (A : Matrix V V R) (u v : V) (x : R), u ≠ v →
        (marked A u v x).det =
          A.det + x * ((marked A u v 1).det - A.det + minor A u v) -
            x ^ 2 * minor A u v) ∧
    ∃ G : SimpleGraph (Fin 6), G.Connected ∧ G.Adj 2 5 ∧ G.Adj 0 4 ∧
      (∀ (R : Type) [CommRing R] (t x : R),
        (marked (charMatrix G t) 2 5 x).det = (marked (charMatrix G t) 0 4 x).det) ∧
      ∀ σ : G ≃g G, σ 2 ≠ 0 ∧ σ 2 ≠ 4 := by
  sorry

end OMA.S_mo_247416
