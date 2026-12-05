import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Sloane's red XXOXX coordination generating function
Source: https://oeis.org/A350963 (N. J. A. Sloane, February 2022)
Credit: @NOELOO6

The XXOXX tile is a row of five squares with the middle square missing.
The six representatives and periods (4,−1) and (0,6) are Rémy Sigrist's
coordinates for the tiling pictured by Gruslys, Leader and Tan.
Every square belongs to a unique tile. Distinct tiles are adjacent when
two of their squares share an edge. The coefficients count whole tiles
at graph distance n from a red tile. Sigrist's zero-based source is
kind 3, interchanged with kind 0 by a half-turn. The denominator
has constant coefficient one, so the product identity specifies the
full formal generating function.
-/

namespace OMA.S_oeis_a350963
open PowerSeries
open scoped PowerSeries
abbrev Point := ℤ × ℤ
abbrev Kind := Fin 6
abbrev Vertex := Kind × Point


def cell : Kind → Fin 4 → Point := ![
  ![(0,0),(1,0),(3,0),(4,0)],
  ![(-1,2),(0,2),(2,2),(3,2)],
  ![(0,3),(1,3),(3,3),(4,3)],
  ![(-1,5),(0,5),(2,5),(3,5)],
  ![(1,1),(1,2),(1,4),(1,5)],
  ![(2,0),(2,1),(2,3),(2,4)]]

def physical (v : Vertex) (i : Fin 4) : Point :=
  let a := cell v.1 i
  (a.1+4*v.2.1,a.2-v.2.1+6*v.2.2)

def touch (p q : Point) : Prop :=
  ((p.1+1=q.1 ∨ q.1+1=p.1) ∧ p.2=q.2) ∨
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2))

instance (p q : Point) : Decidable (touch p q) := by unfold touch; infer_instance

def graph : SimpleGraph Vertex where
  Adj u v := u≠v ∧ ∃ i j : Fin 4, touch (physical u i) (physical v j)
  symm := by
    constructor
    rintro u v ⟨hn,i,j,h⟩
    exact ⟨hn.symm,j,i,by unfold touch at *; omega⟩
  loopless := by constructor; rintro u ⟨h,_⟩; exact h rfl


noncomputable def gf (v : Vertex) : ℤ⟦X⟧ :=
  mk fun n => (Nat.card {w : Vertex // graph.dist v w=n} : ℤ)

theorem main :
    (∀ p : Point, ∃! z : Vertex × Fin 4, physical z.1 z.2=p) ∧
    ∀ v : Vertex, (v.1=3 ∨ v.1=0) →
      (1-X^2)*(1-X^4)*gf v=1+9*X+28*X^2+33*X^3+33*X^4+24*X^5+6*X^6-2*X^7 := by
  sorry

end OMA.S_oeis_a350963
