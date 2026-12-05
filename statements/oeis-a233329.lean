import Mathlib

/-!
# Jeffery's symmetry-reduced first column

For the rhombus of acute angle π/(k+2), Jeffery's four edge labels are encoded by
x,y,z,w in counterclockwise order, starting their values at zero. Add one to obtain
the angle coefficients in his paper. The four flag inequalities are the four sector
non-overlap conditions. Half-turn and diagonal reflection generate the symmetries.
When k=0 the central square has just one choice on every edge.
-/
namespace OMA.S_oeis_a233329

structure Edges (k : ℕ) where
  x : Fin (k+1)
  y : Fin (k+1)
  z : Fin (k+1)
  w : Fin (k+1)
  deriving DecidableEq, Fintype

def flags {k : ℕ} (e : Edges k) : Prop :=
  e.x.val ≤ e.w.val+1 ∧ e.y.val ≤ (k+1)+e.x.val ∧
  e.z.val ≤ e.y.val+1 ∧ e.w.val ≤ (k+1)+e.z.val

abbrev Core (k : ℕ) := {e : Edges k // flags e}

structure Symmetry where
  halfTurn : Bool
  reflect : Bool
  deriving DecidableEq, Fintype

def actionEdges {k : ℕ} (g : Symmetry) (e : Edges k) : Edges k :=
  let h := if g.halfTurn then (⟨e.z,e.w,e.x,e.y⟩ : Edges k) else e
  if g.reflect then ⟨h.w.rev,h.z.rev,h.y.rev,h.x.rev⟩ else h

noncomputable def column (k : ℕ) : ℕ := Nat.card
  (Quot (fun a b : Core k => ∃ g : Symmetry, actionEdges g b.val = a.val))

def numerator (k : ℕ) : ℤ :=
  2*(k:ℤ)^4+20*(k:ℤ)^3+68*(k:ℤ)^2+90*(k:ℤ)+37-(2*(k:ℤ)+5)*(-1:ℤ)^k

theorem main :
    (∀ k, 32*(column k:ℤ)=numerator k) ∧
    (PowerSeries.mk fun k => (column k:ℚ))*(1+PowerSeries.X)^2*(1-PowerSeries.X)^5 =
      1+4*PowerSeries.X+PowerSeries.X^2 ∧
    (∀ t, 2*column (2*t) = (t+1)*(t+2)*(2*(t+1)^2-1)) := by
  sorry
end OMA.S_oeis_a233329
