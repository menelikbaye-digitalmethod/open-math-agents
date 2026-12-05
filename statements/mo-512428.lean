import Mathlib

/-!
# Fewer than eighteen signed-edge equilateral triangular prototiles

Andrew Bayly gives eighteen freely rotatable, signed-edge equilateral triangles and asks
whether fewer suffice. A valid set must tile the whole plane, with no nonzero translation
period in any of its edge-to-edge tilings.

An edge-to-edge tiling by congruent equilateral triangles is the regular triangular
tessellation up to a global rigid motion. Use two unit basis vectors at 60 degrees,
the second clockwise of the first. At a lattice vertex v, direction k points to
v + step k. The face on the clockwise side of this directed edge has its three sides
in cyclic order k, k+2 and k+4. A single prototile is a clockwise triple of integers.
The local rotation index permits all orientation-preserving placements of a prototile.
The adjoining triangle uses the opposite signed mark on their common edge.

Source: https://mathoverflow.net/questions/512428
-/

namespace OMA.S_mo_512428

abbrev Vertex := ℤ × ℤ
abbrev Direction := Fin 6
abbrev Triangle := Fin 3 → ℤ
abbrev Assignment := Vertex → Direction → ℤ

def step (k : Direction) : Vertex :=
  ![(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)] k

def face (f : Assignment) (v : Vertex) (k : Direction) : Triangle :=
  ![f v k, f (v + step k) (k+2), f (v + step (k+1)) (k+4)]

def Valid (S : Finset Triangle) (f : Assignment) : Prop :=
  (∀ v k, f v k + f (v + step k) (k+3) = 0) ∧
  ∀ v k, ∃ t ∈ S, ∃ r : Fin 3, ∀ i, face f v k i = t (i+r)

def IsPeriod (f : Assignment) (u : Vertex) : Prop := ∀ v k, f (v+u) k = f v k

/-- A smaller tileset exists if it tiles at least once and every valid tiling has
only the zero translation period. -/
theorem main : ∃ S : Finset Triangle, S.card < 18 ∧ (∃ f, Valid S f) ∧
    ∀ f, Valid S f → ∀ u, IsPeriod f u → u = 0 := by
  sorry

end OMA.S_mo_512428
