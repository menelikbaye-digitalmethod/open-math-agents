import Mathlib

/-!
# OEIS A288250: essentially different maximal-area lattice polygons

Source: https://oeis.org/A288250
Credit: @trnorga

A288250 counts the essentially different simple `n`-sided lattice polygons of
maximal area, subject to the conditions of A288247 (Hugo Pfoertner): the vertex
coordinates `x` and `y` are two independent permutations of `1,...,n`, no two
edges are mutually parallel, and the polygon, taken in the given cyclic order,
is simple (non-adjacent edges are disjoint as point sets -- the reading used by
the accepted statement of A288247, which this file follows).

The maximal area is the entry A288249. `maxParams` collects the coordinate
permutation pairs that are valid and whose area is at least that of every valid
polygon, i.e. the parametrisations of the maximal-area polygons.

Two polygons are `essentially different` if neither is carried to the other by
a rotation or a reflection of the `n x n` square (the entry counts those only
once). `canonKey` is the smallest bitmask among the eight symmetry images of the
edge set of a polygon, so it is constant exactly on a symmetry class, and `a n`
counts the values it takes on the maximal-area polygons.

Conjecture (A288250): the sequence continues `a(22..28) = 6, 3, 3, 6, 19, 36, 61`
(terms `a(3..21) = 1, 1, 1, 2, 1, 1, 2, 3, 5, 1, 15, 5, 8, 2, 1, 8, 2, 7, 1` are
computed exactly in the entry). Note that A288247 and A288249 carry their own
conjectures about the extremal areas; only the count of maximal-area polygons is
stated here.
-/

open scoped BigOperators

namespace OMA.S_oeis_a288250

/-- The cyclic successor of a vertex index. -/
def nextVertex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The `i`-th vertex, from two independent coordinate permutations. -/
def point {n : ℕ} (x y : Equiv.Perm (Fin n)) (i : Fin n) : ℤ × ℤ :=
  ((x i).val + 1, (y i).val + 1)

def det (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

def overReals (u : ℤ × ℤ) : ℝ × ℝ := (u.1, u.2)

/-- Valid simple polygon: no two edges parallel, non-adjacent edges disjoint. -/
def Valid {n : ℕ} (v : Fin n → ℤ × ℤ) : Prop :=
  (∀ i j, i ≠ j →
    det (v (nextVertex i) - v i) (v (nextVertex j) - v j) ≠ 0) ∧
  ∀ i j, i ≠ j → nextVertex i ≠ j → nextVertex j ≠ i →
    Disjoint (segment ℝ (overReals (v i)) (overReals (v (nextVertex i))))
      (segment ℝ (overReals (v j)) (overReals (v (nextVertex j))))

/-- Twice the area of the polygon, by the shoelace sum. -/
def twiceArea {n : ℕ} (v : Fin n → ℤ × ℤ) : ℕ :=
  (∑ i : Fin n, det (v i) (v (nextVertex i))).natAbs

/-- The coordinate permutation pairs of valid polygons of maximal area. -/
noncomputable def maxParams (n : ℕ) :
    Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := by
  classical
  exact Finset.univ.filter fun p =>
    Valid (point p.1 p.2) ∧
      ∀ q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        Valid (point q.1 q.2) → twiceArea (point q.1 q.2) ≤ twiceArea (point p.1 p.2)

/-- The eight symmetries of the `n x n` square: optional coordinate swap and
optional reflection in each coordinate. -/
def symm (n : ℕ) (sx sy sw : Bool) (u : ℤ × ℤ) : ℤ × ℤ :=
  let x := if sw then u.2 else u.1
  let y := if sw then u.1 else u.2
  (if sx then (n : ℤ) + 1 - x else x, if sy then (n : ℤ) + 1 - y else y)

/-- Code of a lattice point inside the `n x n` square. -/
def pcode (n : ℕ) (u : ℤ × ℤ) : ℕ := (u.1.toNat - 1) * n + (u.2.toNat - 1)

/-- Code of the unordered edge with endpoints `u`, `v`. -/
def ecode (n : ℕ) (u v : ℤ × ℤ) : ℕ :=
  max (pcode n u) (pcode n v) * (n * n) + min (pcode n u) (pcode n v)

/-- Bitmask of the edge set of a polygon; distinct edge sets give distinct keys. -/
def shapeKey {n : ℕ} (v : Fin n → ℤ × ℤ) : ℕ :=
  ∑ i : Fin n, 2 ^ ecode n (v i) (v (nextVertex i))

/-- Smallest shape key among the eight symmetry images of a polygon. -/
noncomputable def canonKey (n : ℕ) (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Bool × Bool × Bool)).image fun s =>
      shapeKey fun i => symm n s.1 s.2.1 s.2.2 (point p.1 p.2 i)).min' (by simp)

/-- Number of essentially different maximal-area polygons. -/
noncomputable def a (n : ℕ) : ℕ := (maxParams n).image (canonKey n) |>.card

theorem main :
    a 22 = 6 ∧ a 23 = 3 ∧ a 24 = 3 ∧ a 25 = 6 ∧ a 26 = 19 ∧ a 27 = 36 ∧ a 28 = 61 := by
  sorry

end OMA.S_oeis_a288250
