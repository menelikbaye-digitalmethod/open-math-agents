import Mathlib

/-!
# A397732: triples of unit triangles with no common point, up to rotation

Source: https://oeis.org/A397732 (OEIS Foundation, CC BY-SA 4.0).

Entry A397732 (Janaka Rodrigo, Jul 08 2026), offset 1: a(n) is the number of distinct triples of
triangles chosen from n^2 unit triangles of a triangular grid up to rotation such that no two
triangles share a common point. Data: 0, 0, 2, 30, 228, 1016, 3270, 8538, 19304, 39288, ...

Formula section:
  Conjectured g.f.: 2*x^3 * (1+9*x+39*x^2+28*x^3+3*x^4-21*x^5-5*x^6+6*x^7) /
  ((1+x+x^2) * (1-x)^7). - Sean A. Irvine, Jul 14 2026

Formalization notes (the grid model is the one of the companion entry A397730, which counts the
triples in which no two triangles share a common side):
* The triangular grid of side n has the vertices (x, y) in ℕ × ℕ with x + y ≤ n (barycentric
  coordinates (x, y, n - x - y)). Its n^2 unit triangles are the upward triangles `up i j` with
  vertices (i, j), (i + 1, j), (i, j + 1) for i + j < n (n(n+1)/2 of them) and the downward
  triangles `down i j` with vertices (i + 1, j), (i, j + 1), (i + 1, j + 1) for i + j + 1 < n
  (n(n-1)/2 of them). A unit triangle is represented by its set of three vertices (`cells n`).
* Two unit triangles share a common point exactly when they have a common vertex (two distinct
  unit triangles of the grid meet, if at all, in a vertex or in a side), so a triple is
  admissible when it is a 3-element set of unit triangles whose vertex sets are pairwise
  disjoint (`NoCommonPoint`, `triples n`).
* The rotation of the grid by 120 degrees maps the vertex (x, y, n - x - y) to (y, n - x - y, x),
  i.e. (x, y) to (y, n - x - y) (`rot n`); it acts on triangles and on triples by taking images
  (`rotSet n`). Two triples are the same up to rotation when one is the image of the other under
  the rotation group {id, rot, rot^2}; a(n) is the number of classes, i.e. the number of distinct
  sets {X, rot X, rot^2 X} for admissible triples X (`orbit n`, `a n`).
* Offset 1: the generating function is Sum_{n >= 1} a(n) x^n; here a(0) = 0 as well (no unit
  triangles), so it is the series with coefficients `a n` for all n. Since the denominator has
  constant term 1, the conjecture is stated as the identity A(x) * (1 + x + x^2) * (1 - x)^7 =
  numerator in the ring of formal power series over the integers.
* A direct enumeration of these definitions gives a(1..12) = 0, 0, 2, 30, 228, 1016, 3270, 8538,
  19304, 39288, 73782, 130034, the data of the entry.
-/

namespace OMA.S_oeis_a397732

open PowerSeries

/-- The upward unit triangle with vertices (i, j), (i + 1, j), (i, j + 1). -/
def up (i j : ℕ) : Finset (ℕ × ℕ) := {(i, j), (i + 1, j), (i, j + 1)}

/-- The downward unit triangle with vertices (i + 1, j), (i, j + 1), (i + 1, j + 1). -/
def down (i j : ℕ) : Finset (ℕ × ℕ) := {(i + 1, j), (i, j + 1), (i + 1, j + 1)}

/-- The n^2 unit triangles of the triangular grid of side n, as sets of vertices. -/
def cells (n : ℕ) : Finset (Finset (ℕ × ℕ)) :=
  ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 < n)).image
      (fun p => up p.1 p.2) ∪
    ((Finset.range n ×ˢ Finset.range n).filter (fun p => p.1 + p.2 + 1 < n)).image
      (fun p => down p.1 p.2)

/-- The rotation of the grid of side n by 120 degrees, on vertices. -/
def rot (n : ℕ) (v : ℕ × ℕ) : ℕ × ℕ := (v.2, n - v.1 - v.2)

/-- The rotation applied to a set of triangles. -/
def rotSet (n : ℕ) (X : Finset (Finset (ℕ × ℕ))) : Finset (Finset (ℕ × ℕ)) :=
  X.image (fun t => t.image (rot n))

/-- No two distinct triangles of X share a common point (their vertex sets are disjoint). -/
def NoCommonPoint (X : Finset (Finset (ℕ × ℕ))) : Prop :=
  ∀ s ∈ X, ∀ t ∈ X, s ≠ t → Disjoint s t

instance (X : Finset (Finset (ℕ × ℕ))) : Decidable (NoCommonPoint X) := by
  unfold NoCommonPoint; infer_instance

/-- The admissible triples: 3-element sets of unit triangles, no two sharing a point. -/
def triples (n : ℕ) : Finset (Finset (Finset (ℕ × ℕ))) :=
  ((cells n).powersetCard 3).filter NoCommonPoint

/-- The class of a triple under the rotation group. -/
def orbit (n : ℕ) (X : Finset (Finset (ℕ × ℕ))) : Finset (Finset (Finset (ℕ × ℕ))) :=
  {X, rotSet n X, rotSet n (rotSet n X)}

/-- A397732: the number of admissible triples up to rotation. -/
def a (n : ℕ) : ℕ := ((triples n).image (orbit n)).card

/-- The conjectured generating function of A397732. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 + X + X ^ 2) * (1 - X) ^ 7) =
      2 * X ^ 3 * (1 + 9 * X + 39 * X ^ 2 + 28 * X ^ 3 + 3 * X ^ 4 - 21 * X ^ 5 - 5 * X ^ 6 +
        6 * X ^ 7) := by
  sorry

end OMA.S_oeis_a397732
