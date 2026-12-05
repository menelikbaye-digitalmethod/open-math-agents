import Mathlib

/-!
# The ordinary generating function for the second vertex type of the bar net (OEIS A299896)

The sequence counts vertices at each graph distance from a vertex of the second type,
starting at distance zero. The source records that a generating function was unknown.
This statement gives explicit numerator and denominator coefficients, in increasing degree.

The graph is the infinite periodic cover of the RCSR Systre key for `bar`
(archive checksum `068449dde34b26dff09a917782d414bd`). A quintuple (u,v,x,y,z)
joins vertex u in each unit cell to vertex v in the cell translated by (x,y,z).
Systre label 5 is a representative of the second vertex type. Its first shell sizes
are 1, 4, 8, 14, 21, 34, in agreement with Proserpio's table.

Sequence by N. J. A. Sloane, initial terms by Davide M. Proserpio.
Source: https://oeis.org/A299896 (OEIS Foundation, CC BY-SA 4.0).
Net: https://rcsr.net/nets/bar
Systre archive: https://github.com/odf/gavrog/blob/master/src/org/gavrog/apps/systre/rcsr.arc
Formalization: @Vioano. SPDX-License-Identifier: Apache-2.0.
-/

namespace OMA.S_oeis_a299896

abbrev Cell := ℤ × ℤ × ℤ
abbrev Vertex := Fin 48 × Cell

/-- Edge orbits with the original one-based Systre labels. -/
def edgeOrbits : List (ℕ × ℕ × Cell) :=
  [(1, 2, 0, 0, 0), (1, 3, 0, 0, 0), (1, 4, 0, 0, 0),
   (1, 5, 0, 0, 0), (2, 3, 0, 0, 0), (2, 6, 0, 0, 0),
   (2, 7, 0, 0, 0), (3, 8, 0, 0, 0), (3, 9, 0, 0, 0),
   (4, 10, 0, 0, 0), (4, 11, 0, 0, 0), (4, 12, 0, 0, 0),
   (5, 7, 0, 0, 0), (5, 9, 0, 0, 0), (5, 13, 0, 0, 0),
   (6, 14, 0, 0, 0), (6, 15, 0, 0, 0), (6, 16, 0, 0, 0),
   (7, 9, 0, 0, 0), (7, 17, 0, 0, 0), (8, 18, 0, 0, 0),
   (8, 19, 0, 0, 0), (8, 20, 0, 0, 0), (9, 21, 0, 0, 0),
   (10, 11, 0, 0, 0), (10, 22, 0, 0, 0), (10, 23, 0, 0, 0),
   (11, 24, 0, 0, 0), (11, 25, 0, 0, 0), (12, 23, 0, 0, 0),
   (12, 25, 0, 0, 0), (12, 26, 0, 0, 0), (13, 27, 0, 0, 0),
   (13, 28, 0, 0, 0), (13, 29, 0, 0, 0), (14, 30, 0, 0, 0),
   (14, 31, 0, 0, 0), (14, 32, 0, 0, 0), (15, 16, 0, 0, 0),
   (15, 30, 0, 0, 0), (15, 33, 0, 0, 0), (16, 31, 0, 0, 0),
   (16, 34, 0, 0, 0), (17, 35, 0, 0, 0), (17, 36, 0, 0, 0),
   (17, 37, 0, 0, 0), (18, 19, 0, 0, 0), (18, 38, 0, 0, 0),
   (18, 39, 0, 0, 0), (19, 40, 0, 0, 0), (19, 41, 0, 0, 0),
   (20, 39, 0, 0, 0), (20, 41, 0, 0, 0), (20, 42, 0, 0, 0),
   (21, 43, 0, 0, 0), (21, 44, 0, 0, 0), (21, 45, 0, 0, 0),
   (22, 33, 0, 0, 0), (22, 44, 1, 0, 0), (22, 45, 1, 0, 0),
   (23, 25, 0, 0, 0), (23, 39, 0, 1, 0), (24, 35, 0, 0, 1),
   (24, 36, 0, 0, 1), (24, 40, 0, 0, 0), (25, 31, -1, 1, 1),
   (26, 32, -1, 1, 1), (26, 42, 0, 1, 0), (26, 46, 0, 0, 0),
   (27, 28, 0, 0, 0), (27, 34, -1, 1, 0), (27, 36, 0, 0, 0),
   (28, 38, -1, 1, 0), (28, 44, 0, 0, 0), (29, 34, -1, 1, 0),
   (29, 38, -1, 1, 0), (29, 46, 0, 0, 0), (30, 31, 0, 0, 0),
   (30, 41, 1, 0, -1), (32, 42, 1, 0, -1), (32, 47, 0, 0, 0),
   (33, 43, 1, 0, 0), (33, 45, 1, 0, 0), (34, 38, 0, 0, 0),
   (35, 40, 0, 0, -1), (35, 47, 0, 0, 0), (36, 37, 0, 0, 0),
   (37, 40, 0, 0, -1), (37, 43, 0, 0, 0), (39, 41, 0, 0, 0),
   (42, 48, 0, 0, 0), (43, 44, 0, 0, 0), (45, 48, 0, 0, 0),
   (46, 47, -1, 1, 1), (46, 48, 0, 1, 0), (47, 48, 1, 0, -1)]

/-- The two orientations of each edge are supplied by `SimpleGraph.fromRel`. -/
def bar : SimpleGraph Vertex := SimpleGraph.fromRel fun v w =>
  (v.1.val + 1, w.1.val + 1, w.2 - v.2) ∈ edgeOrbits

/-- Systre vertex 5 in cell (0,0,0); Lean's vertex indices start at zero. -/
def origin : Vertex := (4, 0, 0, 0)

/-- Number of vertices in the graph-distance sphere of radius n. -/
noncomputable def coordination (n : ℕ) : ℕ :=
  Set.ncard {v : Vertex | bar.edist origin v = (n : ℕ∞)}

def numerator : List ℤ :=
  [1, 3, 7, 16, 28, 56, 89, 147, 218, 319, 447, 602, 804, 1028, 1300, 1599, 1936, 2299, 2674,
   3077, 3444, 3847, 4167, 4517, 4757, 4996, 5123, 5201, 5215, 5095, 5005, 4685, 4520, 4015,
   3838, 3205, 3030, 2357, 2204, 1570, 1456, 906, 872, 394, 472, 56, 249, -123, 151, -178, 122,
   -154, 120, -110, 135, -73, 130, -37, 106, -13, 72, -2, 38, 2, 10, 6]

def denominator : List ℤ :=
  [1, -1, 3, -2, 5, -3, 7, -5, 9, -7, 10, -9, 11, -12, 11, -13, 8, -13, 5, -13, 3, -11, 1, -8,
   1, -5, 1, 0, -1, 5, -1, 8, -1, 11, -3, 13, -5, 13, -8, 13, -11, 12, -11, 9, -10, 7, -9, 5,
   -7, 3, -5, 2, -3, 1, -1]

/-- Coefficient identity for Q(z) ∑ₙ a(n) zⁿ = P(z). Since Q(0) = 1, it
specifies the ordinary generating function at every nonnegative index. -/
theorem main : ∀ n : ℕ,
    (∑ j ∈ Finset.range (n + 1), denominator.getD j 0 * (coordination (n - j) : ℤ)) =
      numerator.getD n 0 := by
  sorry

end OMA.S_oeis_a299896
