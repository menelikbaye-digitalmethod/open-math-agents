import Mathlib

/-!
# Extendability of isometries of convex surfaces

Source: https://mathoverflow.net/questions/337837 (asv, 2019-08-07; CC BY-SA).
Credit: @Toolbloxindex

Let $K$ be a 3-dimensional compact convex set in either ambient space, with its boundary equipped with the inner path metric. Is it true that any isometric map $T\colon \partial K\to \partial K$ is a restriction of an isometry of the ambient space ($\mathbb{R}^3$ or $\mathbb{H}^3$)?

Conventions: The ambient space is either all of Mathlib's real `EuclideanSpace` indexed by `Fin 3` or its open unit ball in the Klein model of real hyperbolic space of curvature $-1$. The Klein model has the Euclidean subspace topology and its geodesic segments are Euclidean chords. Thus convexity uses Mathlib's `Convex` in coordinates, while `IsCompact`, `interior` and `frontier` use the topology of the chosen ambient space. Three-dimensional means nonempty ambient interior. The intrinsic distance is the infimum of the lengths of continuous `Path`s in the boundary, with length given by the supremum of sums of ambient distances over finite nondecreasing partitions of the real unit interval from $0$ to $1$. Distances for these infima and suprema are extended nonnegative reals. The boundary map preserves intrinsic distance and the ambient isometry is a distance-preserving `Equiv`.

Not stated here: The request for a reference, the particular interest in fixed-point-free isometric involutions, and the comments about dimension two, higher-dimensional smooth surfaces, and rigidity of pairs of convex surfaces.
-/

namespace OMA.S_mo_337837

open scoped BigOperators ENNReal

/-- The two ambient geometries in the question. -/
inductive Geometry where
  | euclidean
  | hyperbolic

/-- Coordinates are unrestricted in the Euclidean case and in the open unit ball in the Klein model. -/
def ambientRegion : Geometry → Set (EuclideanSpace ℝ (Fin 3))
  | .euclidean => Set.univ
  | .hyperbolic => Metric.ball 0 1

/-- Points in the chosen ambient space, with its topology in Euclidean coordinates. -/
abbrev Ambient (geometry : Geometry) := ↥(ambientRegion geometry)

/-- The Euclidean distance or the hyperbolic distance in the Klein model. -/
noncomputable def ambientDist : (geometry : Geometry) → Ambient geometry → Ambient geometry → ℝ
  | .euclidean, x, y => dist x.val y.val
  | .hyperbolic, x, y =>
      Real.arcosh ((1 - inner ℝ x.val y.val) /
        (Real.sqrt (1 - ‖x.val‖ ^ 2) * Real.sqrt (1 - ‖y.val‖ ^ 2)))

/-- Length of a continuous boundary path, using ambient distances along finite partitions. -/
noncomputable def boundaryPathLength {geometry : Geometry} {K : Set (Ambient geometry)}
    {x y : frontier K} (path : Path x y) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (partition : {t : Fin (n + 1) → unitInterval //
    Monotone t ∧ t 0 = 0 ∧ t (Fin.last n) = 1}),
    ∑ i : Fin n, ENNReal.ofReal (ambientDist geometry
      (path (partition.val i.castSucc)).val (path (partition.val i.succ)).val)

/-- Inner distance between two boundary points, given by the infimum of boundary path lengths. -/
noncomputable def boundaryDist {geometry : Geometry} (K : Set (Ambient geometry))
    (x y : frontier K) : ℝ≥0∞ :=
  ⨅ path : Path x y, boundaryPathLength path

theorem main :
    ∀ (geometry : Geometry) (K : Set (Ambient geometry)),
      (Convex ℝ ((fun x : Ambient geometry => x.val) '' K) →
        IsCompact K → (interior K).Nonempty →
        ∀ T : frontier K → frontier K,
          ((∀ x y, boundaryDist K (T x) (T y) = boundaryDist K x y) →
            ∃ U : Ambient geometry ≃ Ambient geometry,
              (∀ x y, ambientDist geometry (U x) (U y) = ambientDist geometry x y) ∧
              (∀ x : frontier K, U x.val = (T x).val))) := by
  sorry

end OMA.S_mo_337837
