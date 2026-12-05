import Mathlib

/-!
Certified time-grid approximation of contact between a unit sphere and
an arbitrarily deforming triangle with linearly moving vertices.
Source: https://mathoverflow.net/questions/334579
Credit: @jaredwilder

READING CHOICES:
- The three vertices move independently and linearly during time t in [0,1].
- The target is the boundary of the unit Euclidean ball centered at the origin.
- A point on the moving triangle has barycentric weights (1-u-v,u,v), with
  u>=0, v>=0 and u+v<=1, including vertices, edges and face interior.
- The source asks for a non-analytic approximate contact method rather than
  explicitly requiring a polynomial-root formula or an exact finite algorithm.
- The grid search tests times k/N for k=0..N, using spatial triangle distance.
- Its residual is |norm(point)-1|. The uniform error budget equals the sum
  of vertex displacement norms divided by N; no rigid-motion assumption.
- Every real contact time produces a grid witness within 1/N in time and the
  stated residual tolerance. Conversely, if every grid triangle point misses
  the unit sphere by strictly more than that tolerance, no real contact exists.
- This is an approximation/certification contract, not an assertion that a
  small residual by itself proves an exact contact or that a grazing contact
  can always be certified within a finite grid.
-/

namespace OMA.S_mo_334579

abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A point moving linearly between the prescribed endpoints. -/
def move (a b : E) (t : ℝ) : E := a + t • (b-a)

/-- A point of the moving triangle in barycentric coordinates. -/
def triangle (a0 a1 b0 b1 c0 c1 : E) (t u v : ℝ) : E :=
  (1-u-v) • move a0 a1 t + u • move b0 b1 t + v • move c0 c1 t

/-- The maximal speed bound, independent of barycentric coordinates. -/
noncomputable def budget (a0 a1 b0 b1 c0 c1 : E) : ℝ :=
  ‖a1-a0‖ + ‖b1-b0‖ + ‖c1-c0‖

/-- Exact contact with the stationary unit sphere. -/
def HasContact (a0 a1 b0 b1 c0 c1 : E) : Prop :=
  ∃ (t u v : ℝ), 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ 1 ∧
    ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1

/-- Absolute distance-to-unit-radius residual for a triangle point. -/
noncomputable def residual (a0 a1 b0 b1 c0 c1 : E) (t u v : ℝ) : ℝ :=
  |‖triangle a0 a1 b0 b1 c0 c1 t u v‖ - 1|

theorem main :
    ∀ (a0 a1 b0 b1 c0 c1 : E) (N : ℕ), 0 < N →
      (∀ (t u v : ℝ), 0 ≤ t → t ≤ 1 → 0 ≤ u → 0 ≤ v → u+v ≤ 1 →
         ‖triangle a0 a1 b0 b1 c0 c1 t u v‖ = 1 →
         ∃ k : ℕ, k ≤ N ∧
           |(k:ℝ)/(N:ℝ)-t| ≤ 1/(N:ℝ) ∧
           residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v ≤
              budget a0 a1 b0 b1 c0 c1 /(N:ℝ)) ∧
      ((∀ k : ℕ, k ≤ N → ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → u+v ≤ 1 →
            budget a0 a1 b0 b1 c0 c1 /(N:ℝ) <
              residual a0 a1 b0 b1 c0 c1 ((k:ℝ)/(N:ℝ)) u v) →
        ¬ HasContact a0 a1 b0 b1 c0 c1) := by
  sorry
end OMA.S_mo_334579
