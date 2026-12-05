import Mathlib

/-!
# Homotopy types of intrinsic Čech complexes of spheres

Source: Henry Adams, Ekansh Jauhari, and Sucharita Mallick,
https://arxiv.org/abs/2502.00122v2
Credit: @romechenko

Conjecture 8.2. We express countability by a countable set of representative
scales, one sufficient to represent each homotopy type. We use the nerve of
all open geodesic balls and the usual weak topology on its geometric
realization.
-/

namespace OMA.S_arxiv_2502_00122

abbrev UnitSphere (n : ℕ) := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- A finite set of centers is a face when their open geodesic balls
have a common point on the sphere. The angle of unit vectors is their
geodesic distance on the sphere of radius one. -/
def IsFace {n : ℕ} (r : ℝ) (F : Finset (UnitSphere n)) : Prop :=
  ∃ x : UnitSphere n, ∀ a ∈ F, InnerProductGeometry.angle x.val a.val < r

abbrev Face (n : ℕ) (r : ℝ) := {F : Finset (UnitSphere n) // IsFace r F}

abbrev SimplexPoint (n : ℕ) (r : ℝ) :=
  Σ F : Face n r, ↥(stdSimplex ℝ (↥F.val))

/-- Extend the barycentric coordinates of a point of a face by zero on the
other vertices. Equal extended coordinates identify points of shared faces. -/
noncomputable def barycentric {n : ℕ} {r : ℝ} (p : SimplexPoint n r) :
    UnitSphere n → ℝ := by
  classical
  exact fun x => if h : x ∈ p.1.val then p.2.val ⟨x, h⟩ else 0

/-- The quotient of the topological sum of the face simplices has the
weak topology of the geometric realization. -/
abbrev Realization (n : ℕ) (r : ℝ) :=
  Quotient (Setoid.ker (barycentric (n := n) (r := r)))

theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ scales : Set ℝ, scales.Countable ∧ scales ⊆ Set.Ioo 0 Real.pi ∧
        ∀ r ∈ Set.Ioo 0 Real.pi, ∃ s ∈ scales,
          Nonempty (ContinuousMap.HomotopyEquiv (Realization n r) (Realization n s)) := by
  sorry

end OMA.S_arxiv_2502_00122
