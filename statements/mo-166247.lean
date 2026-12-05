import Mathlib

/-!
# Simultaneous analytic continuation of Dirichlet eigenfunctions

Source: https://mathoverflow.net/questions/166247 (MassiveJack, 2014-05-15; CC BY-SA).
Credit: @Toolbloxindex

The question concerns a bounded Dirichlet-regular domain with real-analytic boundary and a
complete orthonormal basis of Dirichlet eigenfunctions. “Does it hold that there exists an open $\epsilon$-neighbourhood of $D$ on which all $\phi_j$ are real analytic ?”

Conventions: The ambient space is `EuclideanSpace ℝ (Fin d)` for a positive natural dimension
`d`. A domain is open and connected, hence nonempty. Its boundary is `frontier D`. Dirichlet
regularity means continuous real boundary data admit solutions that are
`InnerProductSpace.HarmonicOnNhd` on `D` and continuous on `closure D`. A real-analytic
boundary is locally the zero set of a real-analytic
function with nonzero derivative. Eigenfunctions are real-valued, twice continuously differentiable
on `D`, and continuous on its closure. The differential equation uses Mathlib's
`Laplacian.laplacian` and the zero boundary value uses `Set.EqOn`. The real Hilbert basis is in
`Lp ℝ 2 (volume.restrict D)`, using Lebesgue measure. The index `j : ℕ` represents source index
`j + 1`. The eigenvalues are positive and nondecreasing, with strict inequality between the
first two. The open neighbourhood is `Metric.thickening ε D` for one positive real radius
`ε`. Each extension agrees with its eigenfunction on `D` and is real analytic at every point
of that neighbourhood in the sense of `AnalyticOnNhd ℝ`.

Not stated here: Morrey and Nirenberg's individual continuation theorem, the existence of the
Dirichlet eigenbasis, and the claims and examples in the answers and comments.
-/

namespace OMA.S_mo_166247

open MeasureTheory Set

/-- The real Euclidean space of dimension `d` with its Euclidean metric. -/
abbrev AmbientSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Every continuous real boundary value has a classical harmonic extension continuous up to the boundary. -/
def DirichletRegular {d : ℕ} (D : Set (AmbientSpace d)) : Prop :=
  ∀ g : frontier D → ℝ, (Continuous g →
    ∃ u : AmbientSpace d → ℝ,
      ContinuousOn u (closure D) ∧ InnerProductSpace.HarmonicOnNhd u D ∧
      (∀ x : frontier D, u x = g x))

/-- At each boundary point the frontier is locally the zero set of a regular real-analytic function. -/
def RealAnalyticBoundary {d : ℕ} (D : Set (AmbientSpace d)) : Prop :=
  ∀ x ∈ frontier D, ∃ (U : Set (AmbientSpace d)) (g : AmbientSpace d → ℝ),
    IsOpen U ∧ x ∈ U ∧ AnalyticOnNhd ℝ g U ∧ fderiv ℝ g x ≠ 0 ∧
    U ∩ frontier D = U ∩ g ⁻¹' ({0} : Set ℝ)

/-- A sequence of classical Dirichlet eigenfunctions forming an orthonormal basis of real L² on the domain. -/
def IsDirichletEigenbasis {d : ℕ} (D : Set (AmbientSpace d))
    (φ : ℕ → AmbientSpace d → ℝ) (eigenvalues : ℕ → ℝ) : Prop :=
  0 < eigenvalues 0 ∧ eigenvalues 0 < eigenvalues 1 ∧ Monotone eigenvalues ∧
    (∀ j, ContinuousOn (φ j) (closure D) ∧ ContDiffOn ℝ 2 (φ j) D ∧
      (∀ x ∈ D, Laplacian.laplacian (φ j) x = -(eigenvalues j) * φ j x) ∧
      EqOn (φ j) 0 (frontier D)) ∧
    ∃ (hLp : ∀ j, MemLp (φ j) 2 (volume.restrict D))
      (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict D))),
      ∀ j, basis j = (hLp j).toLp (φ j)

theorem main :
    ∀ (d : ℕ) (_ : 0 < d) (D : Set (AmbientSpace d))
      (_ : IsOpen D) (_ : IsConnected D) (_ : Bornology.IsBounded D)
      (_ : DirichletRegular D) (_ : RealAnalyticBoundary D)
      (φ : ℕ → AmbientSpace d → ℝ) (eigenvalues : ℕ → ℝ),
      (IsDirichletEigenbasis D φ eigenvalues →
        ∃ ε : ℝ, 0 < ε ∧
          ∀ j, ∃ F : AmbientSpace d → ℝ,
            AnalyticOnNhd ℝ F (Metric.thickening ε D) ∧ EqOn F (φ j) D) := by
  sorry

end OMA.S_mo_166247
