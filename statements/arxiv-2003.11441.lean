import Mathlib

open scoped ContDiff

namespace OMA.S_arxiv_2003_11441

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def HasSmoothBoundary (Ω : Set Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set Plane, IsOpen U ∧ x ∈ U ∧
    ∃ ρ : Plane → ℝ, ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      Ω ∩ U = {y ∈ U | ρ y < 0}

def IsDirichletEigenfunction (Ω : Set Plane) (eigenvalue : ℝ) (u : Plane → ℝ) : Prop :=
  (∃ x ∈ Ω, u x ≠ 0) ∧ ContDiffOn ℝ ∞ u Ω ∧ ContinuousOn u (closure Ω) ∧
    (∀ x ∈ frontier Ω, u x = 0) ∧
    ∀ x ∈ Ω, Laplacian.laplacian u x + eigenvalue * u x = 0

def DirichletSpectrum (Ω : Set Plane) : Set ℝ :=
  {eigenvalue | ∃ u : Plane → ℝ, IsDirichletEigenfunction Ω eigenvalue u}

def IsSecondDirichletEigenvalue (Ω : Set Plane) (eigenvalue : ℝ) : Prop :=
  ∃ first : ℝ, IsLeast (DirichletSpectrum Ω) first ∧
    IsLeast (DirichletSpectrum Ω ∩ Set.Ioi first) eigenvalue

def IsSimpleOpenArc (Ω Z : Set Plane) : Prop :=
  ∃ γ : ℝ → Plane, ContinuousOn γ (Set.Icc 0 1) ∧ Set.InjOn γ (Set.Icc 0 1) ∧
    γ 0 ∈ frontier Ω ∧ γ 1 ∈ frontier Ω ∧ γ '' Set.Ioo 0 1 = Z

/-- Problem 5.2 of https://arxiv.org/abs/2003.11441, the simply connected Payne problem. -/
theorem main :
    ∀ Ω : Set Plane, Ω.Nonempty → IsOpen Ω → Bornology.IsBounded Ω →
      SimplyConnectedSpace Ω → HasSmoothBoundary Ω →
      ∀ (eigenvalue : ℝ) (u : Plane → ℝ), IsSecondDirichletEigenvalue Ω eigenvalue →
        IsDirichletEigenfunction Ω eigenvalue u → IsSimpleOpenArc Ω {x ∈ Ω | u x = 0} := by
  sorry

end OMA.S_arxiv_2003_11441
