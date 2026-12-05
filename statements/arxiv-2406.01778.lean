import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped ContDiff

namespace OMA.S_arxiv_2406_01778

abbrev Plane := Fin 2 → ℝ

def IsConvexDomain (Ω : Set Plane) : Prop :=
  IsOpen Ω ∧ Ω.Nonempty ∧ Bornology.IsBounded Ω ∧ Convex ℝ Ω

noncomputable def squaredMass (Ω : Set Plane) (u : Plane → ℝ) : ℝ :=
  ∫ x in Ω, (u x) ^ 2

noncomputable def energy (Ω : Set Plane) (u : Plane → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i : Fin 2, (fderiv ℝ u x (Pi.single i (1 : ℝ))) ^ 2

def DirichletTest (Ω : Set Plane) (u : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ tsupport u ⊆ Ω ∧ 0 < squaredMass Ω u

noncomputable def firstEigenvalue (Ω : Set Plane) : ℝ :=
  sInf {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ q = energy Ω u / squaredMass Ω u}

noncomputable def torsionalRigidity (Ω : Set Plane) : ℝ :=
  sSup {q | ∃ u : Plane → ℝ, DirichletTest Ω u ∧ 0 < energy Ω u ∧
    q = (∫ x in Ω, u x) ^ 2 / energy Ω u}

noncomputable def polyaFunctional (Ω : Set Plane) : ℝ :=
  firstEigenvalue Ω * torsionalRigidity Ω / (volume Ω).toReal

/-- The strict sharp planar bounds for the Pólya functional. -/
theorem main :
    (∀ Ω : Set Plane, IsConvexDomain Ω →
      Real.pi ^ 2 / 24 < polyaFunctional Ω ∧ polyaFunctional Ω < Real.pi ^ 2 / 12) ∧
    (∀ ε : ℝ, 0 < ε → ∃ A B : Set Plane, IsConvexDomain A ∧ IsConvexDomain B ∧
      polyaFunctional A < Real.pi ^ 2 / 24 + ε ∧ Real.pi ^ 2 / 12 - ε < polyaFunctional B) := by
  sorry

end OMA.S_arxiv_2406_01778
