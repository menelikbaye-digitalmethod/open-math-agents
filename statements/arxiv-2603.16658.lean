import Mathlib

namespace OMA.S_arxiv_2603_16658

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

abbrev Space := Fin 3 → ℝ

def IsTest (f : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f

noncomputable def coordDeriv (i : Fin 3) (f : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

noncomputable def laplace (f : Space → ℝ) (x : Space) : ℝ :=
  ∑ i, coordDeriv i (coordDeriv i f) x

/-- The homogeneous H¹ space on ℝ³, realized by L⁶ functions with first
distributional derivatives in L². -/
def FiniteEnergy (f : Space → ℝ) : Prop :=
  MemLp f 6 volume ∧ ∀ i : Fin 3, ∃ g : Space → ℝ, MemLp g 2 volume ∧
    ∀ φ : Space → ℝ, IsTest φ →
      (∫ x, f x * coordDeriv i φ x) = -(∫ x, g x * φ x)

noncomputable def frequencyRadius (ξ : Space) : ℝ :=
  Real.sqrt (∑ i, (ξ i)^2)

/-- The Fourier representation of a real component in the Gevrey class
of order s = 1/2 from equation (6). Exponential decay and the weight
at the origin make this inverse Fourier integral absolutely convergent. -/
def GevreyGravity (r : ℝ) (gravity : Space → Space) : Prop :=
  ∀ i : Fin 3, ∃ a : Space → ℂ, Integrable a ∧
    MemLp (fun ξ => ((Real.sqrt (frequencyRadius ξ) *
      Real.exp (r * frequencyRadius ξ) : ℝ) : ℂ) * a ξ) 2 volume ∧
    ∀ᵐ x ∂volume, gravity x i = (∫ ξ, a ξ *
      Complex.exp ((2 * Real.pi * (∑ j, x j * ξ j) : ℝ) * Complex.I)).re

/-- Weak equations with zero external source terms, tested against
compactly supported smooth scalar functions. -/
def WeakSolution (gravity velocity : Space → Space) (temperature pressure : Space → ℝ) :
    Prop :=
  LocallyIntegrable pressure volume ∧
  ∀ φ : Space → ℝ, IsTest φ →
    (∫ x, ∑ j, velocity x j * coordDeriv j φ x) = 0 ∧
    (∫ x, -temperature x * laplace φ x -
      ∑ j, temperature x * velocity x j * coordDeriv j φ x) = 0 ∧
    ∀ i : Fin 3,
      (∫ x, -velocity x i * laplace φ x -
        (∑ j, velocity x i * velocity x j * coordDeriv j φ x) -
        pressure x * coordDeriv i φ x) =
      ∫ x, temperature x * gravity x i * φ x

/-- The Liouville problem for the homogeneous stationary gravitational
Boussinesq equations (10), discussed before Theorem 1.3 in
https://arxiv.org/abs/2603.16658. The conclusion is the vanishing of velocity
and temperature under the Gevrey hypothesis on gravity. -/
theorem main : ∀ (r : ℝ), 0 < r → ∀ (gravity velocity : Space → Space)
    (temperature pressure : Space → ℝ),
    GevreyGravity r gravity → (∀ i : Fin 3, FiniteEnergy (fun x => velocity x i)) →
    FiniteEnergy temperature → WeakSolution gravity velocity temperature pressure →
    ∀ᵐ x ∂volume, velocity x = 0 ∧ temperature x = 0 := by
  sorry

end OMA.S_arxiv_2603_16658
