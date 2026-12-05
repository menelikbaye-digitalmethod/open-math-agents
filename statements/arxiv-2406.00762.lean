import Mathlib

/-!
# The stable-manifold conjecture for quadratic nonlinear Schrödinger blowup

Jonathan Jaquette, *Mechanisms of unstable blowup in a quadratic nonlinear
Schrödinger equation*, Conjecture 1.4. https://arxiv.org/abs/2406.00762

Use the Fourier modes of the unit circle. Real initial data have conjugate
symmetric coefficients. The two equations have the same quadratic
convolution in their Duhamel formulas, with multipliers `-Complex.I` and
`1` for Schrödinger and heat evolution, respectively. In the locally
well-posed Wiener class, global forward well-posedness amounts to existence
of a global mild trajectory. The heat strong stable manifold consists of
trajectories converging exponentially to zero in the uniform norm.
-/

namespace OMA.S_arxiv_2406_00762

open Filter MeasureTheory Set
open scoped Topology Interval

abbrev Data := ℤ → ℂ

def AbsolutelySummable (u : Data) : Prop :=
  Summable fun k => ‖u k‖

def RealData (u : Data) : Prop :=
  ∀ k, u (-k) = star (u k)

noncomputable def mode (k : ℤ) : ℝ :=
  2 * Real.pi * (k : ℝ)

noncomputable def quadratic (u : Data) (k : ℤ) : ℂ :=
  ∑' j : ℤ, u j * u (k - j)

noncomputable def linear (b : ℂ) (t : ℝ) (k : ℤ) : ℂ :=
  Complex.exp (-b * ((mode k : ℂ)^2) * (t : ℂ))

noncomputable def reconstruct (u : Data) (x : ℝ) : ℂ :=
  ∑' k : ℤ, u k * Complex.exp (Complex.I * (mode k : ℂ) * (x : ℂ))

def MildTrajectory (b : ℂ) (u₀ : Data) (u : ℝ → Data) : Prop :=
  (∀ t ≥ 0, AbsolutelySummable (u t)) ∧
  (∀ t ≥ 0, Tendsto (fun s => ∑' k : ℤ, ‖u s k - u t k‖)
    (𝓝[Set.Ici (0 : ℝ)] t) (𝓝 0)) ∧
  ∀ t ≥ 0, ∀ k : ℤ,
    u t k = linear b t k * u₀ k +
      ∫ s in (0 : ℝ)..t, linear b (t - s) k * (b * quadratic (u s) k)

def GlobalSchrodinger (u₀ : Data) : Prop :=
  ∃ u : ℝ → Data, MildTrajectory (-Complex.I) u₀ u

def HeatStrongStable (u₀ : Data) : Prop :=
  ∃ u : ℝ → Data, MildTrajectory 1 u₀ u ∧
    (∀ t ≥ 0, RealData (u t)) ∧
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ t ≥ 0, ∀ x : ℝ, ‖reconstruct (u t) x‖ ≤ C * Real.exp (-c * t)

theorem main :
    ∀ u₀ : Data, RealData u₀ → AbsolutelySummable u₀ →
      (GlobalSchrodinger u₀ ↔ ¬ HeatStrongStable u₀) := by
  sorry

end OMA.S_arxiv_2406_00762
