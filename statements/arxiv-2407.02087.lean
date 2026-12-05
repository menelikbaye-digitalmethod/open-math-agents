import Mathlib

/-!
# The Douglas question for bounded harmonic symbols on the Bergman space

Source: https://arxiv.org/html/2407.02087v3#S1
Credit: Željko Čučković and Jari Taskinen, discussing the Bergman-space analogue
of the question of Ronald Douglas.

The Berezin transform fixes bounded harmonic functions. The conclusion expresses
bijectivity by unique solvability of the integral equation for every Bergman-space
right-hand side. The bounded inverse theorem then gives a bounded inverse.
-/

namespace OMA.S_arxiv_2407_02087

open MeasureTheory

def disk : Set ℂ := Metric.ball 0 1

/-- Square-integrable holomorphic representatives extended by zero off the open disk. -/
def Bergman := {f : ℂ → ℂ // DifferentiableOn ℂ f disk ∧
    MemLp f 2 (volume.restrict disk) ∧ ∀ z ∉ disk, f z = 0}

/-- The unweighted Bergman Toeplitz integral against normalized planar area. -/
noncomputable def toeplitzValue (φ : ℂ → ℂ) (f : Bergman) (z : ℂ) : ℂ :=
  (∫ w in disk, φ w * f.val w / (1 - z * star w) ^ 2) / (Real.pi : ℂ)

theorem main :
    ∀ φ : ℂ → ℂ, InnerProductSpace.HarmonicOnNhd φ disk →
      (∃ M : ℝ, ∀ z ∈ disk, ‖φ z‖ ≤ M) →
      (∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ disk, δ ≤ ‖φ z‖) →
      ∀ g : Bergman, ∃! f : Bergman, ∀ z ∈ disk, toeplitzValue φ f z = g.val z := by
  sorry

end OMA.S_arxiv_2407_02087
