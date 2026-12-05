import Mathlib

namespace OMA.S_mo_239269

open Filter Set
open scoped Topology

def unitDisk : Set ℂ := Metric.ball 0 1

def IsRectifiableCurve (γ : ℝ → ℂ) : Prop :=
  ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1)

def HasAbsolutelyContinuousBoundaryValues (f : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, EqOn F f unitDisk ∧ ContinuousOn F (closure unitDisk) ∧
    AbsolutelyContinuousOnInterval (fun t : ℝ ↦ F (Complex.exp ((t : ℂ) * Complex.I)))
      0 (2 * Real.pi)

/--
# Absolutely continuous and rectifiable boundary

Source https://mathoverflow.net/questions/239269, asked by KDist.
Credit @evnsnclr.

If a bounded holomorphic function on the open unit disk maps every sequence
approaching a boundary point to a sequence with a subsequential limit on a
given rectifiable curve, must the function have absolutely continuous boundary
values?

The first sentence's rectifiable curve is parametrized on the compact interval
`[0, 1]` by a continuous path of finite total variation. Membership in the
curve means membership in its image on that interval. The asker's comment
confirms the general curve case, which allows self-intersections and distinct
endpoints. https://mathoverflow.net/questions/239269#comment-591967

The same sentence uses complex differentiability and bounded image on the open
unit disk. The total function `f` represents its restriction to the disk. The
sequence clause takes all terms in the disk and uses a strictly increasing
index map for the subsequence.

The last sentence is read as existence of a continuous extension to the closed
disk whose restriction to the circle is absolutely continuous in the angle
parameter on `[0, 2π]`, consistent with the posted answer's interpretation of
boundary values. https://mathoverflow.net/a/239287

Numerical controls used 1024 angular subintervals with the target the unit
circle. For `f(z) = 1, z, z²`, the sampled boundary values had modulus one
to rounding precision and the polygonal lengths agreed with `0, 2π, 4π`
within `0.0001`. At radius `0.999`, the distances to the corresponding
boundary values agreed with `0, 0.001, 0.001999`. With the real diameter as the
target instead, the identity near `i` had distance `0.999` from that target.
-/
theorem main :
    ∀ (γ : ℝ → ℂ) (f : ℂ → ℂ),
    IsRectifiableCurve γ →
    DifferentiableOn ℂ f unitDisk →
    Bornology.IsBounded (f '' unitDisk) →
    (∀ (z : ℕ → ℂ) (ζ : ℂ), (∀ n, z n ∈ unitDisk) →
      ζ ∈ frontier unitDisk → Tendsto z atTop (𝓝 ζ) →
      ∃ (k : ℕ → ℕ) (w : ℂ), StrictMono k ∧ w ∈ γ '' Icc 0 1 ∧
        Tendsto (fun n ↦ f (z (k n))) atTop (𝓝 w)) →
    HasAbsolutelyContinuousBoundaryValues f := by
  sorry

end OMA.S_mo_239269

