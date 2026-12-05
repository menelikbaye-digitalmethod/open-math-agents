import Mathlib

/-! # Is speaking about a fraction of the Mandelbrot's set meaningful?
https://mathoverflow.net/questions/401110 -/

open Set MeasureTheory
namespace OMA.S_mo_401110

def orbit (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => orbit c n ^ 2 + c

def mandelbrot : Set ℂ := {c | Bornology.IsBounded (range (orbit c))}

def point (u : ℂ) (x y : ℝ) : ℂ := u * ((x : ℂ) + (y : ℂ) * Complex.I)

def shadow (u : ℂ) : Set ℝ := {y | ∃ x, point u x y ∈ mandelbrot}

/-- Points first hit by parallel rays travelling towards decreasing longitudinal coordinate. -/
def visible (u : ℂ) : Set ℂ := {z | ∃ x y : ℝ, z = point u x y ∧
  z ∈ mandelbrot ∧ ∀ t > x, point u t y ∉ mandelbrot}

/-- One convention: sample a transverse coordinate uniformly from the shadow and take
its first hit. The resulting boundary probabilities depend on the illumination direction. -/
theorem main :
    (∀ u : ℂ, ‖u‖ = 1 → IsCompact (shadow u) ∧ 0 < volume (shadow u) ∧
      volume (shadow u) < ⊤ ∧ MeasurableSet (visible u) ∧
      ∃ f : ℝ → ℂ, Measurable f ∧
        (∀ y ∈ shadow u, ∃ x, f y = point u x y ∧ f y ∈ visible u) ∧
        let μ := (volume (shadow u))⁻¹ • Measure.map f (volume.restrict (shadow u))
        μ (frontier mandelbrot) = 1 ∧ μ (visible u) = 1 ∧ μ (visible (-u)) < 1) := by
  sorry
end OMA.S_mo_401110
