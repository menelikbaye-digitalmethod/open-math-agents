import Mathlib

/-!
# Exponential-sum discrepancy of lattice cones

Source: Hugo Chapdelaine, https://mathoverflow.net/questions/439503 (CC BY-SA 4.0).
The question asks whether the difference between the exponential sum over the lattice points
in a closed planar cone cut off by a Euclidean ball, and the integral of the same exponential
over that region, is bounded independently of the radius. We state the affirmative proposition.
The nonnegative parameter `s` is the squared radius; the sum groups the points by integer
squared length `m`. Points of squared length `m` lie in the integer box `[-(m+1), m+1]²`.
-/
namespace OMA.S_mo_439503
open MeasureTheory
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 2)
abbrev ZPoint := ℤ × ℤ

def cone (u v : ZPoint) : Set E := {x | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
  x 0 = a * u.1 + b * v.1 ∧ x 1 = a * u.2 + b * v.2}

def loc (z : ZPoint) : E := !₂[(z.1 : ℝ), (z.2 : ℝ)]

def shell (u v : ZPoint) (m : ℕ) : Finset ZPoint := by
  classical
  let I := Finset.Icc (-(m : ℤ)-1) ((m : ℤ)+1)
  exact (I ×ˢ I).filter (fun z => z.1^2 + z.2^2 = (m : ℤ) ∧ loc z ∈ cone u v)

def phase (a b : ℝ) (x : E) : ℂ := Complex.exp
  (2 * Real.pi * Complex.I * ((a : ℂ) * (x 0 : ℝ) + (b : ℂ) * (x 1 : ℝ)))

def shellSum (u v : ZPoint) (a b : ℝ) (m : ℕ) : ℂ :=
  ∑ z ∈ shell u v m, phase a b (loc z)

def regionIntegral (u v : ZPoint) (a b s : ℝ) : ℂ :=
  ∫ x in cone u v ∩ Metric.closedBall 0 (Real.sqrt s), phase a b x

theorem main : ∀ (u v : ZPoint), u.1 * v.2 - u.2 * v.1 ≠ 0 →
    ∀ a b : ℝ, (∀ k : ℤ, a ≠ k) → (∀ k : ℤ, b ≠ k) →
    ∃ K : ℝ, ∀ s : ℝ, 0 ≤ s →
      ‖(∑ m ∈ Finset.range (⌊s⌋₊+1), shellSum u v a b m) - regionIntegral u v a b s‖ ≤ K := by
  sorry
end
end OMA.S_mo_439503
