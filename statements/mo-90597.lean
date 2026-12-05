import Mathlib

/-!
# A strictly convex Bregman objective can have a flat minimizer

Source: https://mathoverflow.net/questions/90597

Strict convexity and positive contributions from both divergence terms at the
optimum do not guarantee local strong convexity. For the strictly convex
generator x ↦ x⁴, the sum of divergences from 1 and −1 to x has unique minimizer
0, a zero second derivative there, and no positive modulus on any neighborhood.
-/

namespace OMA.S_mo_90597

def divergence (a x : ℝ) : ℝ :=
  a ^ 4 - x ^ 4 - 4 * x ^ 3 * (a - x)

def objective (x : ℝ) : ℝ :=
  divergence 1 x + divergence (-1) x

theorem main :
    StrictConvexOn ℝ Set.univ (fun x : ℝ => x ^ 4) ∧
    StrictConvexOn ℝ Set.univ objective ∧
    (∀ x : ℝ, x ≠ 0 → objective 0 < objective x) ∧
    0 < divergence 1 0 ∧ 0 < divergence (-1) 0 ∧
    deriv (deriv objective) 0 = 0 ∧
    (∀ r m : ℝ, 0 < r → 0 < m → ¬ StrongConvexOn (Set.Ioo (-r) r) m objective) := by
  sorry

end OMA.S_mo_90597
