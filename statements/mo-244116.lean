import Mathlib
/-! # Extension of ℓ² decoupling to C² hypersurfaces: the disputed approximation step
https://mathoverflow.net/questions/244116

Test the claimed approximation on the intermediate cubes in the displayed
Kₚ(δ^(2/3)) inequality. Their side is δ^(1/3), not δ^(2/3): the latter
is the frequency thickness. The planar case and the leftmost cube suffice
for a counterexample. We take δ = 4^(-3k) so the intermediate side is dyadic.
-/
namespace OMA.S_mo_244116
open Set
theorem main : ∀ f : ℝ → ℝ, ContDiff ℝ 2 f → f 0 = 0 → deriv f 0 = 0 →
    (∃ C : ℝ, 0 < C ∧ ∀ x ∈ Icc (0:ℝ) 1, 1/C < deriv (deriv f) x ∧ deriv (deriv f) x < C) →
    ∃ A : ℝ, ∀ k : ℕ, let δ := (1/4:ℝ)^(3*k); ∃ a b c : ℝ, ∀ x ∈ Icc (0:ℝ) (δ^(1/3:ℝ)),
      |f x - (a*x^2+b*x+c)| ≤ A * δ := by sorry
end OMA.S_mo_244116
