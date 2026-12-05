import Mathlib
/-! # Decay of frequencies of solution of the heat equation with a potential
https://mathoverflow.net/questions/252375

Necessary one-dimensional constant-potential case of the proposed estimate, in angular Fourier coordinates. By unitary Plancherel, the initial Fourier profile ranges over all of L². For potential `a` the solution is the multiplier exp(-t(ξ²+a)), and the complementary projection restricts the squared-norm integral to |ξ| ≥ k. We state the squared estimate.
-/
namespace OMA.S_mo_252375
open MeasureTheory
 theorem main : ∀ (a k t : ℝ), 0 < k → 0 ≤ t → ∀ g : ℝ → ℂ, MemLp g 2 volume →
    (∫ x in {x : ℝ | k ≤ |x|}, Real.exp (-2*t*(x^2+a)) * ‖g x‖^2) ≤
      Real.exp (-2*t*k^2) * ∫ x, ‖g x‖^2 := by sorry
end OMA.S_mo_252375
