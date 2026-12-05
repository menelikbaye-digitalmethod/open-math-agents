import Mathlib

/-!
# A rotation formula for the complex gamma function

Source: https://math.stackexchange.com/questions/4857428

For a fixed complex argument and a real rotation angle, the question asks for a
formula for the factor by which the gamma value changes. Away from the poles,
this factor is the limit of an explicit product obtained by cancelling the
factorials in the two Euler approximations.
-/

open Filter
open scoped Topology BigOperators

namespace OMA.S_mse_4857428

theorem main : ∀ (z : ℂ) (θ : ℝ),
    (∀ j : ℕ, z ≠ -(j : ℂ)) →
    (∀ j : ℕ, Complex.exp ((θ : ℂ) * Complex.I) * z ≠ -(j : ℂ)) →
    let w := Complex.exp ((θ : ℂ) * Complex.I) * z
    Tendsto (fun n : ℕ =>
      ((n : ℂ) ^ w / (n : ℂ) ^ z) *
      (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) /
      (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))))
      atTop (𝓝 (Complex.Gamma w / Complex.Gamma z)) := by
  sorry

end OMA.S_mse_4857428
