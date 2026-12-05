import Mathlib

/-!
# Minkowski's conjecture on products of inhomogeneous linear forms

Source: https://www.weizmann.ac.il/math/klartag/sites/math.klartag/files/uploads/Minkowski_42_revised_0.pdf
(Ordentlich, Klartag, Weiss, Theorem 1.1 and the surrounding statement of the
conjecture; classical statement: Minkowski, Birch and Swinnerton-Dyer)
Credit: @tushargupta-hy

Let `L₁, …, Lₙ` be real linear forms in `n` variables, `Lᵢ(x) = ∑ⱼ Aᵢⱼ xⱼ`,
with determinant `Δ = det A ≠ 0`, and let `c₁, …, cₙ` be real numbers. Then
there are integers `x₁, …, xₙ` with `∏ᵢ |Lᵢ(x) - cᵢ| ≤ |Δ| / 2ⁿ`.

This is the classical existence form given in the catalogue. The cited draft
states the bound for the infimum over `ℤⁿ`, which this form implies.
-/

namespace OMA.S_minkowski_product_linear_forms

theorem main : ∀ (n : ℕ), 1 ≤ n → ∀ (A : Matrix (Fin n) (Fin n) ℝ), A.det ≠ 0 →
    ∀ c : Fin n → ℝ, ∃ x : Fin n → ℤ,
      ∏ i, |(∑ j, A i j * (x j : ℝ)) - c i| ≤ |A.det| / 2 ^ n := by
  sorry

end OMA.S_minkowski_product_linear_forms
