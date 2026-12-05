import Mathlib

/-!
# Larger p gives tighter concentration of the ℓ^p norm of a standard Gaussian vector

Source: https://mathoverflow.net/questions/357089

Credit: Sudharsan Rajendiran

The asker notes that the Euclidean norm of a standard Gaussian vector `X ∼ N(0, Iₙ)`
concentrates near `√n`, and asks whether the larger the exponent, the tighter the
concentration of `‖X‖_p` around its mean; made precise in the question as
`P[ |‖X‖_p - E‖X‖_p| > t ] ≤ P[ |‖X‖_q - E‖X‖_q| > t ]` whenever `p ≥ q`.
The asker allows first assuming `X ∼ N(0, Iₙ)`; we state that Gaussian case, in the
direction the asker suggests (no answer has been posted).

Formalization conventions.
* `X` is distributed on `Fin n → ℝ` according to the product of standard Gaussian
  measures `gaussianReal 0 1`.
* For real `p ≥ 1`, `‖x‖_p = (∑ᵢ |xᵢ|^p)^(1/p)`; we take `1 ≤ q ≤ p` (finite exponents)
  and every `t > 0` and every dimension `n`.
* Probabilities are `Measure.real` of the deviation events.
-/

namespace OMA.S_mo_357089

open MeasureTheory ProbabilityTheory

/-- The standard Gaussian measure `N(0, Iₙ)` on `Fin n → ℝ`. -/
noncomputable def stdGauss (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n => gaussianReal 0 1

/-- The `ℓ^p` norm `(∑ᵢ |xᵢ|^p)^(1/p)` of a vector. -/
noncomputable def lpNorm (p : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, |x i| ^ p) ^ (1 / p)

/-- `P[ |‖X‖_p - E‖X‖_p| > t ]` for `X ∼ N(0, Iₙ)`. -/
noncomputable def tailDev (n : ℕ) (p t : ℝ) : ℝ :=
  (stdGauss n).real {x | t < |lpNorm p x - ∫ y, lpNorm p y ∂(stdGauss n)|}

theorem main :
    ∀ (n : ℕ) (p q t : ℝ), 1 ≤ q → q ≤ p → 0 < t → tailDev n p t ≤ tailDev n q t := by
  sorry

end OMA.S_mo_357089
