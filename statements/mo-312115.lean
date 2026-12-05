import Mathlib

/-!
# Inequality concerning BV norm

Source: https://mathoverflow.net/questions/312115 (MathAnimal, 5 October 2018)
Credit: @sobrien032

Question (MathOverflow 312115). "Let `u(x) ∈ L¹(ℝⁿ) ∩ BV(ℝⁿ)` and let `ρ ≥ 0` be the standard
mollifier on `ℝ^d`, supported in unit ball with `∫_{ℝ^d} ρ dx = 1` and define
`ρ_δ = (1/δⁿ) ρ(x/δ)`, then `∫_{ℝ^d} ρ_δ dx = 1`. How shall I prove that
`∫_{ℝⁿ} ∫_{ℝⁿ} |u(y) - u(x)| ρ_δ(y - x) dx dy ≤ δ |u|_{BV(ℝ^d)}`"

`main` states this inequality, so a proof of `main` settles the question affirmatively.

Objects and conventions:
* The question writes `ℝⁿ` and `ℝ^d` for the same space: `ρ_δ` is rescaled by `δ⁻ⁿ` and both
  integrals in the inequality are over `ℝⁿ`. So `d = n`. `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`
  with its Euclidean norm and Lebesgue measure `volume`. Every dimension `n : ℕ` is allowed;
  `n = 0` is trivially true.
* `u : ℝⁿ → ℝ` is real valued. `u ∈ L¹(ℝⁿ)` is `Integrable u`, and `u ∈ BV(ℝⁿ)` is
  `bvSeminorm u < ⊤`, i.e. finite total variation (`⊤ = ∞` in `[0, ∞]`).
* `|u|_{BV(ℝⁿ)}` is the total variation `|Du|(ℝⁿ)` of the distributional gradient, defined by
  duality as in Evans–Gariepy (Measure Theory and Fine Properties of Functions, §5.1) and
  Ambrosio–Fusco–Pallara:
  `|u|_{BV} = sup { ∫ u div φ dx : φ ∈ C¹_c(ℝⁿ; ℝⁿ), |φ(x)| ≤ 1 for all x }`.
  Here `|φ(x)|` is the Euclidean norm, `div φ = ∑ᵢ ∂φᵢ/∂xᵢ` (`divergence`), and `C¹_c` means
  `ContDiff ℝ 1` plus `HasCompactSupport`. The supremum is taken in `[0, ∞]` (`bvSeminorm`).
  The class of test fields is closed under `φ ↦ -φ` and contains `φ = 0`, so clipping negative
  values with `ENNReal.ofReal` does not change the supremum. A function with infinite total
  variation gets the value `∞`.
* The mollifier: `ρ : ℝⁿ → ℝ` is smooth (`ContDiff ℝ ∞ ρ`, i.e. `C^∞`), `ρ ≥ 0`, its support
  lies in the closed unit ball (`tsupport ρ ⊆ closedBall 0 1`), and `∫ ρ = 1`. These are
  exactly the properties the question lists for the standard mollifier. Evans's standard
  mollifier `C exp(1/(|x|² - 1))` on `|x| < 1` satisfies them, and its support is the closed
  ball, which is why the closed ball is used. `main` is stated for every such `ρ`.
* `ρ_δ(x) = δ⁻ⁿ ρ(x/δ)` is `rhoDelta ρ δ`, for `δ > 0`. The question leaves `δ > 0` implicit:
  it divides by `δ` and bounds by `δ |u|_{BV}`. The remark `∫ ρ_δ = 1` in the question is a
  consequence, not a hypothesis, so it is not stated.
* The double integral of the nonnegative integrand is the Lebesgue integral `∫⁻` in `[0, ∞]`,
  with the inner integral in `x` and the outer one in `y`, as in the question. This has no
  integrability side conditions and no junk values.
* Not stated: the request "how shall I prove" (a proof of `main` answers it), and the asker's
  attempted argument, including the auxiliary bound `∫ |∇u(x + λδz)| dx ≤ |u|_{BV}`. That bound
  is a step of their approach and only makes sense for smooth `u`; it is not the claim.
-/

namespace OMA.S_mo_312115

open MeasureTheory
open scoped ContDiff ENNReal

/-- The divergence `div φ (x) = ∑ᵢ ∂φᵢ/∂xᵢ (x)` of a vector field `φ : ℝⁿ → ℝⁿ`. -/
noncomputable def divergence {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ∑ i : Fin n, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- The total variation `|u|_{BV(ℝⁿ)} = |Du|(ℝⁿ)`: the supremum of `∫ u div φ dx` over all
`C¹` compactly supported vector fields `φ : ℝⁿ → ℝⁿ` with `|φ(x)| ≤ 1` (Euclidean norm)
everywhere, with values in `[0, ∞]`. -/
noncomputable def bvSeminorm {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  ⨆ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (_ : ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ ∀ x, ‖φ x‖ ≤ 1),
    ENNReal.ofReal (∫ x, u x * divergence φ x)

/-- The rescaled mollifier `ρ_δ(x) = δ⁻ⁿ ρ(x / δ)` on `ℝⁿ`. -/
noncomputable def rhoDelta {n : ℕ} (ρ : EuclideanSpace ℝ (Fin n) → ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (δ ^ n)⁻¹ * ρ (δ⁻¹ • x)

/-- For `u ∈ L¹(ℝⁿ) ∩ BV(ℝⁿ)`, a mollifier `ρ ≥ 0` supported in the unit ball with `∫ ρ = 1`,
and `δ > 0`: `∫_{ℝⁿ} ∫_{ℝⁿ} |u(y) - u(x)| ρ_δ(y - x) dx dy ≤ δ |u|_{BV(ℝⁿ)}`. -/
theorem main :
    ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ), Integrable u → bvSeminorm u < ⊤ →
      ∀ (ρ : EuclideanSpace ℝ (Fin n) → ℝ), ContDiff ℝ ∞ ρ → (∀ x, 0 ≤ ρ x) →
        tsupport ρ ⊆ Metric.closedBall 0 1 → ∫ x, ρ x = 1 →
        ∀ δ : ℝ, 0 < δ →
          ∫⁻ y, ∫⁻ x, ENNReal.ofReal (|u y - u x| * rhoDelta ρ δ (y - x)) ≤
            ENNReal.ofReal δ * bvSeminorm u := by
  sorry

end OMA.S_mo_312115
