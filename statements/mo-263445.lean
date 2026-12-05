import Mathlib

/-!
# Extension of the Gagliardo Inequality

Source: https://mathoverflow.net/questions/263445
Credit: @Andyi955

Let `d` and `k` be integers with `1 ≤ k ≤ d - 1`. For every `k`-element subset
`I ⊆ {1, ..., d}`, let `f_I` be a non-negative measurable function on `ℝ^k`.
Writing `x_I = (x_i)_{i ∈ I}` and `f(x) = ∏_{|I|=k} f_I(x_I)`, MathOverflow #263445
asks whether
`∫_{ℝ^d} f(x) dx ≤ ∏_{|I|=k} ‖f_I‖_{L^q(ℝ^k)}`,
where `q = Nat.choose (d - 1) (k - 1)`.

## Encoding

* Coordinates `{1, ..., d}` are indexed by `Fin d`, and `k`-element subsets are
  represented by the finite subtype `{I : Finset (Fin d) // I.card = k}`.
* For each such subset `I`, the domain `ℝ^k` is represented by `I.1 → ℝ` equipped
  with Lebesgue product measure `MeasureTheory.volume`, and the projection `x_I` is
  `fun i : I.1 => x i.1`.
* Non-negative measurable functions are modeled as `Measurable` functions taking values
  in `ℝ≥0∞` (`ENNReal`), integrated with the Lebesgue integral `∫⁻` (`MeasureTheory.lintegral`),
  so that both finite and infinite `L^q` norms are faithfully captured.
-/

namespace OMA.S_mo_263445

open MeasureTheory
open scoped ENNReal

/-- **MathOverflow #263445**: For all integers `d` and `k` with `1 ≤ k ≤ d - 1`, letting
`q = Nat.choose (d - 1) (k - 1)`, for every family of non-negative measurable functions
`f I : (I.1 → ℝ) → ℝ≥0∞` indexed by `k`-element subsets `I` of `Fin d`,
`∫⁻ x : Fin d → ℝ, ∏ I, f I (fun i => x i.1) ∂volume ≤ ∏ I, (∫⁻ y : I.1 → ℝ, (f I y) ^ (q : ℝ) ∂volume) ^ (1 / (q : ℝ))`. -/
theorem main :
    ∀ (d k : ℕ), 1 ≤ k → k ≤ d - 1 →
      ∀ (f : ∀ I : {I : Finset (Fin d) // I.card = k}, (I.1 → ℝ) → ℝ≥0∞),
        (∀ I, Measurable (f I)) →
        ∫⁻ x : Fin d → ℝ, ∏ I : {I : Finset (Fin d) // I.card = k}, f I (fun i => x i.1) ∂volume ≤
          ∏ I : {I : Finset (Fin d) // I.card = k},
            (∫⁻ y : I.1 → ℝ, (f I y) ^ (Nat.choose (d - 1) (k - 1) : ℝ) ∂volume) ^
              (1 / (Nat.choose (d - 1) (k - 1) : ℝ)) := by
  sorry

end OMA.S_mo_263445
