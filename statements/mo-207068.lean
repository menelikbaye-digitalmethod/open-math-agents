import Mathlib

/-!
# Specifying $L^p$ norms of derivatives

Source: https://mathoverflow.net/questions/207068
Credit: @faddat

The question: Given a sequence of positive numbers `{a_n}` and `1 < p < ∞`, `p ≠ 2`, is it
possible to build a function `f ∈ C^∞(ℝ)` so that `‖f^{(n)}‖_{L^p(ℝ)} = a_n`?

Formalization choices. The asked claim is stated as asked: for every real exponent `p` with
`1 < p` and `p ≠ 2` and every sequence `a : ℕ → ℝ` of positive reals there is a smooth
`f : ℝ → ℝ` all of whose derivatives have the prescribed `L^p` norms. The sequence is indexed
from `n = 0`, so that `a 0` prescribes the norm of `f` itself (the zeroth derivative), `a 1` the
norm of `f'`, and so on. Smoothness `C^∞` is `ContDiff ℝ (⊤ : ℕ∞) f` (infinitely differentiable,
not necessarily analytic). The `n`-th derivative is Mathlib's `iteratedDeriv n f`, and the `L^p`
norm on `ℝ` with Lebesgue measure is `MeasureTheory.eLpNorm _ (ENNReal.ofReal p) volume`, an
extended nonnegative real, which is required to equal `ENNReal.ofReal (a n)`.

The answer on MathOverflow shows the claim fails: for `p = 4`, integration by parts gives
`‖f'‖_4 ^ 2 ≤ 3 ‖f‖_4 ‖f''‖_4`, which constrains the admissible sequences.
-/

namespace OMA.S_mo_207068

/-- Every positive sequence is the sequence of `L^p` norms of the derivatives of a smooth
function on the real line (for `1 < p`, `p ≠ 2`). -/
theorem main : ∀ (p : ℝ) (a : ℕ → ℝ), 1 < p → p ≠ 2 → (∀ n, 0 < a n) →
    ∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ∀ n, MeasureTheory.eLpNorm (iteratedDeriv n f) (ENNReal.ofReal p) MeasureTheory.volume =
        ENNReal.ofReal (a n) := by
  sorry

end OMA.S_mo_207068
