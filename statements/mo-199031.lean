import Mathlib

/-!
# Trigonometric multiple integral identity

Source: https://mathoverflow.net/questions/199031
Credit: @green1052

The question asks how to prove the identity, for every `n ≥ 1`,

`∫_{-∞}^{∞} ds₁ ∫_{-∞}^{s₁} ds₂ ⋯ ∫_{-∞}^{s_{2n-1}} ds_{2n} cos(s₁² - s₂²) ⋯ cos(s_{2n-1}² - s_{2n}²)`
`= ∫_{-∞}^{∞} ds₁ ∫_{-∞}^{s₁} ds₂ ⋯ ∫_{-∞}^{s_{2n-1}} ds_{2n} cos(s₁² - s₂² + s₃² - s₄² + ⋯ + s_{2n-1}² - s_{2n}²)`,

The author calls it an alleged identity and asks how it can be proved (for `n = 1` both sides are the
same integral). This file states the identity exactly as claimed.

Conventions: the variables are `s k` for `k = 0, …, 2n-1` (`s k` is `s_{k+1}`). Every integral
`∫_{-∞}^{t}` is an improper integral: the limit of `∫_a^t` as `a → -∞`, taken for each fixed value of the
variables to its left, innermost first (`J`, `elim`). The outer integral `∫_{-∞}^{∞}` is then the limit in
its upper end point (`total`). If a limit does not exist Lean's `limUnder` returns `0`; the identity says in
particular that the two iterated improper integrals agree.
-/

namespace OMA.S_mo_199031

open MeasureTheory

/-- The improper integral `∫_{-∞}^t f`, the limit of `∫_a^t f` as `a → -∞`. -/
noncomputable def J (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Filter.limUnder Filter.atBot (fun a : ℝ => ∫ s in a..t, f s)

/-- Integrate out the variable with index `i ≥ 1` over `(-∞, s (i-1)]`: the result depends only on the
other variables. -/
noncomputable def elim (F : (ℕ → ℝ) → ℝ) (i : ℕ) : (ℕ → ℝ) → ℝ :=
  fun s => J (fun u => F (Function.update s i u)) (s (i - 1))

/-- The iterated improper integral of `g` over `s 0 > s 1 > ⋯ > s (2n-1)`: the variables `2n-1, …, 1`
are integrated over `(-∞, s (k+1))` in turn (innermost first) and then `s 0` over `(-∞, ∞)`. -/
noncomputable def total (n : ℕ) (g : (ℕ → ℝ) → ℝ) : ℝ :=
  Filter.limUnder Filter.atTop fun b : ℝ =>
    J (fun x => (List.range (2 * n - 1)).reverse.foldl (fun F i => elim F (i + 1)) g
      (Function.update (fun _ => 0) 0 x)) b

/-- The integrand `cos(s₁² - s₂²) ⋯ cos(s_{2n-1}² - s_{2n}²)`. -/
noncomputable def gProd (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∏ j ∈ Finset.range n, Real.cos (s (2 * j) ^ 2 - s (2 * j + 1) ^ 2)

/-- The integrand `cos(s₁² - s₂² + s₃² - s₄² + ⋯ + s_{2n-1}² - s_{2n}²)`. -/
noncomputable def gAlt (n : ℕ) (s : ℕ → ℝ) : ℝ :=
  Real.cos (∑ k ∈ Finset.range (2 * n), (-1) ^ k * s k ^ 2)

/-- The alleged identity between the two iterated improper integrals. -/
theorem main : ∀ n : ℕ, 1 ≤ n → total n (gProd n) = total n (gAlt n) := by
  sorry

end OMA.S_mo_199031
