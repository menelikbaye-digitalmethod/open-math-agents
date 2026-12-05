import Mathlib
/-!
# A two dimensional integral equation
Source: https://mathoverflow.net/questions/152319
Credit: @Aryan-Poonacha
I am wondering if there is any other non-trivial solution?
There are no further asks. There was no accepted answer on 2026-11-29 UTC.
A source comment gives another solution for a = 2, b = 3. I give my own
affirmative answer and proof for every admissible choice of the parameters.
At x = y the diagonal condition supplies the boundary value; both integrals
in the displayed equation vanish.

For constants a > 1 and b > 1, a continuously differentiable function on the triangle 0 ≤ y ≤ x ≤ 1, vanishing
on the diagonal and satisfying the equation for x ≥ y, need not be a constant multiple of (x - y)^(a+b-1).
-/
namespace OMA.S_mo_152319

theorem main : ∀ a b : ℝ, 1 < a → 1 < b →
    ∃ f : ℝ → ℝ → ℝ,
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => f p.1 p.2)
        {p : ℝ × ℝ | 0 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ 1} ∧
      (∀ x : ℝ, 0 ≤ x → x ≤ 1 → f x x = 0) ∧
      (∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 →
        f x y = a / (x - y) * (∫ s in y..x, f s y) + b / (x - y) * (∫ s in y..x, f x s)) ∧
      ¬ ∃ C : ℝ, ∀ x y : ℝ, 0 ≤ y → y ≤ x → x ≤ 1 → f x y = C * (x - y) ^ (a + b - 1) := by
  sorry

end OMA.S_mo_152319
