import Mathlib

/-!
# MathOverflow 103668: Bounding the entropy of a convolution

Source: https://mathoverflow.net/questions/103668
Credit: @YevhenDiachenko0

For `f : Z_2^n → ℝ` with `∑ₓ f(x)^2 = 1`, put `H(f) = -∑ₓ f(x)^2 log (f(x)^2)` and
`(f * f)(x) = ∑_y f(y) f(x + y)`. The question asks whether there is a constant `C` with
`H((f * f) / ‖f * f‖₂) ≤ C · H(f)` for all `n` and all such `f`.

Conventions: `Z_2^n` is `Fin n → ZMod 2`; `log` is the natural logarithm and `0 log 0 = 0`
(Lean's `Real.log 0 = 0`); `‖g‖₂ = sqrt (∑ₓ g(x)^2)`; the constant `C` is a real number that
does not depend on `n` or `f`. The statement is the affirmative answer to the question.
-/

namespace OMA.S_mo_103668

/-- Entropy of `f : Z_2^n → ℝ`: `H(f) = -∑ₓ f(x)^2 log (f(x)^2)` (with `0 log 0 = 0`,
which is what `Real.log 0 = 0` gives). -/
noncomputable def entropy {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  -∑ x, f x ^ 2 * Real.log (f x ^ 2)

/-- Convolution on `Z_2^n`: `(f * f)(x) = ∑_y f(y) f(x + y)`. -/
noncomputable def conv {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : (Fin n → ZMod 2) → ℝ :=
  fun x => ∑ y, f y * f (x + y)

/-- The `L_2` norm `‖f‖₂ = sqrt (∑ₓ f(x)^2)`. -/
noncomputable def l2norm {n : ℕ} (f : (Fin n → ZMod 2) → ℝ) : ℝ :=
  Real.sqrt (∑ x, f x ^ 2)

theorem main : ∃ C : ℝ, ∀ (n : ℕ) (f : (Fin n → ZMod 2) → ℝ), ∑ x, f x ^ 2 = 1 →
    entropy (fun x => conv f x / l2norm (conv f)) ≤ C * entropy f := by
  sorry

end OMA.S_mo_103668
