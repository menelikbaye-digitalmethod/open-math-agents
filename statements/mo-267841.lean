import Mathlib

/-!
# Is a basic hypergeometric function `₂φ₁(a, b; c; q, z)` a meromorphic function in `z`?

Source: https://mathoverflow.net/questions/267841 (Dong Wang, CC BY-SA 3.0).
Credit: @jeremyfo

The source: "Here a basic hypergeometric function is the analytic continuation of the basic
hypergeometric series (or called the `q`-hypergeometric series)
`₂φ₁(a, b; c; q, z) = ∑_{n ≥ 0} (a; q)_n (b; q)_n / ((c; q)_n (q; q)_n) zⁿ`." The usual
domain given for the continuation (Watson's contour integral; Gasper and Rahman) is
`ℂ ∖ ℝ₊`, but Heine's transformation gives, for `|b| < 1`, a continuation that is meromorphic
in `z`. "I guess all well-defined basic hypergeometric functions are meromorphic, with poles
`1, q⁻¹, q⁻², …`."

`main` states the positive answer to the question of the title: the series extends to a
meromorphic function on the whole complex plane.

Reading choices, where the source leaves something implicit:
* `(a; q)_n = ∏_{i < n} (1 - a qⁱ)` is the `q`-shifted factorial.
* The parameters are complex with `0 < |q| < 1`, and `c qⁿ ≠ 1` for all `n`, so that no
  denominator `(c; q)_n` vanishes ("well-defined"); `(q; q)_n` never vanishes for such `q`.
  The series then converges for `|z| < 1`.
* "A meromorphic function in `z`" is read as: some function meromorphic at every point of `ℂ`
  (Mathlib's `Meromorphic`) agrees with the series on the unit disc. The location of the
  poles guessed in the source is not part of the statement.

Status (not part of the statement): no answer was posted. In the comments the author notes
that the case `|b| < 1` follows from Heine's first transformation, and another user points out
that further poles at `a⁻¹ q⁻ⁿ`, `b⁻¹ q⁻ⁿ` are suggested by the transformations.

Not stated here: the two requests of the source (a reference for this property, and a simple
way to see it from Watson's contour integral).
-/

namespace OMA.S_mo_267841

/-- The `q`-shifted factorial `(a; q)_n = ∏_{i < n} (1 - a qⁱ)`. -/
noncomputable def qPoch (a q : ℂ) (n : ℕ) : ℂ :=
  ∏ i ∈ Finset.range n, (1 - a * q ^ i)

/-- The basic hypergeometric series `₂φ₁(a, b; c; q, z)`. -/
noncomputable def phi21 (a b c q z : ℂ) : ℂ :=
  ∑' n : ℕ, qPoch a q n * qPoch b q n / (qPoch c q n * qPoch q q n) * z ^ n

theorem main :
    ∀ a b c q : ℂ, 0 < ‖q‖ → ‖q‖ < 1 → (∀ n : ℕ, c * q ^ n ≠ 1) →
      ∃ g : ℂ → ℂ, Meromorphic g ∧ ∀ z : ℂ, ‖z‖ < 1 → g z = phi21 a b c q z := by
  sorry

end OMA.S_mo_267841
