import Mathlib

/-!
# Ghost-Witt sequences vs. ghost-Polya-Burnside sequences?

Source: https://mathoverflow.net/questions/16978
Credit: @lightsmite

Question (darij grinberg, MathOverflow 16978, 2010): "A sequence `(b_1, b_2, b_3, ...)` of
integers will be called a ghost-Burnside sequence if `n ∣ ∑_{d ∣ n} φ(d) b_d^{n/d}` for every
positive integer `n`. Is the sum / the product of two ghost-Burnside sequences another
ghost-Burnside sequence?" (`φ` is Euler's totient; the expression is `n` times the cycle index of
`ℤ/nℤ` evaluated at `X_d = b_d`.) The author proved the analogous closure when the condition is
only imposed for `n ∣ m` with `m` a prime power, squarefree, or of the form `p²q`; the general
question has no answers on MathOverflow.

Formalization notes:
* `main` states the affirmative alternative for both parts of the question (closure under the
  termwise sum and under the termwise product); no `answer(...)` is used. The second, open-ended
  question of the post ("are there any nice equivalent criteria?") is not formalized.
* A sequence `(b_1, b_2, ...)` is a function `b : ℕ → ℤ`; the value `b 0` is never used, since
  only `b d` for divisors `d` of some `n ≥ 1` occur. Sum and product of sequences are the
  pointwise `b + c` and `b * c`.
* `n / d` is exact natural-number division, as `d ∣ n`.
-/

namespace OMA.S_mo_16978

/-- `b` is a ghost-Burnside sequence: `n ∣ ∑_{d ∣ n} φ(d) b_d^{n/d}` for every `n ≥ 1`. -/
def IsGhostBurnside (b : ℕ → ℤ) : Prop :=
  ∀ n : ℕ, 0 < n → (n : ℤ) ∣ ∑ d ∈ n.divisors, (d.totient : ℤ) * b d ^ (n / d)

theorem main : ∀ b c : ℕ → ℤ, IsGhostBurnside b → IsGhostBurnside c →
    IsGhostBurnside (b + c) ∧ IsGhostBurnside (b * c) := by
  sorry

end OMA.S_mo_16978
