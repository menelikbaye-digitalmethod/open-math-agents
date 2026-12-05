import Mathlib

/-!
# Pell identities and error bounds for the square-root-of-two convergents

Source: https://en.wikipedia.org/wiki/Simple_continued_fraction
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The nth expression is [1; 2, ..., 2] with n copies of 2.
Its tail recursion gives value 1 + 1/(previous value + 1).
We verify the associated integer numerator and denominator,
the alternating Pell identity, and a bound on its absolute error.

Restatement: identical content to the original submission, with every binder of `main` moved after the
colon (`∀ …, … →`), as the statement lint requires `theorem main : <statement> := by sorry`.
-/

namespace OMA.S_wp_simple_continued_fraction

noncomputable def convergent : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + 1/(convergent n+1)

def pair : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | n+1 => ((pair n).1+2*(pair n).2,(pair n).1+(pair n).2)

theorem main : ∀ (n : ℕ),
    let p := (pair n).1
    let q := (pair n).2
    0 < p ∧ 0 < q ∧ convergent n = (p : ℝ)/(q : ℝ) ∧
      p^2-2*q^2 = (-1 : ℤ)^(n+1) ∧
      |convergent n - Real.sqrt 2| < 1/(q : ℝ)^2 := by
  sorry

end OMA.S_wp_simple_continued_fraction
