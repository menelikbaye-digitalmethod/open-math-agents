import Mathlib

/-!
# The rational points of U(1) other than -1 are ((1 - t²)/(1 + t²), 2t/(1 + t²)) with t rational

Title of the post: 'Rational points with small denominator in $U(n)$'.

Source: https://mathoverflow.net/questions/134131

The posing sentence, quoted from the post (TeX as posted):

'For $U(1)$, we know that every rational point (other than $z=-1$) has the form
$$ z = \frac{1+it}{1-it} = \frac{1-t^2}{1+t^2} + \frac{2t}{1+t^2}i $$ with $t\in\mathbb{Q}$.'

Reading choices.
* A rational point of U(1) is a complex number z = x + iy of modulus 1 with x and y rational, i.e. a pair of
  rationals with x² + y² = 1. For such a point, z ≠ -1 is the same as x ≠ -1 (x = -1 forces y = 0).
* 'has the form' is stated with the right-hand side of the post's display: x = (1 - t²)/(1 + t²) and
  y = 2t/(1 + t²) for some rational t.
* The post's next sentence (a guess about the denominator of z when t = a/b in lowest terms) and its questions
  about U(n) for n > 1 are not formalized.

When this statement was written the page had no answers.
-/

namespace OMA.S_mo_134131

theorem main : ∀ x y : ℚ, x ^ 2 + y ^ 2 = 1 → x ≠ -1 →
    ∃ t : ℚ, x = (1 - t ^ 2) / (1 + t ^ 2) ∧ y = 2 * t / (1 + t ^ 2) := by
  sorry

end OMA.S_mo_134131
