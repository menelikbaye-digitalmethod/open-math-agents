import Mathlib

/-!
# x = 126 is an exception: [126 - 126^0.525, 126] contains no prime

Title of the post: 'Applicability of results about prime gaps'.

The posing sentences, quoted from the post (TeX as posted):

'For example, R.C. Baker, G. Harman and J. Pintz in 2000 showed that the interval $[x-x^{0.525},x]$
contains prime numbers for all $x>x_0$. However, I haven't found any real estimation for $x_0$. Is there any
resource where the value of $x_0$ was calculated? I am interested in integers $x$. A simple program shows
that there is only one exception $x=126$ if $x\leq 10^7$.'

Reading choices.
* An exception is an integer x for which the closed real interval [x - x^0.525, x] contains no prime;
  x^0.525 is the real power.
* The post reports that 126 is the only exception up to 10^7. Formalized here is that 126 is one. That no
  other x ≤ 10^7 is an exception is a search over ten million intervals and is not formalized.
* The question about an explicit x_0 is not formalized.

Formalized here: no prime p satisfies 126 - 126^0.525 ≤ p ≤ 126.

Source: https://mathoverflow.net/questions/258694
-/

namespace OMA.S_mo_258694

theorem main : ¬ ∃ p : ℕ, p.Prime ∧ (126 : ℝ) - (126 : ℝ) ^ (0.525 : ℝ) ≤ p ∧ (p : ℝ) ≤ 126 := by
  sorry

end OMA.S_mo_258694
