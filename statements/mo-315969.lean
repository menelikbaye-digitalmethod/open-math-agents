import Mathlib

/-!
# Integer values of `a/(b+c) + b/(a+c) + c/(a+b)`

The question discusses positive integers `a, b, c` for which `a/(b+c) + b/(a+c) + c/(a+b)` is an
integer `N > 2`. It states an explicit solution with `N = 4` (the smallest one, found via the
associated elliptic curve of Bremner and Macleod), and conjectures an explicit small solution with
`N = 424`.

This statement formalizes only that the two explicit triples given in the question are positive
integer solutions with `N = 4` and `N = 424` respectively, as an identity in `ℚ`. Minimality of
either triple (the actual question: what are the smallest solutions) is not formalized.

Source: https://mathoverflow.net/questions/315969

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_315969

/-- The expression `a/(b+c) + b/(a+c) + c/(a+b)` over `ℚ`. -/
def f (a b c : ℕ) : ℚ := (a : ℚ) / (b + c) + (b : ℚ) / (a + c) + (c : ℚ) / (a + b)

theorem main :
    f 154476802108746166441951315019919837485664325669565431700026634898253202035277999
      4373612677928697257861252602371390152816537558161613618621437993378423467772036
      36875131794129999827197811565225474825492979968971970996283137471637224634055579 = 4 ∧
    f 6383088000457968550863626020707964592827 86901761472912010754925122912564100123
      2743260400516683056616306684496286550899825 = 424 := by
  sorry

end OMA.S_mo_315969
