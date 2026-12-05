import Mathlib

/-!
# A006517: Integers with n | 2^n+2

Source: https://mathoverflow.net/questions/326123
Credit: @JeremyDevs

Question (MathOverflow 326123, 2019). OEIS A006517 lists the integers `n` with `n ∣ 2^n + 2`:
`1, 2, 6, 66, 946, 8646, ...`. All the listed numbers are squarefree. Is it true that if
`n ∣ 2^n + 2`, then `n` is square-free?

`main` states the affirmative answer.

Conventions:
* `n` is a positive integer (`n = 0` is excluded: `0 ∤ 2^0 + 2` anyway, but `0` is not a term).
-/

namespace OMA.S_mo_326123

/-- Every positive integer `n` dividing `2^n + 2` is squarefree. -/
theorem main : ∀ n : ℕ, 0 < n → n ∣ 2 ^ n + 2 → Squarefree n := by
  sorry

end OMA.S_mo_326123
