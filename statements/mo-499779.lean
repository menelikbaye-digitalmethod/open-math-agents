import Mathlib

/-!
# The smooth pair (5³, 2⁷) at difference 3

The question asks why Lehmer's tables of pairs `(N, N + d)` of `S`-smooth natural numbers (D. H. Lehmer, 'On a
problem of Størmer', 1964) treat `d = 1, 2, 4` but not `d = 3`, and offers an example, quoted (TeX as posted):

'After all, there is an attractive $\ S$-smooth pair $\ (5^3\,\ 2^7)\ $ with $$ d\ =\ 2^7-5^3\ =\ 3 $$ for small
set $\ S\ $ consisting just of the initial three primes (or just two small primes when you don't mind them being
non-consecutive).'

Reading choices.
* `S`-smooth: every prime factor lies in `S`.
* The two-prime reading `S = {2, 5}` is stated; it implies the three-prime reading `S = {2, 3, 5}`.
* Why Lehmer's tables omit `d = 3` is a historical question and is not formalized.

Formalized here: `5³ + 3 = 2⁷`, and every prime that divides `5³` or `2⁷` is `2` or `5`.

Source: https://mathoverflow.net/questions/499779
-/

namespace OMA.S_mo_499779

theorem main : (5 : ℕ) ^ 3 + 3 = 2 ^ 7 ∧ ∀ p : ℕ, p.Prime → (p ∣ 5 ^ 3 ∨ p ∣ 2 ^ 7) → p = 2 ∨ p = 5 := by
  sorry

end OMA.S_mo_499779
