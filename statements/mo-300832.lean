import Mathlib

/-!
# Every integer n > 1 is a^2 + b^2 + 3^c + 5^d

Source: https://mathoverflow.net/questions/300832
Credit: @max-otc

Claim (conjectured by the asker): every integer n > 1 can be written as
a^2 + b^2 + 3^c + 5^d with a, b, c, d nonnegative integers.
Conventions: all variables are natural numbers (including 0), and n ranges over all n ≥ 2.
Not stated here: the further guesses in the post (two squares plus a power of 2 and a power of 3;
n > 5 as a^2 + b^2 + 2^c + 5 * 2^d), and the remarks about Crocker's theorem and OEIS A303656.
-/

namespace OMA.S_mo_300832

theorem main : ∀ n : ℕ, 1 < n → ∃ a b c d : ℕ, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d := by
  sorry

end OMA.S_mo_300832
