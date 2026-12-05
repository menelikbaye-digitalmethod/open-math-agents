import Mathlib

/-!
# Location of the first digit p - 1 in the base-p expansion: the examples of the question

Question: for a natural number x and a prime p, f(x, p) is the position (counted from the least
significant digit, starting at 0) where the digit p - 1 first appears in the base-p expansion of
x, and f(x, p) = -infinity if that digit does not occur. The asker gives the examples
f((122)_3, 3) = 0, f((561603)_7, 7) = 2, f((123)_5, 5) = -infinity and
f((651634316331)_7, 7) = 3, and then asks for a proof of a statement about xor-sums of powers of 2.

Formalized here: the function f (with `none` standing for -infinity, as the first index of the
digit p - 1 in `Nat.digits p x`, which lists digits from the least significant one) and exactly
these four examples. The xor statement of the question is NOT formalized.

Source: https://mathoverflow.net/questions/97280
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_97280

/-- Position of the first digit `p - 1` in the base-`p` expansion of `x` (`none` = -infinity). -/
def f (x p : ℕ) : Option ℕ := (Nat.digits p x).findIdx? (fun d => d == p - 1)

theorem main :
    f (Nat.ofDigits 3 [2, 2, 1]) 3 = some 0 ∧
    f (Nat.ofDigits 7 [3, 0, 6, 1, 6, 5]) 7 = some 2 ∧
    f (Nat.ofDigits 5 [3, 2, 1]) 5 = none ∧
    f (Nat.ofDigits 7 [1, 3, 3, 6, 1, 3, 4, 3, 6, 1, 5, 6]) 7 = some 3 := by sorry

end OMA.S_mo_97280
