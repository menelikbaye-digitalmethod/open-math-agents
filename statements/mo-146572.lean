import Mathlib

/-!
# Has this curiously simple result led to any non-trivial results?

Source: https://mathoverflow.net/questions/146572
Credit: @bry789123-star

The result the post is about, stated as in the source: for all positive integers `n` and `a`,
`n ∣ φ(a ^ n - 1)`, where `φ` is Euler's totient function. For `a = 1` the argument of `φ` is
`0`, where Mathlib's totient is `0`, so the divisibility holds trivially, as the post notes.
-/

namespace OMA.S_mo_146572

theorem main : ∀ n a : ℕ, 0 < n → 0 < a → n ∣ Nat.totient (a ^ n - 1) := by
  sorry

end OMA.S_mo_146572
