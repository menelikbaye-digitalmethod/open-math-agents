import Mathlib

/-!
# Is there a Carmichael number n satisfying sigma(n) = 0 (mod n+1)?

Source: https://mathoverflow.net/questions/491669
Credit: @JeremyDevs

Question (MathOverflow 491669, 2025). Is there a Carmichael number `n` satisfying
`σ(n) ≡ 0 (mod n+1)`? Motivation: a positive integer `n` satisfies both `n ≡ 1 (mod φ(n))` and
`σ(n) ≡ 0 (mod n+1)` iff `n` is prime; this remains true with the first condition replaced by
"`a^{n-1} ≡ 1 (mod n)` for every `a` prime to `n`" if and only if the answer to the question is
negative.

`main` states that there is no such Carmichael number.

Conventions:
* A Carmichael number is a composite `n > 1` with `a^(n-1) ≡ 1 (mod n)` for all `a` coprime to
  `n`; `σ` is `ArithmeticFunction.sigma 1`.
-/

namespace OMA.S_mo_491669

/-- No Carmichael number `n` satisfies `n + 1 ∣ σ(n)`. -/
theorem main : ¬ ∃ n : ℕ, 1 < n ∧ ¬ n.Prime ∧
    (∀ a : ℕ, Nat.Coprime a n → a ^ (n - 1) ≡ 1 [MOD n]) ∧
    (n + 1) ∣ ArithmeticFunction.sigma 1 n := by
  sorry

end OMA.S_mo_491669
