import Mathlib.Data.Int.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Ring.Int.Defs

/-!
# "Close" roots of polynomials and Pillai property

Source: https://mathoverflow.net/questions/282457
Credit: @yhay81

The question quotes Lemma 2.2 of a paper on the Pillai property of polynomial sequences: for
`f ∈ ℤ[X]` of degree `2` or `3` with leading coefficient `a_k`, put
`f̃(X) = a_k^(2k-2) ∏_{i ≠ j} (X - (αᵢ - αⱼ))`, where the `αᵢ` are the roots of `f`. If
`p ∣ f̃(r)` for a prime `p ∤ 6 a_k` and a positive integer `r`, then there is an integer `n`
with `f(n) ≡ f(n + r) ≡ 0 (mod p)`.

The degree `2` case is stated here. For `f(X) = a X² + b X + c` with `a ≠ 0` one has
`f̃(X) = a² (X - (α₁ - α₂)) (X - (α₂ - α₁)) = a² X² - (b² - 4ac)`, so the hypothesis
`p ∣ f̃(r)` is written as `p ∣ a² r² - (b² - 4ac)`, without the roots. The statement is
given for every integer `r`, not only positive ones.

Not stated here: the degree `3` case of the lemma, and the question itself (whether the lemma,
and so the Pillai property of `f(n)`, extends to higher degree).
-/

namespace OMA.S_mo_282457

/-- Lemma 2.2 in degree `2`: if `p ∤ 6a` is prime and `p ∣ a² r² - (b² - 4ac)`, then some
integer `n` has `f(n) ≡ f(n + r) ≡ 0 (mod p)`, where `f(X) = a X² + b X + c`. -/
theorem main :
    ∀ (a b c r : ℤ) (p : ℕ), p.Prime → a ≠ 0 → ¬ (p : ℤ) ∣ 6 * a →
      (p : ℤ) ∣ a ^ 2 * r ^ 2 - (b ^ 2 - 4 * a * c) →
        ∃ n : ℤ, (p : ℤ) ∣ a * n ^ 2 + b * n + c ∧
          (p : ℤ) ∣ a * (n + r) ^ 2 + b * (n + r) + c := by
  sorry

end OMA.S_mo_282457
