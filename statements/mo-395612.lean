import Mathlib

/-!
# For R a ring, if x^n = x for all x ∈ R then R is commutative

Source: https://mathoverflow.net/questions/395612
Credit: @Andyi955

The question asks how to prove the classical theorem of Jacobson: if `R` is an associative
ring and `n > 1` is a fixed natural number such that `x ^ n = x` for every `x ∈ R`, then `R`
is commutative (`∀ x y : R, x * y = y * x`).

Conventions: `R` is an associative unital ring (`Ring R`), and `n : ℕ` satisfies `1 < n`
(excluding `n = 1`, where the claim is false, and `n = 0`, where `1 = x` for all `x` makes
the claim trivial, as noted in the MathOverflow comments).
-/

namespace OMA.S_mo_395612

theorem main :
    ∀ (R : Type) [Ring R] (n : ℕ), 1 < n →
      (∀ x : R, x ^ n = x) → ∀ x y : R, x * y = y * x := by
  sorry

end OMA.S_mo_395612
