import Mathlib

/-!
# OEIS A245690: smallest divisor above the least prime non-divisor, reduced mod that prime

Source: https://oeis.org/A245690
Credit: Sudharsan Rajendiran

For `n ≥ 3` let `p(n)` = A053669(n) be the smallest prime not dividing `n` and let A245689(n) be
the smallest divisor of `n` greater than `p(n)`. Then A245690(n) = A245689(n) mod A053669(n).

K. Spage (Jul 2014) conjectured: let `f(x)` be the value of `n` at the first occurrence of
`a(n) = x`. Then `f(x)` for `x > 2` is always a primorial number (A002110), and subsequent values
of `a(n) = x` occur at multiples of `f(x)`.

Formalization: `f(x)` is the least `n ≥ 3` with `a(n) = x` (expressed with `IsLeast`, so the claim
is about every `x > 2` that occurs); being a primorial means `f(x) = primorial m` for some `m`
(Mathlib's `primorial m` is the product of the primes `≤ m`, so its values are exactly the
A002110 terms); every `n ≥ 3` with `a(n) = x` is a multiple of `f(x)`. Only this main conjecture
is stated, not the more detailed seems-to-occur remarks of the entry.
-/

namespace OMA.S_oeis_a245690

/-- A053669(n): the smallest prime not dividing `n`. -/
noncomputable def lpnd (n : ℕ) : ℕ := sInf {p | p.Prime ∧ ¬ p ∣ n}

/-- A245689(n): the smallest divisor of `n` greater than A053669(n). -/
noncomputable def sdiv (n : ℕ) : ℕ := sInf {d | lpnd n < d ∧ d ∣ n}

/-- A245690(n) = A245689(n) mod A053669(n) (offset 3). -/
noncomputable def a (n : ℕ) : ℕ := sdiv n % lpnd n

theorem main : ∀ x : ℕ, 2 < x → ∀ f : ℕ, IsLeast {n | 3 ≤ n ∧ a n = x} f →
    (∃ m : ℕ, f = primorial m) ∧ ∀ n : ℕ, 3 ≤ n → a n = x → f ∣ n := by
  sorry

end OMA.S_oeis_a245690
