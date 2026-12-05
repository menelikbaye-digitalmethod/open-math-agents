import Mathlib

/-!
# Are there at least one of a, b, c, a+b, b+c, c+a have h(P) <= 3?

Source: https://mathoverflow.net/questions/343067
Credit: @JeremyDevs

Question (MathOverflow 343067, 2019). Given a positive integer `P > 1` with prime factorization
`P = p_1^{a_1} ⋯ p_k^{a_k}`, define `h(1) = 1` and `h(P) = min(a_1, ..., a_k)`. Is the following
property true or false? Let `a, b, c` be three positive integers with
`gcd(a,b) = gcd(b,c) = gcd(c,a) = 1`; then at least one of `a, b, c, a+b, b+c, c+a` has
`h(P) ≤ 3`.

`main` states that the property is true.

Conventions:
* `h P` is the minimum of `P.factorization p` over `p ∈ P.primeFactors` when that set is
  nonempty, and `1` otherwise (so `h 1 = 1` as in the source; `h 0 = 1` is not used).
-/

namespace OMA.S_mo_343067

/-- The least exponent in the prime factorization of `P`, with `h 1 = 1`. -/
noncomputable def h (P : ℕ) : ℕ :=
  if hP : P.primeFactors.Nonempty then P.primeFactors.inf' hP P.factorization else 1

/-- For pairwise coprime positive integers `a, b, c`, at least one of `a, b, c, a+b, b+c, c+a`
has least prime exponent at most `3`. -/
theorem main : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    Nat.gcd a b = 1 → Nat.gcd b c = 1 → Nat.gcd c a = 1 →
    h a ≤ 3 ∨ h b ≤ 3 ∨ h c ≤ 3 ∨ h (a + b) ≤ 3 ∨ h (b + c) ≤ 3 ∨ h (c + a) ≤ 3 := by
  sorry

end OMA.S_mo_343067
