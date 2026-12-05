import Mathlib

/-!
# Partial sums of the remainders of a positive integer

Source: https://mathoverflow.net/questions/212611

For a cutoff b, all divisors k from floor(N/(q+1))+1 through b have the same
quotient q=floor(N/b). The recursion adds this entire arithmetic progression
of remainders in one step. Each distinct quotient takes one step, and there
are at most twice the square root of N plus one such quotients. Scaling by
two avoids dividing each arithmetic progression by two. Fuel i suffices.
-/
namespace OMA.S_mo_212611

def twiceRemainders (N : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 0
  | f + 1, b =>
    if b = 0 then 0 else
      let q := N / b
      let a := N / (q + 1)
      twiceRemainders N f a + 2 * N * ((b : ℤ) - a) -
        q * ((b : ℤ) * (b + 1) - (a : ℤ) * (a + 1))

theorem main : ∀ N i : ℕ, 1 ≤ N → i ≤ N →
    twiceRemainders N i i = 2 * ∑ k ∈ Finset.range i, ((N % (k+1) : ℕ) : ℤ) := by
  sorry

end OMA.S_mo_212611
