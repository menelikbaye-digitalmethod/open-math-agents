import Mathlib

/-!
# OEIS A240825: mortality of the meta-Fibonacci sequences f(i) = f(i-f(i-k)) + f(i-f(i-n))

Source: https://oeis.org/A240825
Credit: Sudharsan Rajendiran

T(n,k) (n >= 1, 1 <= k <= n) is the index of the first nonexisting term of the meta-Fibonacci
sequence with f(i) = i for i <= n and thereafter f(i) = f(i - f(i-k)) + f(i - f(i-n)), or 0 if
that sequence is infinite (immortal). Hofstadter conjectures that T(n,k) = 0, i.e. the sequence
is immortal, iff n = 2k or n = 4k. We state this conjecture.

Conventions: indices start at 1. A term f(i) with i > n exists iff f(i-k) and f(i-n) exist and the
indices i - f(i-k) and i - f(i-n) lie in 1..i-1 (so they refer to earlier terms). Hence the
sequence is immortal iff there is a function f on the positive integers with f(i) = i for
1 <= i <= n and, for every i > n, 1 <= f(i-k) < i, 1 <= f(i-n) < i and
f(i) = f(i - f(i-k)) + f(i - f(i-n)); such an f is then unique.
-/

namespace OMA.S_oeis_a240825

/-- The meta-Fibonacci sequence for (n, k) is immortal (T(n,k) = 0). -/
def Immortal (n k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ n → f i = i) ∧
    ∀ i, n < i → 1 ≤ f (i - k) ∧ f (i - k) < i ∧ 1 ≤ f (i - n) ∧ f (i - n) < i ∧
      f i = f (i - f (i - k)) + f (i - f (i - n))

theorem main :
    ∀ n k : ℕ, 1 ≤ k → k ≤ n → (Immortal n k ↔ n = 2 * k ∨ n = 4 * k) := by
  sorry

end OMA.S_oeis_a240825
