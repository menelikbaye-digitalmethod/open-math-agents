import Mathlib

/-!
# OEIS A240821: Lifetimes of the meta-Fibonacci sequences f(i) = f(i - f(i-k)) + f(i - f(i-n))

Source: https://oeis.org/A240821
Credit: Sudharsan Rajendiran

A240821 is the triangle `T(n, k)` (`n ≥ 1`, `1 ≤ k ≤ n`) giving the length (lifetime) of the
meta-Fibonacci sequence with `f(i) = i` for `i ≤ n` and `f(i) = f(i - f(i-k)) + f(i - f(i-n))`, if
that sequence is only defined for finitely many terms, or `0` if the sequence is infinite. The
zero entries are only conjectural: Hofstadter conjectures that `T(n, k) = 0` (the sequence is
immortal) if and only if `n = 2k` or `n = 4k`. We state this conjecture.

Conventions: the sequence is indexed from `1`; a term `f(i)` with `i > n` is defined when both
indices `i - f(i-k)` and `i - f(i-n)` are at least `1`, that is, when `f(i-k) < i` and
`f(i-n) < i` (all defined terms are positive, so these indices are below `i`). The sequence is
immortal when every term is defined; equivalently, there is a function `f : ℕ → ℕ` satisfying the
initial conditions and, for every `i > n`, both index conditions and the recurrence (the value
`f 0` is irrelevant). Such an `f` is determined on `i ≥ 1` by strong induction.
-/

namespace OMA.S_oeis_a240821

/-- The meta-Fibonacci sequence with parameters `n`, `k` is defined for all indices `i ≥ 1`. -/
def Immortal (n k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ n → f i = i) ∧
    ∀ i, n < i → f (i - k) < i ∧ f (i - n) < i ∧ f i = f (i - f (i - k)) + f (i - f (i - n))

theorem main : ∀ n k : ℕ, 1 ≤ k → k ≤ n → (Immortal n k ↔ n = 2 * k ∨ n = 4 * k) := by
  sorry

end OMA.S_oeis_a240821
