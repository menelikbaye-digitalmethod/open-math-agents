import Mathlib

/-!
# Zappa-Szép products of the monoid of integers with itself

Source: https://mathoverflow.net/questions/262278
Credit: @faddat

The question: 'What are all the functions alpha, beta : N -> N satisfying the following functional
equations?
* alpha(0) = 0, beta(0) = 0
* alpha^n(m + m') = alpha^n(m) + alpha^{beta^m(n)}(m')
* beta^m(n + n') = beta^m(n) + beta^{alpha^n(m)}(n')
Here, alpha^n denotes the n-fold composition of alpha. So far I have only found the following
solutions:
1) alpha(n) = n, beta(n) = p n, where p in N
2) alpha(n) = p n, beta(n) = n, where p in N
3) alpha(n) = beta(n) = max(n - 1, 0)
I am not even sure if there are more solutions.'

We formalise the precise yes/no point raised: are there more solutions than the three listed
families? The statement below says YES: there exist `α β : ℕ → ℕ` satisfying all the functional
equations (for all natural numbers `n, m, m', n'`) that are not of the form 1), not of the form 2)
and not equal to 3).

Conventions: `ℕ` contains `0`; the `n`-fold composition `alpha^n` is `α^[n]` (`Nat.iterate`), so
`α^[0]` is the identity; `max(n - 1, 0)` is the truncated predecessor `n - 1` on `ℕ`.
-/

namespace OMA.S_mo_262278

/-- There is a solution `(α, β)` of the Zappa-Szép functional equations on `ℕ` outside the three
families found in the question. -/
theorem main : ∃ α β : ℕ → ℕ, α 0 = 0 ∧ β 0 = 0 ∧
    (∀ n m m' : ℕ, α^[n] (m + m') = α^[n] m + α^[β^[m] n] m') ∧
    (∀ m n n' : ℕ, β^[m] (n + n') = β^[m] n + β^[α^[n] m] n') ∧
    (¬ ∃ p : ℕ, (∀ n, α n = n) ∧ (∀ n, β n = p * n)) ∧
    (¬ ∃ p : ℕ, (∀ n, α n = p * n) ∧ (∀ n, β n = n)) ∧
    (¬ ((∀ n, α n = n - 1) ∧ (∀ n, β n = n - 1))) := by
  sorry

end OMA.S_mo_262278
