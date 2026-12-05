import Mathlib

/-!
# A065069: first primitive indices for which `Fib(n)` is squareful

Source: https://oeis.org/A065069
Credit: @gaudinfrederic

Definition (OEIS): "Numbers n such that Fibonacci(n) is not
squarefree, but for all proper divisors k of n, Fibonacci(k) is
squarefree."

Comments (verbatim in the entry, C. R. Greathouse IV): "Terms after
a(12) are conjectures until the factorizations of F(1271), F(1273),
etc. are completed" and "Three more factorizations are needed to get
the next term: F(1423), F(1427), and F(1429). If these are each
squarefree, a(13) = 1431."

`main` states the conjectural content of the entry: each of the 41
listed indices has the defining property — `Fib(n)` is not squarefree
while `Fib(k)` is squarefree for every proper divisor `k` of `n`.

## Encoding

* `Fib` is `Nat.fib`; `k` a proper divisor of `n` is `k ∣ n ∧ k ≠ n`.
-/

namespace OMA.S_oeis_a065069

/-- The conjectural content of A065069: each listed `n` is a first
primitive index for squarefulness of Fibonacci numbers — `Fib(n)` is
not squarefree but `Fib(k)` is squarefree for every proper divisor
`k` of `n`. -/
theorem main :
    ∀ n ∈ ({6, 25, 56, 91, 110, 153, 406, 703, 752, 820, 915, 979,
      1431, 1892, 2147, 2701, 2943, 3029, 3422, 4378, 4556, 4753, 4970,
      5513, 6394, 7868, 8841, 9453, 10712, 12403, 13508, 13546, 15051,
      16256, 17030, 17267, 18023, 18721, 19503, 20827, 21206} : Finset ℕ),
      ¬ Squarefree (Nat.fib n) ∧
      ∀ k : ℕ, k ∣ n → k ≠ n → Squarefree (Nat.fib k) := by
  sorry

end OMA.S_oeis_a065069
