import Mathlib

/-!
# A263325: `sigma(n) * pi(n^2)`.

Source: https://oeis.org/A263325
Name: `a(n) = sigma(n) * pi(n^2)`, where `sigma(n)` is the sum of all positive
divisors of `n`, and `pi(x)` is the number of primes not exceeding `x`.

Conjecture (i): all the terms of this sequence are pairwise distinct.
The OEIS entry notes that the terms `a(n)` for `1 <= n <= 4*10^5` were verified
to be pairwise distinct.  Since `a(1) = sigma(1)*pi(1) = 0`, the natural
statement is for indices at least `1`; this translation restricts to those.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The formula was simulated independently and reproduces the listed terms
`0, 6, 16, 42, 54, 132, ...`, and direct search found no collision among the
values `a(n)` for `1 <= n <= 5000`.  The body stays `sorry`; a person reviews
the translation before merging.
-/

namespace OMA.S_oeis_a263325

/-- `sigmaFun n` is the sum of all positive divisors of `n`. -/
def sigmaFun (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter (fun d => n % d = 0)).sum id

/-- `primeCount x` is the number of primes not exceeding `x`. -/
def primeCount (x : ℕ) : ℕ :=
  ((Finset.Icc 0 x).filter (fun p => Nat.Prime p)).card

/-- `a263325 n` is `sigma(n) * pi(n^2)`. -/
def a263325 (n : ℕ) : ℕ :=
  sigmaFun n * primeCount (n ^ 2)

/-- Conjecture: the terms with index at least `1` are pairwise distinct. -/
theorem main :
    ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → a263325 m = a263325 n → m = n := by
  sorry

end OMA.S_oeis_a263325
