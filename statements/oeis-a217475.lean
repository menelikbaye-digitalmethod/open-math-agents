import Mathlib

/-!
# OEIS A217475: coefficients of polynomials in a Melham conjecture

Source: https://oeis.org/A217475
Credit: Sudharsan Rajendiran

A217475 lists the coefficients `a(m,l) = [x^l] P(2m-1, x)` of the integer polynomials `P(2m-1, x)`
of degree `2m-1` appearing in a conjecture of R. S. Melham (eq. 2.7 of the reference in the entry):
for `m ≥ 1` and all `n ≥ 0`,
`L(1) L(3) ... L(2m+1) * Sum_{k=0..n} F(2k)^(2m+1) = (F(2n+1) - 1)^2 * P(2m-1, F(2n+1))`,
where `F` are the Fibonacci numbers and `L` the Lucas numbers. The entry verifies it for
`m = 1..7`. We state the conjecture: for every `m ≥ 1` there is an integer polynomial `P` of
degree `2m-1` with this property for all `n`.

Conventions: the entry writes the Lucas factor as `sum(L(2*i+1), i=0..m)`, but Melham's identity
(and the tabulated coefficients, checked numerically for `m = 1..4`, `n = 0..7`) uses the product
`Prod_{i=0..m} L(2i+1)`, which is what we state. `F = Nat.fib`; `L` is defined by
`L(0) = 2`, `L(1) = 1`, `L(n+2) = L(n+1) + L(n)`.
-/

namespace OMA.S_oeis_a217475

/-- The Lucas numbers A000032: `L(0) = 2`, `L(1) = 1`, `L(n+2) = L(n+1) + L(n)`. -/
def lucas : ℕ → ℤ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- Melham's conjecture: for `m ≥ 1` there is an integer polynomial `P` of degree `2m-1` with
`Prod_{i=0..m} L(2i+1) * Sum_{k=0..n} F(2k)^(2m+1) = (F(2n+1) - 1)^2 * P(F(2n+1))` for all `n`. -/
theorem main :
    ∀ m : ℕ, 1 ≤ m → ∃ P : Polynomial ℤ, P.natDegree = 2 * m - 1 ∧
      ∀ n : ℕ, (∏ i ∈ Finset.range (m + 1), lucas (2 * i + 1)) *
          ∑ k ∈ Finset.range (n + 1), (Nat.fib (2 * k) : ℤ) ^ (2 * m + 1) =
        ((Nat.fib (2 * n + 1) : ℤ) - 1) ^ 2 * P.eval (Nat.fib (2 * n + 1) : ℤ) := by
  sorry

end OMA.S_oeis_a217475
