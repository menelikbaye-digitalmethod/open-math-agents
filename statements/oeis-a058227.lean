import Mathlib

/-!
# A058227: closed form and recurrence for edges in paths of optimal degree-4 graphs

Source: https://oeis.org/A058227 (OEIS Foundation, CC BY-SA 4.0).
Credit: @mbilenko03

Offset `1`, data `4, 28, 112, 352, 972, 2484, 6040, 14200`.

The entry counts edges in all simple paths connecting any node with all the remaining ones in
optimal graphs of degree `4` (with `2 d^2 + 2 d + 1` nodes, `d` the diameter). Its formula section
gives `a(n) = d(V) * Sum_{k=1..d(G)} k*(2^k-1)` with graph degree `d(V) = 4` and diameter
`d(G)`; the `n`-th term is the graph of diameter `n` (the example `a(5) = 4*(1+2*3+3*7+4*15+5*31)`).
We take this formula, `a(n) = 4 * Sum_{k=1..n} k*(2^k-1)`, as the definition; it reproduces the
data (`a(0) = 0` is the empty sum).

Conjectures (Sean A. Irvine, Jul 29 2022): `a(n) = (8n-8)*2^n - 2n^2 - 2n + 8`, and
`a(n) = a(n-1) + 4n*(2^n-1)` with `a(0) = 0`.
-/

namespace OMA.S_oeis_a058227

/-- The entry's formula with degree `4` and diameter `n`. -/
def a (n : ℕ) : ℕ := 4 * ∑ k ∈ Finset.Icc 1 n, k * (2 ^ k - 1)

/-- Irvine's closed form and recurrence. -/
theorem main : (∀ n : ℕ, (a n : ℤ) = (8 * n - 8) * 2 ^ n - 2 * n ^ 2 - 2 * n + 8) ∧
    a 0 = 0 ∧ ∀ n : ℕ, 1 ≤ n → a n = a (n - 1) + 4 * n * (2 ^ n - 1) := by
  sorry

end OMA.S_oeis_a058227
