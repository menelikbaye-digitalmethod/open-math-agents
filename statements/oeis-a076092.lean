import Mathlib

/-
# OEIS A076092

Let `C_m(n)` be the result of applying the modified Collatz map `m` times,
where an even `x` maps to `x / 2` and an odd `x` maps to `(3 * x + 1) / 2`.
The sequence is `a(n) = n - 2 * Sum_{i = 1..n} b(i)`, where
`b(n) = (lim_{k → ∞} C_{2k}(n)) - 1`.
-/

namespace OMA.S_oeis_a076092

def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

def c (m n : ℕ) : ℕ :=
  (collatz^[m]) n

def b (n : ℕ) : ℕ :=
  (c (2 * n) n) - 1

def a (n : ℕ) : ℤ :=
  (n : ℤ) - 2 * ∑ i ∈ Finset.Icc 1 n, (b i : ℤ)

theorem main : ∀ n : ℕ, a n = (n : ℤ) - 2 * ∑ i ∈ Finset.Icc 1 n, (b i : ℤ) := by
  sorry

end OMA.S_oeis_a076092
