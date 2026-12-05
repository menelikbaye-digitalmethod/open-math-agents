import Mathlib

/-!
# A323274: Kimberling's conjectures on the ratios b(n) = a(n)/a(n+1) fail at n = 4

Source: https://oeis.org/A323274
Credit: @ivillar

Status: false as stated (counterexample n = 4: b(4) = a(4)/a(5) = 101/620 < 5 = n + 1); kept as
the target of a disproof.

A323274 (offset 0): a(n) = ceiling(1/(e - 1/0! - 1/1! - 1/2! - ... - 1/n!));
data 1, 2, 5, 20, 101, 620, 4420, 35894, 326946, ...

Conjectures (Clark Kimberling, Jan 11 2019, in a comment of the entry): let b(n) = a(n)/a(n+1).
If n > 3, then n+1 < b(n) < n+2 and 0 < b(n+1)-b(n) < 1.

As written, b(n) = a(n)/a(n+1) <= 1 since a is increasing, so the first inequality fails for every
n > 3. The data rule out the two evident corrections as well: with b(n) = a(n+1)/a(n) one gets
b(4) = 620/101 > 6 = n + 2, and with b(n) = a(n)/a(n-1) the first inequality holds on the data
but b(5) - b(4) = 620/101 - 101/20 > 1. `main` is the conjecture exactly as written.

Formalization: a(n) is the integer ceiling of 1/(e - Sum_{k=0..n} 1/k!) over the reals, and b(n)
is the real quotient a(n)/a(n+1).
-/

namespace OMA.S_oeis_a323274

/-- A323274(n) = ceiling(1/(e - 1/0! - 1/1! - ... - 1/n!)). -/
noncomputable def a (n : ℕ) : ℤ :=
  ⌈1 / (Real.exp 1 - ∑ k ∈ Finset.range (n + 1), 1 / (k.factorial : ℝ))⌉

/-- b(n) = a(n)/a(n+1), as defined in the comment. -/
noncomputable def b (n : ℕ) : ℝ := (a n : ℝ) / (a (n + 1) : ℝ)

/-- Kimberling's conjectures as stated: for n > 3, n+1 < b(n) < n+2 and 0 < b(n+1)-b(n) < 1. -/
theorem main : ∀ n : ℕ, 3 < n →
    ((n : ℝ) + 1 < b n ∧ b n < (n : ℝ) + 2) ∧ (0 < b (n + 1) - b n ∧ b (n + 1) - b n < 1) := by
  sorry

end OMA.S_oeis_a323274
