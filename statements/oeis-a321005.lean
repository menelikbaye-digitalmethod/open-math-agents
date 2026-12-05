import Mathlib

/-!
# OEIS A321005: pairs of primes below prime(n) with product 1 mod prime(n)

Source: https://oeis.org/A321005
Credit: Sudharsan Rajendiran

Let `p = prime(n)`; A321005(n) is the number of pairs of primes `(i, j)` with `i < j < p` such
that `i*j = 1 (mod p)`. Karl Love observed (via David James Sycamore, Nov 2018) that it appears
that `a(n) ~ Li(p)^2/(2*p)`, and N. J. A. Sloane conjectured (Nov 2018) that
`a(n) ~ (n-4)/(2*log(n)) ~ Pi(n)/2`. We state all three asymptotic equivalences as a conjunction.
The vaguer observation on bounded residuals (with minor exceptions) is not included.

Conventions: offset 1, `prime(n) = Nat.nth Nat.Prime (n - 1)` (the value at `n = 0` is irrelevant
for the asymptotics). `Li(x)` is the offset logarithmic integral `integral from 2 to x of dt/log t`
(it differs from `li(x)` by a constant, which does not affect the asymptotics). `Pi(n)` is
`Nat.primeCounting n`. Asymptotic equivalence is `Asymptotics.IsEquivalent Filter.atTop`.
-/

namespace OMA.S_oeis_a321005

/-- The `n`-th prime (offset 1). -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A321005(n): the number of pairs of primes `i < j < prime(n)` with `i*j = 1 (mod prime(n))`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.range (prime n) ×ˢ Finset.range (prime n)).filter (fun ij : ℕ × ℕ =>
    ij.1.Prime ∧ ij.2.Prime ∧ ij.1 < ij.2 ∧ (ij.1 * ij.2) % prime n = 1)).card

/-- The offset logarithmic integral `Li(x) = integral from 2 to x of dt/log t`. -/
noncomputable def Li (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

/-- Conjectures: `a(n) ~ Li(p)^2/(2p)` with `p = prime(n)`, `a(n) ~ (n-4)/(2 log n)` and
`a(n) ~ Pi(n)/2`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => Li (prime n : ℝ) ^ 2 / (2 * (prime n : ℝ))) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => ((n : ℝ) - 4) / (2 * Real.log n)) ∧
      Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
        (fun n : ℕ => (Nat.primeCounting n : ℝ) / 2) := by
  sorry

end OMA.S_oeis_a321005
