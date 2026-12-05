import Mathlib

/-!
# A088125: prime values of 1 + ∑ composite(k) x^k

Source: https://oeis.org/A088125
Credit: @prbuckley

Let composite(n) be the n-th composite number (4, 6, 8, 9, …) and
f(n, x) = 1 + 4x + 6x^2 + 8x^3 + 9x^4 + ⋯ + composite(n) x^n. The sequence
a(n) is the least positive x such that f(n, x) is prime, or 0 if none exists.

A comment of Robert Israel (1 Jul 2018) records that, according to
Bunyakovsky's conjecture, if f(n, X) is irreducible over the rationals then
f(n, x) is prime for infinitely many positive integers x, and that this
polynomial is irreducible for every 1 ≤ n ≤ 1800.
-/

namespace OMA.S_oeis_a088125

open Polynomial

/-- The `n`-th composite number, one-based (`composite 1 = 4`). -/
noncomputable def composite (n : ℕ) : ℕ :=
  Nat.nth (fun k => 1 < k ∧ ¬k.Prime) (n - 1)

/-- `f(n, X) = 1 + ∑_{k=1}^n composite(k) X^k`. -/
noncomputable def f (n : ℕ) : Polynomial ℤ :=
  C 1 + ∑ k ∈ Finset.Icc 1 n, C (composite k : ℤ) * X ^ k

/-- Bunyakovsky's conjecture for these polynomials: irreducibility over `ℚ`
implies infinitely many prime values at positive integers. -/
theorem main :
    ∀ n : ℕ, 0 < n →
      Irreducible ((f n).map (Int.castRingHom ℚ)) →
        {x : ℕ | 0 < x ∧ 0 < (f n).eval (x : ℤ) ∧ ((f n).eval (x : ℤ)).natAbs.Prime}.Infinite := by
  sorry

end OMA.S_oeis_a088125
