import Mathlib

/-!
# A230368: a strong divisibility sequence associated with the algebraic integer 1 + i

Source: https://oeis.org/A230368
Credit: @LordMike

Let alpha be an algebraic integer and define a sequence of integers a(n) by the condition
a(n) = max {integer d : alpha^n == 1 (mod d)}. Silverman shows that a(n) is a strong divisibility
sequence, that is gcd(a(n), a(m)) = a(gcd(n, m)) for all n and m in N; in particular, if n divides m
then a(n) divides a(m). For the present sequence we take alpha = 1 + i.
Formula: a(4*n) = |(-4)^n - 1| otherwise a(n) = 1.

(Proved, elementary: (1+i)^4 = -4 and Silverman 2006, "Divisibility sequences and powers of
algebraic integers".)

Reading used here: congruence is in the Gaussian integers `ℤ[i]` (`⟨1, 1⟩ = 1 + i`), d ranges over
natural numbers, a(n) = sSup of those d (nonempty and bounded for n ≥ 1; offset 1). The explicit
formula is stated: a(4n) = |(-4)^n - 1| for n ≥ 1, and a(n) = 1 when 4 does not divide n. Both
parts are for n ≥ 1 so that the junk value a(0) = sSup ℕ = 0 never enters.
-/

namespace OMA.S_oeis_a230368

/-- `a n` is the largest natural `d` with `(1 + i)^n ≡ 1 (mod d)` in `ℤ[i]`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {d : ℕ | (d : GaussianInt) ∣ (⟨1, 1⟩ : GaussianInt) ^ n - 1}

theorem main : (∀ n : ℕ, 0 < n → a (4 * n) = ((-4 : ℤ) ^ n - 1).natAbs) ∧
    (∀ n : ℕ, 0 < n → ¬ 4 ∣ n → a n = 1) := by
  sorry

end OMA.S_oeis_a230368
