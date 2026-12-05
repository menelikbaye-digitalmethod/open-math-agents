import Mathlib

/-!
# A235450: a strong divisibility sequence associated with the algebraic integer 2 + 3*sqrt(3)

Source: https://oeis.org/A235450
Credit: @LordMike

Let alpha be an algebraic integer and define a sequence of integers a(n) by the condition
a(n) = max {integer d : alpha^n == 1 (mod d)}. Silverman shows that a(n) is a strong divisibility
sequence, that is, gcd(a(n), a(m)) = a(gcd(n, m)) for all n and m in N; in particular, if n divides m
then a(n) divides a(m). For the present sequence we take alpha = 2 + 3*sqrt(3).

(Proved: Silverman 2006, "Divisibility sequences and powers of algebraic integers".)

Reading used here: congruence is in `ℤ[√3]` (`Zsqrtd 3`, with `⟨2, 3⟩ = 2 + 3√3`), d ranges over
natural numbers, a(n) = sSup of those d (nonempty and bounded for n ≥ 1; offset 1). The claim is
stated for n, m ≥ 1 so that the junk value a(0) = sSup ℕ = 0 never enters.
-/

namespace OMA.S_oeis_a235450

/-- `a n` is the largest natural `d` with `(2 + 3√3)^n ≡ 1 (mod d)` in `ℤ[√3]`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {d : ℕ | (d : Zsqrtd 3) ∣ (⟨2, 3⟩ : Zsqrtd 3) ^ n - 1}

theorem main : ∀ n m : ℕ, 0 < n → 0 < m → Nat.gcd (a n) (a m) = a (Nat.gcd n m) := by
  sorry

end OMA.S_oeis_a235450
