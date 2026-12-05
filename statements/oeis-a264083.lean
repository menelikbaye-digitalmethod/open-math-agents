import Mathlib

/-!
# A264083: Number of orthogonal 3 X 3 matrices over the ring Z/nZ.

Source: https://oeis.org/A264083
Credit: @Squee451

Data (offset 1): 1, 6, 48, 384, 240, 288, 672, 6144, 1296, 1440, 2640, 18432, 4368, 4032, ...

The entry's formula section has two conjectures of Robert Israel, Dec 16 2015:
"a(2^k) = 12*8^k for k >= 3. For odd primes p, a(p^k) = a(p)*p^(3k-3) for k>=1."
This statement is the second one, in full: for odd primes p, a(p^k) = a(p)*p^(3k-3) for k >= 1.
(In the data: a(9) = 1296 = 48 * 27 = a(3) * 3^3.) The first conjecture, about powers of 2, is
not part of this statement.

Conventions.
* As in the entry's comment, a matrix `M` over `Z/nZ` is orthogonal when `M * transpose(M)` is the
  identity; `a n` is the number of such 3 X 3 matrices over `ZMod n` (`Nat.card` of the set, which
  is finite for `n ≥ 1`; only `n = p^k ≥ 3` occurs).
* For `k ≥ 1` the natural subtraction in `3 * k - 3` is the ordinary one.
-/

namespace OMA.S_oeis_a264083

/-- The number of orthogonal 3 × 3 matrices over `ZMod n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin 3) (Fin 3) (ZMod n) // M * M.transpose = 1}

theorem main : ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ k : ℕ, 1 ≤ k →
    a (p ^ k) = a p * p ^ (3 * k - 3) := by
  sorry

end OMA.S_oeis_a264083
