import Mathlib

/-!
# A308482: composites `c` with `T_{c-1} ≡ (c/3)·3^(c-1) (mod c)`

Source: https://oeis.org/A308482
Credit: @TKainZero

A308482 lists the composites `c` such that `T_{c-1} ≡ (c/3)·3^(c-1) (mod c)`, where `T_i` is the
`i`-th central trinomial coefficient (A002426) and `(c/3)` is the Kronecker symbol. All primes
`p > 3` satisfy the analogous congruence modulo `p^2` (Cao–Sun 2015, Theorem 1.1 (i)). The entry
asks:

*Up to 9000, 189 is the only composite satisfying the congruence modulo c^2. Do any other such
composites exist?*

`main` states the expected answer: no, i.e. a composite `c` satisfies
`T_{c-1} ≡ (c/3)·3^(c-1) (mod c^2)` exactly when `c = 189`.

Conventions:
* `T n = ∑_{k} C(n, 2k)·C(2k, k)` is the coefficient of `x^n` in `(1 + x + x^2)^n` (A002426).
* "Composite" means `1 < c` and `c` not prime.
* The Kronecker symbol `(c/3)` is `jacobiSym c 3` (the denominator 3 is an odd prime, where the
  Kronecker, Jacobi and Legendre symbols agree).
-/

namespace OMA.S_oeis_a308482

/-- The central trinomial coefficient `T n` (A002426): `T 0, T 1, ... = 1, 1, 3, 7, 19, 51, ...`. -/
def T (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose (2 * k) * (2 * k).choose k

/-- 189 is the only composite `c` with `T_{c-1} ≡ (c/3)·3^(c-1) (mod c^2)`. -/
theorem main : ∀ c : ℕ, 1 < c → ¬ c.Prime →
    (((T (c - 1) : ℕ) : ℤ) ≡ jacobiSym (c : ℤ) 3 * 3 ^ (c - 1) [ZMOD (c : ℤ) ^ 2] ↔ c = 189) := by
  sorry

end OMA.S_oeis_a308482
