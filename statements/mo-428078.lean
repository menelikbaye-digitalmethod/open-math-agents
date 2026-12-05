import Mathlib

/-!
# Lower bounding the number of Galois radii of an integer

Source: https://mathoverflow.net/questions/428078

The source calls `r > 0` a *Galois radius* of an integer `n` if `n - r = p ^ a` and
`n + r = q ^ b` with `p`, `q` prime and `a`, `b` positive, and a *primality radius* of `n` if
moreover `a = b = 1` (so `n - r` and `n + r` are both prime). `N_Gal(n)` is the number of
Galois radii of `n`. The question asks whether proving `N_Gal(n) > f(n)`, where
`f(n) = ∑_{p ≤ √n} ⌊log n / log p⌋`, is enough to deduce that `n` has a primality radius.
The edit of 15 August 2022 rewrites `f(n) = ∑_{p^i ≤ n, p ≤ √n, i ≥ 1} 1`, sets
`g(n) = ∑_{n ≤ p^i ≤ 2n, p ≤ √(2n), i ≥ 1} 1`, and says that it would suffice to prove
`f(n) + g(n) < N_Gal(n)` to ensure the existence of a Galois radius of `n` which is a
primality radius of `n`.

Claim formalized (`main`): for every `n`, `f(n) + g(n) < N_Gal(n)` implies that `n` has a
primality radius. This is the criterion stated in the edit of 15 August 2022 (the later edits
of the question also work with both `f` and `g`). The criterion with `f` alone, as displayed
in the first paragraph of the question, is not valid for every `n`: for `n = 3` one has
`f(3) = 0` and exactly one Galois radius, `r = 1` (`2 = 2 ^ 1`, `4 = 2 ^ 2`), but `4` is not
prime, so `3` has no primality radius. By computation `n = 3` is its only failure for
`n ≤ 20000`. In `f(n) + g(n)`, the term `f` bounds the possible values `n - r = p ^ a` with
`a ≥ 2` (prime powers below `n`) and the term `g` bounds the possible values `n + r = q ^ b`
with `b ≥ 2` (prime powers in `(n, 2n)`); `f` alone does not account for the latter.
Not formalized: the asymptotic ZVG conjecture and the min/max symmetry hypothesis of the
later edits, which are only vaguely specified.

Conventions.
* `n` is a natural number. For `n ≤ 0` there is no Galois radius, because `n - r < 0` is not
  a prime power, so nothing is lost.
* `r` is a positive natural number. The equations `n - r = p ^ a` and `n + r = q ^ b` are
  stated over `ℤ`, so there is no truncated subtraction. `p`, `q` are primes and the
  exponents `a`, `b`, `i` are positive.
* A primality radius is a Galois radius with `a = b = 1`.
* `N_Gal(n)`, `f(n)`, `g(n)` are cardinalities (`Set.encard`, valued in `ℕ∞`, so there is no
  junk value for infinite sets; all the sets here are finite). `f(n)` counts the pairs
  `(p, i)` with `p` prime, `i ≥ 1`, `p ^ i ≤ n` and `p ≤ √n` (real square root), one term
  of the sum for each pair. `g(n)` counts the pairs with `n ≤ p ^ i ≤ 2n` and `p ≤ √(2n)`.
  Both use the closed ranges of the displayed formulas of the edit (the closing remark of the
  question writes the ranges as open intervals; open ranges count at most as many terms, so
  the hypothesis would be weaker and the claim stronger).
-/

namespace OMA.S_mo_428078

/-- `r` is a Galois radius of `n` with exponents `a` and `b`: `r > 0`, and `n - r = p ^ a`
and `n + r = q ^ b` for some primes `p` and `q` (the equations are over `ℤ`). -/
def IsGaloisRadiusWith (n r a b : ℕ) : Prop :=
  0 < r ∧ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (n : ℤ) - r = (p : ℤ) ^ a ∧ (n : ℤ) + r = (q : ℤ) ^ b

/-- `r` is a Galois radius of `n`: it is one with some positive exponents `a` and `b`. -/
def IsGaloisRadius (n r : ℕ) : Prop :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ IsGaloisRadiusWith n r a b

/-- A primality radius of `n` is a Galois radius with `a = b = 1`, that is, `n - r` and `n + r`
are both prime. -/
def IsPrimalityRadius (n r : ℕ) : Prop :=
  IsGaloisRadiusWith n r 1 1

/-- `N_Gal(n)`, the number of Galois radii of `n`. -/
noncomputable def NGal (n : ℕ) : ℕ∞ :=
  {r : ℕ | IsGaloisRadius n r}.encard

/-- `f(n) = ∑_{p^i ≤ n, p ≤ √n, i ≥ 1} 1`, the number of pairs `(p, i)` with `p` prime,
`i ≥ 1`, `p ^ i ≤ n` and `p ≤ √n`. -/
noncomputable def f (n : ℕ) : ℕ∞ :=
  {(p, i) : ℕ × ℕ | p.Prime ∧ 1 ≤ i ∧ p ^ i ≤ n ∧ (p : ℝ) ≤ Real.sqrt n}.encard

/-- `g(n) = ∑_{n ≤ p^i ≤ 2n, p ≤ √(2n), i ≥ 1} 1`, the number of pairs `(p, i)` with `p` prime,
`i ≥ 1`, `n ≤ p ^ i ≤ 2n` and `p ≤ √(2n)`. -/
noncomputable def g (n : ℕ) : ℕ∞ :=
  {(p, i) : ℕ × ℕ |
    p.Prime ∧ 1 ≤ i ∧ n ≤ p ^ i ∧ p ^ i ≤ 2 * n ∧ (p : ℝ) ≤ Real.sqrt (2 * n)}.encard

theorem main : ∀ n : ℕ, f n + g n < NGal n → ∃ r : ℕ, IsPrimalityRadius n r := by
  sorry

end OMA.S_mo_428078
