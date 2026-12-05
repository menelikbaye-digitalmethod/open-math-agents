import Mathlib

/-!
# A205532: primes at which records of A205531 and A205535 occur

Source: https://oeis.org/A205532
Credit: @rantech-za

A205535(n) is the least `y` with `0 ≤ y ≤ n` such that `Kronecker(y^2 - 4, n) = -1` and
`(x+2)^(n+1) ≡ 5 + 2y (mod n, mod x^2 - yx + 1)` and
`(x+2)^(n+1) ≡ 5 - 2y (mod n, mod x^2 + yx + 1)`, or `-1` if there is none
(the search range and the pairing of signs follow the entry's PARI code).
A205531(k) = A205535(prime(k)), and A205532 lists, in increasing order, the primes `p`
at which A205535 restricted to primes sets a strict record (the PARI program starts the
running maximum at `-1`, so `p = 2` with A205535(2) = 1 is the first term).

The double modulus `(mod n, mod f)` with monic `f` is equality of `modByMonic` remainders
in `(ZMod n)[X]`; the right-hand sides are constants, hence their own remainders.

Only prime moduli occur here. The Kronecker symbol `(D/p)` equals the Jacobi (Legendre)
symbol for odd `p`, and equals `χ₈ D` for `p = 2` (`0` for even `D`, `1` for
`D ≡ ±1 mod 8`, `-1` for `D ≡ ±3 mod 8`). Mathlib's `jacobiSym D 2` is never `-1`,
so the case `p = 2` is written out explicitly; with it A205535(2) = 1 as in the data.

A102295 lists the odd primes `p` that set strict records for the least `k ≥ 1` such that
`k` or `-k` is a quadratic nonresidue modulo `p`.

Conjecture (entry comment): `a(n) = A102295(n+1)` for `n > 4` (1-indexed), that is,
from the fifth term `1009` on, the two sequences agree with an index shift of one.
With 0-indexed `Nat.nth`, this is `nth rec k = nth A102295 (k+1)` for `k ≥ 4`.
Since `Nat.nth` of a finite set is `0` past its end, the statement also implies that
there are infinitely many records, as the conjectured identity of two infinite sequences does.
The same comment adds that the terms are also in A002224 and A096637; that observation is
separate and is not formalized here (for A002224 it follows from A102295 being A002224 with
duplicates removed and 3, 5 prepended).

Checked by an independent Python computation for primes below `6 * 10^5` (12 of the 15 DATA terms): the records
are `2, 13, 61, 109, 1009, 2689, 8089, 33049, 53881, 87481, 483289, 515761` with values
`1, 3, 5, 6, 9, 11, 15, 17, 21, 27, 29, 35` (matching A205532 and A205534), and the
A102295 records are `3, 5, 17, 73, 241, 1009, 2689, ..., 515761` (matching its data).
-/

namespace OMA.S_oeis_a205532

open Polynomial

/-- The Kronecker symbol `(D/p)` at a prime `p`: `χ₈ D` at `p = 2`, the Jacobi symbol
otherwise. -/
def kron (D : ℤ) (p : ℕ) : ℤ :=
  if p = 2 then ZMod.χ₈ (D : ZMod 8) else jacobiSym D p

/-- The test on `y` for the modulus `n`: the Kronecker condition and the two quotient
congruences, as remainder equalities in `(ZMod n)[X]`. -/
def test (n y : ℕ) : Prop :=
  kron ((y : ℤ) ^ 2 - 4) n = -1 ∧
    ((X + 2 : (ZMod n)[X]) ^ (n + 1)) %ₘ (X ^ 2 - C (y : ZMod n) * X + 1) =
      C (5 + 2 * (y : ZMod n)) ∧
    ((X + 2 : (ZMod n)[X]) ^ (n + 1)) %ₘ (X ^ 2 + C (y : ZMod n) * X + 1) =
      C (5 - 2 * (y : ZMod n))

/-- A205535 at a prime `n`: the least `y ≤ n` passing the test, or `-1` if there is none. -/
noncomputable def a205535 (n : ℕ) : ℤ :=
  letI := Classical.propDecidable
  if h : ∃ y : ℕ, y ≤ n ∧ test n y then (Nat.find h : ℤ) else -1

/-- `p` is a term of A205532: a prime at which A205535 over primes sets a strict record. -/
def IsRecord (p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : ℕ, q.Prime → q < p → a205535 q < a205535 p

/-- The least `k ≥ 1` such that `k` or `-k` is a quadratic nonresidue modulo `p`
(for an odd prime `p` the Jacobi symbol is the Legendre symbol). -/
noncomputable def leastNonres (p : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)}

/-- `p` is a term of A102295: an odd prime setting a strict record for `leastNonres`. -/
def IsA102295 (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q < p → leastNonres q < leastNonres p

/-- Hasler's conjecture in A205532: `a(n) = A102295(n+1)` for `n > 4` (stated 0-indexed). -/
theorem main : ∀ k : ℕ, 4 ≤ k → Nat.nth IsRecord k = Nat.nth IsA102295 (k + 1) := by
  sorry

end OMA.S_oeis_a205532
