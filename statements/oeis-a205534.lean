import Mathlib

/-!
# A205534: record values of A205531 and A205535

Source: https://oeis.org/A205534
Credit: @rantech-za

A205535(n) is the least `y` with `0 ≤ y ≤ n` such that `Kronecker(y^2 - 4, n) = -1` and
`(x+2)^(n+1) ≡ 5 + 2y (mod n, mod x^2 - yx + 1)` and
`(x+2)^(n+1) ≡ 5 - 2y (mod n, mod x^2 + yx + 1)`, or `-1` if there is none
(the search range and the pairing of signs follow the PARI code of A205535).
A205531(k) = A205535(prime(k)). A205534 lists the strict record values of A205535 over
the primes, in increasing order (the PARI program loops over primes and starts the running
maximum at `-1`); the primes where they occur are A205532.

The double modulus `(mod n, mod f)` with monic `f` is equality of `modByMonic` remainders
in `(ZMod n)[X]`; the right-hand sides are constants, hence their own remainders.

Only prime moduli occur here. The Kronecker symbol `(D/p)` equals the Jacobi (Legendre)
symbol for odd `p`, and equals `χ₈ D` for `p = 2`. Mathlib's `jacobiSym D 2` is never `-1`,
so the case `p = 2` is written out; with it A205535(2) = 1 as in the data.

A102295 lists the odd primes `p` that set strict records for the least `k ≥ 1` such that
`k` or `-k` is a quadratic nonresidue modulo `p`.

Conjecture (entry comment): all records `> 6` occur at elements of A102295, that is,
every prime `p` at which A205535 sets a strict record with record value `> 6` is a term
of A102295. The bound refers to the record value: the record value `6` occurs at `109`,
which is not in A102295, while `109 > 6`.

Checked by an independent Python computation for primes below `6 * 10^5`: the records are
`[2, 1], [13, 3], [61, 5], [109, 6], [1009, 9], [2689, 11], [8089, 15], [33049, 17],
[53881, 21], [87481, 27], [483289, 29], [515761, 35]` (12 of the 15 DATA terms, matching
DATA and the pairs in the entry comment), the A102295 records are
`3, 5, 17, 73, 241, 1009, 2689, 8089, 33049, 53881, 87481, 483289, 515761` (matching its
data), and every record with value `> 6` in that range is in A102295. The remaining DATA
records `1083289, 3818929, 9257329` (values `39, 45, 51`) are terms 14 to 16 of the A102295 b-file.
-/

namespace OMA.S_oeis_a205534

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

/-- `p` is a prime at which A205535 over primes sets a strict record (a term of A205532);
the record value there is `a205535 p`, a term of A205534. -/
def IsRecord (p : ℕ) : Prop :=
  p.Prime ∧ ∀ q : ℕ, q.Prime → q < p → a205535 q < a205535 p

/-- The least `k ≥ 1` such that `k` or `-k` is a quadratic nonresidue modulo `p`
(for an odd prime `p` the Jacobi symbol is the Legendre symbol). -/
noncomputable def leastNonres (p : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ (jacobiSym (k : ℤ) p = -1 ∨ jacobiSym (-(k : ℤ)) p = -1)}

/-- `p` is a term of A102295: an odd prime setting a strict record for `leastNonres`. -/
def IsA102295 (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ ∀ q : ℕ, q.Prime → q ≠ 2 → q < p → leastNonres q < leastNonres p

/-- Hasler's conjecture in A205534: all records greater than `6` occur at terms of A102295. -/
theorem main : ∀ p : ℕ, IsRecord p → 6 < a205535 p → IsA102295 p := by
  sorry

end OMA.S_oeis_a205534
