import Mathlib

/-!
# A348176: Record-setters for symmetrically distributed consecutive primes centered at m

Source: https://oeis.org/A348176
-- Credit: @julianibarz

Statement:
Conjecture: This sequence is infinite.
That is, there are infinitely many positive integers `m` at which the number of symmetrically
distributed consecutive primes centered at `m` (OEIS A346399) sets a new strict record.

Conventions:
- Offset in OEIS is `1,2`, with initial terms `1, 2, 4, 5, 9, 12, 30, 165, ...` and corresponding
  counts `A346399(m) = 0, 1, 2, 3, 4, 6, 10, 12, ...`. Terms `m` range over positive integers
  (`0 < m`), matching the OEIS table (`a(1) = 1` with count `0`) and program (`range(1, ...)`).
- A finite set `S` of consecutive primes is symmetric around `m` iff `p ∈ S ↔ 2 * m - p ∈ S`;
  any nonempty such set has the form `{p ∈ [m - r, m + r] | p.Prime}` for a radius `r` such that
  `(m - d).Prime ↔ (m + d).Prime` for all `d ≤ r`.
- For every `m ≥ 1`, symmetry fails at some `d ≤ m` (`d = 1` for `m ∈ {1, 2}` since `0, 1` are
  composite while `2, 3` are prime; and `d = m - 2` for `m ≥ 3` since `m - d = 2` is prime while
  `m + d = 2 * (m - 1) ≥ 4` is composite). Hence every symmetric radius around `m ≥ 1` satisfies
  `r < m`, and `m - d ≥ 1` never underflows in `ℕ`.
- `symPrimeCount m` (OEIS A346399) is defined as the supremum of the number of primes in
  `[m - r, m + r]` over all symmetric radii `r < m`.
- `IsA348176 m` holds iff `0 < m` and `symPrimeCount k < symPrimeCount m` for all `0 < k < m`.
  The conjecture that the sequence is infinite is stated as `{m : ℕ | IsA348176 m}.Infinite`.
-/

namespace OMA.S_oeis_a348176

/-- Primes are symmetrically distributed around `m` up to radius `r`: for every offset `d ≤ r`,
`m - d` is prime if and only if `m + d` is prime. -/
abbrev IsSymmetricRadius (m r : ℕ) : Prop :=
  ∀ d ≤ r, (m - d).Prime ↔ (m + d).Prime

/-- Number of symmetrically distributed consecutive primes centered at `m` (OEIS A346399). -/
def symPrimeCount (m : ℕ) : ℕ :=
  ((Finset.range m).filter (IsSymmetricRadius m)).sup
    (fun r => ((Finset.Icc (m - r) (m + r)).filter Nat.Prime).card)

/-- `m` belongs to OEIS A348176: a positive integer at which `symPrimeCount` sets a strict new
record over all smaller positive integers. -/
def IsA348176 (m : ℕ) : Prop :=
  0 < m ∧ ∀ k < m, 0 < k → symPrimeCount k < symPrimeCount m

/-- Conjecture (OEIS A348176): there are infinitely many positive integers `m` such that the
number of symmetrically distributed consecutive primes centered at `m` sets a new record. -/
theorem main : {m : ℕ | IsA348176 m}.Infinite := by
  sorry

end OMA.S_oeis_a348176
