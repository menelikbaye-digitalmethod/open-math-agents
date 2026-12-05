import Mathlib

/-!
# OEIS A257979: no prime has exactly 9 Fibonacci-Kronecker witnesses

Source: https://oeis.org/A257979
Credit: Sudharsan Rajendiran

For a prime `p` let `c(p)` (A257978) be the number of primes `k < p` with
`F_{p - (p/k)} ≡ 0 (mod p)`, where `F_i` = A000045(i) and `(p/k)` is the Legendre symbol.
A257979(n) is the smallest prime `p` with `c(p) = n`, or 0 if there is none: `2, 3, 11, 19, 13, 31,
47, 43, 37` for `n = 0..8`. F. Fröhlich conjectured (May 2015) that `a(9) = 0`, i.e. that no prime
`p` has `c(p) = 9`. We state that conjecture.

Conventions: as in the PARI program of the entry (which reproduces the data of A257978), the
symbol is the Kronecker symbol `kronecker(p, k)`: for odd `k` it is the Jacobi (here Legendre)
symbol `jacobiSym p k`, and for `k = 2` it is `0` for even `p`, `1` for `p ≡ ±1 (mod 8)` and `-1`
otherwise. The program also lets `k = p`; this changes `c(p)` only for `p = 5` (since
`F_p ≡ (p/5) ≢ 0 (mod p)` for primes `p ≠ 5`) and so does not affect the conjecture. The index
`p - (p/k) ≥ p - 1 ≥ 1` is taken in `ℤ` and converted with `Int.toNat`.
-/

namespace OMA.S_oeis_a257979

/-- The Kronecker symbol `(p/k)` for a prime `k`. -/
def kron (p k : ℕ) : ℤ :=
  if k = 2 then (if p % 2 = 0 then 0 else if p % 8 = 1 ∨ p % 8 = 7 then 1 else -1)
  else jacobiSym (p : ℤ) k

/-- A257978 at the prime `p`: the number of primes `k < p` with `p ∣ F_{p - (p/k)}`. -/
def c (p : ℕ) : ℕ :=
  ((Finset.range p).filter fun k => k.Prime ∧ p ∣ Nat.fib (((p : ℤ) - kron p k).toNat)).card

/-- Conjecture: `a(9) = 0`, i.e. no prime `p` has exactly 9 such primes `k`. -/
theorem main : ∀ p : ℕ, p.Prime → c p ≠ 9 := by
  sorry

end OMA.S_oeis_a257979
