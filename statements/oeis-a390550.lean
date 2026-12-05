import Mathlib

/-!
# OEIS A390550: irreducibility of the polynomials Sum_{k=1..n} b^(prime(k)-2)

Source: https://oeis.org/A390550
Credit: Sudharsan Rajendiran

A390550(n) is the smallest `b ≥ 2` for which `P_n(b) = Sum_{k=1..n} b^(prime(k)-2)` is prime, or
`0` if no such `b` exists. The entry notes that `P_n` is irreducible in `Z[b]` for `n ≤ 149`
except for `P_5 = (b^2 - b + 1)(b^7 + b^6 - b^4 + b^2 + 2b + 1)` (and the unit `P_1 = 1`), and
states the conjecture that the polynomials `P_n` are irreducible in `Z[b]` for all but finitely many
values of `n`. We state that the set of `n` with `P_n` not irreducible in `ℤ[X]` is finite.

Conventions: `prime(k) = Nat.nth Nat.Prime (k - 1)` (so `prime(1) = 2`), and
`P n = ∑ k ∈ Icc 1 n, X ^ (prime(k) - 2)` in `Polynomial ℤ`; irreducibility is Mathlib's
`Irreducible` (non-unit, no factorization into two non-units). The value `n = 0` (empty sum) is
outside the sequence and does not affect finiteness.
-/

namespace OMA.S_oeis_a390550

open Polynomial

/-- `P_n(b) = Sum_{k=1..n} b^(prime(k)-2)` as an integer polynomial. -/
noncomputable def P (n : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.Icc 1 n, X ^ (Nat.nth Nat.Prime (k - 1) - 2)

/-- Conjecture: `P_n` is irreducible in `Z[b]` for all but finitely many `n`. -/
theorem main : Set.Finite {n : ℕ | ¬ Irreducible (P n)} := by
  sorry

end OMA.S_oeis_a390550
