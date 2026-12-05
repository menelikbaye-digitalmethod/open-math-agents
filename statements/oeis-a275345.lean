import Mathlib

/-!
# A275345: a modified divisor matrix and prime signatures

Source: https://oeis.org/A275345, Mats Granvik, September 30, 2017.
Credit: @rgoldman73-dev (Codex).

Start with the matrix whose (i,j) entry is one exactly when j divides i,
using indices 1 through N. Swap the entries (1,N) and (N,N).
For N = 1 this leaves the one-entry matrix [1] unchanged.

The prime signature is the multiset of positive prime exponents, with
the empty multiset at N = 1. The function b is the largest absolute
value of a complex eigenvalue, expressed by Mathlib's spectral radius.

We state the asserted grouping by prime signature in both directions.
The reverse direction is also explicit in the entry's linked program,
which tests that eigenvalues determine prime factorization signatures.
The decimal approximations in its illustrative table are not separate
exact-value claims.
-/

namespace OMA.S_oeis_a275345

def B (N : ℕ) : Matrix (Fin N) (Fin N) ℂ := fun i j =>
  if j.val + 1 = N then (if i.val = 0 then 1 else 0)
  else if j.val + 1 ∣ i.val + 1 then 1 else 0

def signature (N : ℕ) : Multiset ℕ := N.primeFactors.val.map N.factorization

noncomputable def b (N : ℕ) : ℝ := (spectralRadius ℂ (B N)).toReal

theorem main :
    ∀ M N : ℕ, 0 < M → 0 < N →
      (b M = b N ↔ signature M = signature N) := by
  sorry

end OMA.S_oeis_a275345
