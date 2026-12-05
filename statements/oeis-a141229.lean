import Mathlib

/-!
# OEIS A141229: odd numbers k for which A006694((k-1)/2) = 3

Source: https://oeis.org/A141229
Credit: Sudharsan Rajendiran

A141229 lists the odd numbers `k` for which `A006694((k-1)/2) = 3`, where `A006694(n)` is the
number of cyclotomic cosets of 2 mod `2n+1`, counted as on OEIS: the number of orbits of
`x ↦ 2x` on the residues mod `2n+1`, minus 1 (so `A006694(0) = 0`, `A006694(1) = 1`,
`A006694(7) = 4`). The OEIS entry conjectures that every term has only one prime divisor
(i.e. is a prime power), and that for a prime `p`, `p^3` is a term if and only if `p` is in
A001122 (primes with primitive root 2).

Conventions: residues mod `m` are the naturals `0 ≤ x < m`; the coset of `x` is the set of
`x * 2^j % m` for `j < m` (this already covers the whole orbit). A001122 is the set of primes `p`
with `orderOf (2 : ZMod p) = p - 1`. Having only one prime divisor is `IsPrimePow k`.
-/

namespace OMA.S_oeis_a141229

/-- The cyclotomic coset of 2 mod `m` containing `x`: all residues `x * 2^j mod m`. -/
def coset (m x : ℕ) : Finset ℕ :=
  (Finset.range m).image fun j => x * 2 ^ j % m

/-- The number of cyclotomic cosets of 2 mod `m` (orbits of doubling on `0..m-1`). -/
def numCosets (m : ℕ) : ℕ :=
  ((Finset.range m).image fun x => coset m x).card

/-- A006694(n): the number of cyclotomic cosets of 2 mod `2n+1`, minus 1, as on OEIS. -/
def A006694 (n : ℕ) : ℕ :=
  numCosets (2 * n + 1) - 1

/-- Membership in A141229: `k` is odd and `A006694((k-1)/2) = 3`. -/
def InSeq (k : ℕ) : Prop :=
  Odd k ∧ A006694 ((k - 1) / 2) = 3

/-- Membership in A001122: `p` is a prime with primitive root 2. -/
def InA001122 (p : ℕ) : Prop :=
  p.Prime ∧ orderOf (2 : ZMod p) = p - 1

theorem main :
    (∀ k : ℕ, InSeq k → IsPrimePow k) ∧
      ∀ p : ℕ, p.Prime → (InSeq (p ^ 3) ↔ InA001122 p) := by
  sorry

end OMA.S_oeis_a141229
