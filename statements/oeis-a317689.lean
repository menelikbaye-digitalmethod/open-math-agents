import Mathlib

/-!
# OEIS A317689: largest nonrepunit base-n absolute prime

Source: https://oeis.org/A317689
Credit: Sudharsan Rajendiran

A317689(n), for `n ≥ 3`, is the largest nonrepunit base-`n` absolute prime: a prime `p` such that
every number obtained from a permutation of the base-`n` digits of `p` is prime. The listed values
7, 53, 3121, 211, 1999, 3803, 6469, 991, 161047, 19793, 16477, 24907, 683437, 3547, 67853, 80273, 94109,
72421 (for `n = 3, ..., 20`) were found by a bounded search, and Felix Fröhlich (Aug 2018) conjectured
that they are the correct values. We state: for each `n` with `3 ≤ n ≤ 20`, the listed value is the
greatest nonrepunit base-`n` absolute prime.

Conventions: `p` is a base-`b` absolute prime if `(Nat.ofDigits b l).Prime` for every permutation `l` of
`Nat.digits b p` (this includes `p` itself); `p` is a repunit in base `b` if all its base-`b` digits are
`1`. Single-digit primes count as absolute primes here; this does not change the greatest one, since
every listed value exceeds its base.
-/

namespace OMA.S_oeis_a317689

/-- `p` is a base-`b` absolute (permutable) prime. -/
def IsAbsPrime (b p : ℕ) : Prop :=
  ∀ l ∈ (Nat.digits b p).permutations, (Nat.ofDigits b l).Prime

/-- `p` is a base-`b` repunit (all base-`b` digits equal `1`). -/
def IsRepunit (b p : ℕ) : Prop := ∀ d ∈ Nat.digits b p, d = 1

/-- The conjectured values A317689(3), ..., A317689(20). -/
def vals : List ℕ :=
  [7, 53, 3121, 211, 1999, 3803, 6469, 991, 161047, 19793, 16477, 24907, 683437, 3547, 67853, 80273,
    94109, 72421]

theorem main : ∀ n ∈ Finset.Icc 3 20,
    IsGreatest {p : ℕ | IsAbsPrime n p ∧ ¬ IsRepunit n p} (vals.getD (n - 3) 0) := by
  sorry

end OMA.S_oeis_a317689
