import Mathlib

/-!
# OEIS A278341: decompositions n = p + c q with primes of A274987 of close trit lengths

Source: https://oeis.org/A278341
Credit: Sudharsan Rajendiran

A278341(n) is the number of decompositions of `n` into the unordered form `p + c*q`, where `p, q`
are terms of A274987 and the numbers of trits of `p` and `q` differ by at most `1`; here `c = 1`
for even `n` and `c = 2` for odd `n` (and `p = q` is allowed). Lei Zhou conjectured that this
sequence has only 208 zero terms (those listed in A278342; tested up to `n = 200000`). We state
this as: the set of `n ≥ 1` with `a(n) = 0` has exactly `208` elements (in particular it is finite).

Conventions (following the Mathematica program of the entry): the trit length of `p` is measured
by `t(p) = floor(log_3(2p - 1))`; A274987 is the set of primes `p` such that `2 * 3^t(p) - p` is
prime. For even `n` we count the `p ≤ n - p` with `p` and `n - p` in A274987; for odd `n` we count
the `q` with `2q ≤ n` and `q` and `n - 2q` in A274987; in both cases the two trit lengths must
differ by at most `1`.
-/

namespace OMA.S_oeis_a278341

/-- The trit-length index `floor(log_3(2p - 1))` used in A274987 and A278341. -/
def t (p : ℕ) : ℕ := Nat.log 3 (2 * p - 1)

/-- Membership in A274987: `p` is prime and `2 * 3^t(p) - p` is prime. -/
abbrev InS (p : ℕ) : Prop := p.Prime ∧ (2 * 3 ^ t p - p).Prime

/-- The trit lengths of `p` and `q` differ by at most `1`. -/
abbrev Close (p q : ℕ) : Prop := t p ≤ t q + 1 ∧ t q ≤ t p + 1

/-- A278341(n): for even `n`, the number of `p` with `2p ≤ n`, `p, n - p` in A274987 and close
trit lengths; for odd `n`, the number of `q` with `2q ≤ n`, `q, n - 2q` in A274987 and close
trit lengths. -/
def a (n : ℕ) : ℕ :=
  if n % 2 = 0 then
    ((Finset.range (n + 1)).filter
      (fun p => 2 * p ≤ n ∧ InS p ∧ InS (n - p) ∧ Close p (n - p))).card
  else
    ((Finset.range (n + 1)).filter
      (fun q => 2 * q ≤ n ∧ InS q ∧ InS (n - 2 * q) ∧ Close q (n - 2 * q))).card

theorem main : Set.ncard {n : ℕ | 1 ≤ n ∧ a n = 0} = 208 := by
  sorry

end OMA.S_oeis_a278341
