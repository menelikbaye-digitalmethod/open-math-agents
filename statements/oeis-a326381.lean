import Mathlib

/-!
# OEIS A326381: numbers m with beta(m) = tau(m)/2 + 1 (Brazilian representations)

Source: https://oeis.org/A326381
Credit: Sudharsan Rajendiran

A326381 lists the numbers `m` such that `beta(m) = tau(m)/2 + 1`, where `beta(m)` is the number of
Brazilian representations of `m` and `tau(m)` is the number of divisors of `m`. The entry's comments
(Bernard Schott) split the sequence into three parts, the third being: the two Brazilian primes 31 and
8191 of the Goormaghtigh conjecture (A119598), for which `beta(p) = tau(p)/2 + 1 = 2`. We state the
corresponding conjectural claim: the primes in A326381 are exactly 31 and 8191.

Conventions: a Brazilian representation of `m` is a base `b` with `2 ≤ b ≤ m - 2` in which `m` is a
repdigit, i.e. its base-`b` digit list consists of a single repeated digit (such a list automatically has
at least two digits since `b < m`); this matches the entry's PARI program. The defining equation is read
over `ℚ`, so `tau(m)/2` is exact division.
-/

namespace OMA.S_oeis_a326381

/-- `beta m`: the number of bases `b` with `2 ≤ b ≤ m - 2` in which `m` is a repdigit. -/
def beta (m : ℕ) : ℕ :=
  ((Finset.Icc 2 (m - 2)).filter (fun b => (Nat.digits b m).toFinset.card = 1)).card

/-- Membership in A326381: `m ≥ 1` and `beta(m) = tau(m)/2 + 1`. -/
def IsTerm (m : ℕ) : Prop :=
  1 ≤ m ∧ (beta m : ℚ) = (m.divisors.card : ℚ) / 2 + 1

/-- The primes in A326381 are exactly 31 and 8191. -/
theorem main : {p : ℕ | p.Prime ∧ IsTerm p} = ({31, 8191} : Set ℕ) := by
  sorry

end OMA.S_oeis_a326381
