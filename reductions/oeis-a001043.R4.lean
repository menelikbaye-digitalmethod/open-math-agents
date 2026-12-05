import OMAStatements.S_oeis_a001043

/-!
# Reduction `oeis-a001043.R4`

`oeis-a001043.R1` (merged) splits Zhi-Wei Sun's conjecture into its even-`m` and odd-`m` conjuncts,
and `oeis-a001043.R2` (open) already reduces both to representations of unit packets `1/k!` and
`1/((2k+1)!!)` avoiding any finite set of denominators.

This reduction splits the target on the *size of the rational* instead: the two hypotheses cover
`q ≤ 1` and `q > 1` (resp. `c/d ≤ 1` and `1 < c/d`) inside each parity case. The purpose is
bookkeeping that matches where the evidence is: every concrete verification of this conjecture is a
representation of a rational in `(0, 1]` (for instance the explicit representations of `1` for
`m = 2`, and the checks of all `c/d` with `d ≤ 1000`), while the case `q > 1` carries the extra
content of representing the integer part, which needs *disjoint* representations of `1` and is not
touched by any finite certificate.
-/

namespace OMA.R_oeis_a001043_R4

open OMA.S_oeis_a001043

/-- The even-`m` cases for rationals at most `1`. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Even m → ∀ q : ℚ, 0 < q → q ≤ 1 → HasPrimeBlockExpansion m q

/-- The even-`m` cases for rationals above `1`. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → Even m → ∀ q : ℚ, 1 < q → HasPrimeBlockExpansion m q

/-- The odd-`m > 1` cases for rationals `c/d` with odd `d` that are at most `1`. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    ((c : ℚ) / (d : ℚ)) ≤ 1 → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

/-- The odd-`m > 1` cases for rationals `c/d` with odd `d` that are above `1`. -/
def H4 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ∀ c d : ℕ, 0 < c → 0 < d → Odd d →
    1 < ((c : ℚ) / (d : ℚ)) → HasPrimeBlockExpansion m ((c : ℚ) / (d : ℚ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a001043.main := by
  intro h1 h2 h3 h4
  refine ⟨?_, ?_⟩
  · intro m hm hmEven q hq
    rcases le_or_gt q 1 with hqle | hqgt
    · exact h1 m hm hmEven q hq hqle
    · exact h2 m hm hmEven q hqgt
  · intro m hm hmOdd c d hc hd hdOdd
    rcases le_or_gt ((c : ℚ) / (d : ℚ)) 1 with hle | hgt
    · exact h3 m hm hmOdd c d hc hd hdOdd hle
    · exact h4 m hm hmOdd c d hc hd hdOdd hgt

end OMA.R_oeis_a001043_R4
