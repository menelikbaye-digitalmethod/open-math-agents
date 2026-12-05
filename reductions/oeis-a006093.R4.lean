import OMAStatements.S_oeis_a006093

-- Reduction oeis-a006093.R4 of A006093: a(n) = prime(n) - 1.
-- Credit: @hafidh561
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of Sun's shifted-prime reciprocal sum conjecture by exponent

Both exceptional collisions in the source occur at exponent `1`, and the two exponent regimes
need different arguments:

* `m = 1`: an equality of sums of `1/(p+d)` is an Egyptian-fraction identity, so the tools are
  divisibility of prime gaps and size comparisons of denominators (this is the A006093 case
  itself at `d = -1`).
* `m ≥ 2`: clearing denominators and working modulo prime powers gives valuation obstructions;
  for a singleton against a two-term interval the equation is a Fermat-type equation, so `m ≥ 3`
  has no nontrivial solutions at all while `m = 2` reduces to Pythagorean denominator triples
  `(x,y,z) = (12,15,20)·k` and its rotations.

`H1` is the linear-exponent statement (with the two exceptions); `H2` says that for higher
exponents the sums are injective on index intervals, with no exceptions.
-/

namespace OMA.R_oeis_a006093_R4

open OMA.S_oeis_a006093

/-- The linear exponent case: reciprocal sums determine the interval, except for the two
unordered exceptional pairs at shift one. -/
def H1 : Prop :=
  ∀ (d : ℤ) (i j s t : ℕ), -1 ≤ d →
    0 < i → i ≤ j → 0 < s → s ≤ t →
    intervalSum d 1 i j = intervalSum d 1 s t →
    (i, j) = (s, t) ∨ (d = 1 ∧ ExceptionalIntervals (i, j) (s, t))

/-- The higher exponent case: no collisions at all. -/
def H2 : Prop :=
  ∀ (d : ℤ) (m i j s t : ℕ), -1 ≤ d → 1 < m →
    0 < i → i ≤ j → 0 < s → s ≤ t →
    intervalSum d m i j = intervalSum d m s t → (i, j) = (s, t)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006093.main := by
  intro h1 h2 d m i j s t hd hm hi hij hs hst he
  rcases eq_or_lt_of_le (show 1 ≤ m from hm) with hm1 | hm2
  · obtain rfl : m = 1 := hm1.symm
    rcases h1 d i j s t hd hi hij hs hst he with heq | ⟨hd1, hexc⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hd1, rfl, hexc⟩
  · exact Or.inl (h2 d m i j s t hd hm2 hi hij hs hst he)

end OMA.R_oeis_a006093_R4
