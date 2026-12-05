import Mathlib

namespace OMA.S_arxiv_2603_03055

open Polynomial
open scoped BigOperators

/-- The Legendre Hasse–Witt polynomial in §1.1, with the overall sign
omitted. For d = (p-1)/2, the reduction of the hypergeometric coefficient
of z^j for 0 ≤ j ≤ d is `(d.choose j)^2`. -/
noncomputable def legendreHW (p : ℕ) : Polynomial (ZMod p) :=
  let d := (p - 1) / 2
  ∑ j ∈ Finset.range (d + 1), monomial j (((d.choose j : ℕ) : ZMod p)^2)

/-- Local parameter change for the family
`y² = x(x-1)(x-(t+t³))`, with differential `dx/y`.
It is defined over the rationals and has derivative 1 at the
maximal-unipotent-monodromy point. -/
noncomputable def parameter (p : ℕ) : Polynomial (ZMod p) := X + X^3

/-- Terms through original degree p-1 in the holomorphic Legendre period,
after putting z = t + t³. The omitted terms cannot affect degrees below p
because the new parameter has zero constant term. -/
noncomputable def periodBeforeCut (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range p,
    C (((((2*j).choose j : ℕ) : ZMod p)^2) / (16 : ZMod p)^j) * parameter p ^ j

noncomputable def truncatedPeriod (p : ℕ) [Fact p.Prime] : Polynomial (ZMod p) :=
  ∑ j ∈ Finset.range p, monomial j ((periodBeforeCut p).coeff j)

/-- A counterexample to the first assertion of Conjecture 2 of Cao, Elmi
and Movasati, arXiv:2603.03055v2. The Cartier invariant of the base change
is the pullback of the Legendre Hasse–Witt polynomial. The conjecture
predicts equality up to sign after truncation for all but finitely many
primes. This family excludes both signs at every prime greater than 3. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    (legendreHW p).comp (parameter p) ≠ truncatedPeriod p ∧
    (legendreHW p).comp (parameter p) ≠ -truncatedPeriod p := by sorry

end OMA.S_arxiv_2603_03055
