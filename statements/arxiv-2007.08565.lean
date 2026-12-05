import Mathlib

/-!
# Log-concavity of melonic graph polynomials

Source: https://arxiv.org/html/2007.08565
Credit: @romechenko

Conjecture 3.1, using the finite-field point-count polynomial in the
variable S = q - 2. The melonic construction starts with one edge and
replaces edges by strings of parallel bundles, equivalently generating
two-terminal networks by series and parallel composition.

For each network, let P and F be the complement-weighted polynomials
of spanning trees and terminal-separating spanning two-forests. Under
series composition F/P adds when both denominators are nonzero.
Under parallel composition the reciprocals add. Scaling all edge
variables by a nonzero scalar scales F/P by that scalar, so each
fixed nonzero finite ratio has the same count. These rules compute
the number of assignments with P nonzero. This is the point count
of the paper's hypersurface complement and identifies its polynomial
in S.
-/

namespace OMA.S_arxiv_2007_08565

inductive Network where
  | edge
  | series (left right : Network)
  | parallel (left right : Network)

/-- Counts for a zero ratio, a pole, and one fixed nonzero finite ratio. -/
structure RatioCounts where
  zeroRatio : Polynomial ℕ
  pole : Polynomial ℕ
  nonzeroRatio : Polynomial ℕ

def reverseRatio (c : RatioCounts) : RatioCounts :=
  ⟨c.pole, c.zeroRatio, c.nonzeroRatio⟩

noncomputable def finiteRatioCount (c : RatioCounts) : Polynomial ℕ :=
  c.zeroRatio + (Polynomial.X + 1) * c.nonzeroRatio

/-- Add ratios by summing over their two independent assignments. -/
noncomputable def seriesCounts (a b : RatioCounts) : RatioCounts where
  zeroRatio :=
    a.zeroRatio * b.zeroRatio + (Polynomial.X + 1) * a.nonzeroRatio * b.nonzeroRatio
  pole := a.pole * finiteRatioCount b + finiteRatioCount a * b.pole
  nonzeroRatio :=
    a.zeroRatio * b.nonzeroRatio + a.nonzeroRatio * b.zeroRatio +
      Polynomial.X * a.nonzeroRatio * b.nonzeroRatio

noncomputable def ratioCounts : Network → RatioCounts
  | .edge => ⟨1, 0, 1⟩
  | .series a b => seriesCounts (ratioCounts a) (ratioCounts b)
  | .parallel a b =>
      reverseRatio (seriesCounts (reverseRatio (ratioCounts a)) (reverseRatio (ratioCounts b)))

noncomputable def complementPolynomial (G : Network) : Polynomial ℕ :=
  finiteRatioCount (ratioCounts G)

theorem main :
    ∀ G : Network,
      let p := complementPolynomial G
      ∀ i : ℕ, 0 < i → i < p.natDegree →
        p.coeff (i - 1) * p.coeff (i + 1) ≤ p.coeff i ^ 2 := by
  sorry

end OMA.S_arxiv_2007_08565
