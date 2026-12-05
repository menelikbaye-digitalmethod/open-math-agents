import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1

/-!
The remaining positive quintic equation reduces to the negative rational
abscissas on three genus-two curves. The parent reduction supplies the
normalization for the three exponent classes modulo ten.

The rational-point classifications are in Mulholland, Theorem 5.1 and
Table 5.1: https://www.sfu.ca/~jtmulhol/papers/Mulholland-phd-thesis.pdf
-/

namespace OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1

/-- The only negative rational abscissa on the curve with shift two. -/
def H1 : Prop :=
  ∀ X Y : ℚ, X < 0 → Y ^ 2 = X ^ 5 + 2 → X = -1

/-- The curve with shift eight has no negative rational abscissa. -/
def H2 : Prop :=
  ∀ X Y : ℚ, X < 0 → Y ^ 2 ≠ X ^ 5 + 8

/-- The curve with shift 512 has no negative rational abscissa. -/
def H3 : Prop :=
  ∀ X Y : ℚ, X < 0 → Y ^ 2 ≠ X ^ 5 + 512

theorem main : H1 → H2 → H3 →
    OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3 u d k hu hd hd1 _ _ _ _
  exact OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1.BealMordell.fifth_from_three_curves
    h1 h2 h3 (by omega : 0 < u) (by omega : d % 2 = 1) hd1

end OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H1_R1_H2_R1
