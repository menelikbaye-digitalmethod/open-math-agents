import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1

-- Credit: @LiJiaHua1024

/-!
Separate the rational two-isogeny case `y² = x³ + A*x² + B*x` (with `B ≠ 0` and
`A² - 4*B` nonsquare) according to whether `B` is a rational square.
Since the two-isogenous dual curve `y² = x³ - 2*A*x² + (A² - 4*B)*x` has residual
quadratic discriminant `16*B`, the case `IsSquare B` corresponds to full rational
two-torsion on the dual curve (allowing transfer from the full two-torsion regime),
whereas `¬ IsSquare B` isolates the regime where both the curve and its
two-isogenous dual have a unique rational point of order two.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1

open WeierstrassCurve WeierstrassCurve.Affine

/-- Bounded 2-primary Sha exponent when `B` is a rational square (equivalently,
the two-isogenous dual curve has full rational two-torsion). -/
def H1 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) → IsSquare B →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

/-- Bounded 2-primary Sha exponent when `B` is nonsquare (so both `E` and its
two-isogenous dual have unique rational two-torsion). -/
def H2 : Prop := ∀ (E : Affine ℚ) [E.IsElliptic] (r : ℚ),
    r^3 + (E.b₂/4)*r^2 + (E.b₄/2)*r + E.b₆/4 = 0 →
    let A := 3*r + E.b₂/4
    let B := 3*r^2 + (E.b₂/2)*r + E.b₄/2
    B ≠ 0 → ¬ IsSquare (A^2 - 4*B) → ¬ IsSquare B →
    ∃ e : ℕ, ∀ (x : E.tateShafarevich) (n : ℕ), (2^n:ℕ) • x = 0 → (2^e:ℕ) • x = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1.H2 := by
  intro hsq hnsq E _ r hr
  dsimp only
  intro hB hdisc
  by_cases hBsq : IsSquare (3*r^2 + (E.b₂/2)*r + E.b₄/2)
  · exact hsq E r hr hB hdisc hBsq
  · exact hnsq E r hr hB hdisc hBsq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R3_H3_R1_H2_R1
