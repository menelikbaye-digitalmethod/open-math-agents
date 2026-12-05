import Mathlib

open Filter

namespace OMA.S_arxiv_2108_10953

/-- The rational Weierstrass curve `y² = x³ + d`. -/
def curve (d : ℤ) : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, (d : ℚ)⟩

/-- The logarithmic height of the x-coordinate. The point at infinity maps to
the point `[1 : 0]` of height zero on the projective line. -/
noncomputable def logXHeight {d : ℤ} (P : (curve d).toAffine.Point) : ℝ :=
  match P with
  | .zero => 0
  | .some x _ _ => Real.log (max x.num.natAbs x.den : ℕ)

/-- The canonical height uses half the doubling limit of the x-coordinate
height, since the x-coordinate map has degree two. -/
noncomputable def canonicalHeight {d : ℤ} (P : (curve d).toAffine.Point) : ℝ :=
  limUnder atTop (fun n : ℕ => logXHeight ((2 ^ n : ℕ) • P) / (2 * (4 : ℝ) ^ n))

/-- Nonzero sixth-power-free twists of absolute value at most `B`. -/
def boundedTwists (B : ℕ) : Set ℤ :=
  {d | d ≠ 0 ∧ d.natAbs ≤ B ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 6 ∣ d}

/-- This expresses the lower bound on the minimum over non-torsion points.
It holds vacuously for rank-zero curves, as in the source convention. -/
def HasHeightBound (d : ℤ) (ε : ℝ) : Prop :=
  ∀ P : (curve d).toAffine.Point, (∀ n : ℕ, 0 < n → n • P ≠ 0) →
    (d.natAbs : ℝ) ^ (1 / 6 - ε) < canonicalHeight P

/-- Conjecture 1.5 of Zhao, *Heights of Rational Points on Mordell Curves*.
Source: https://arxiv.org/html/2108.10953 -/
theorem main :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun B : ℕ => ((boundedTwists B ∩ {d | HasHeightBound d ε}).ncard : ℝ) /
        ((boundedTwists B).ncard : ℝ)) atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2108_10953
