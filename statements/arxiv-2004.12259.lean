import Mathlib

/-!
# The algebraic term in the contracted Simons identity

Charles Baker and Huy The Nguyen, *Evolving Pinched Submanifolds of the Sphere
by Mean Curvature Flow*, the identity for Z in the proof of Proposition 6.1.
https://arxiv.org/abs/2004.12259

In the special orthonormal frame of Section 5.1 the two shape matrices are
diagonal with entries H/2 + a and H/2 - a, and symmetric with entries b, c,
c, -b, respectively. The negative Gram contraction, squared normal curvature
tensor and cubic mean-curvature contraction combine to give the stated quartic.
-/

namespace OMA.S_arxiv_2004_12259

theorem main : ∀ H a b c : ℝ,
    let u := H / 2 + a
    let v := H / 2 - a
    let normA := u ^ 2 + v ^ 2 + 2 * (b ^ 2 + c ^ 2)
    let normTraceFreeA := 2 * (a ^ 2 + b ^ 2 + c ^ 2)
    let normalCurvature := 2 * a * c
    H * (u * (u ^ 2 + b ^ 2 + c ^ 2) + v * (v ^ 2 + b ^ 2 + c ^ 2))
      - ((u ^ 2 + v ^ 2) ^ 2 + 2 * (u * b - v * b) ^ 2 +
          (2 * (b ^ 2 + c ^ 2)) ^ 2)
      - 4 * normalCurvature ^ 2 =
        (H ^ 2 - normA) * normTraceFreeA - 2 * normalCurvature ^ 2 := by
  sorry

end OMA.S_arxiv_2004_12259
