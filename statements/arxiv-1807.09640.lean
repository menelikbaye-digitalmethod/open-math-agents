import Mathlib

/-!
# The D₄ base-change image for the B₂ deformation

Antoine Caradot, *Root Systems and Quotients of Deformations of Simple
Singularities*, Section 4.2, the base-change isomorphism in the
A₃–B₂–D₄ case of Theorem 3.2.
https://arxiv.org/abs/1807.09640

The base change in flat coordinates has the stated polynomial inverse
on its image, and that image agrees with the
image of the restricted D₄ quotient map. The restriction to the two
root hyperplanes α₃ and α₄ is parametrized by (x,y,0,0).
-/

namespace OMA.S_arxiv_1807_09640

noncomputable def baseChange (t : ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (t.1, t.2 - t.1 ^ 2 / 8, 5 * t.1 ^ 3 / 432 - t.1 * t.2 / 6, 0)

noncomputable def restrictedQuotient (z : ℂ × ℂ) : ℂ × ℂ × ℂ × ℂ :=
  let s := z.1 ^ 2 + z.2 ^ 2
  (s, -(z.1 ^ 2 - z.2 ^ 2) ^ 2 / 4,
    -s * z.1 ^ 2 * z.2 ^ 2 / 6 + 7 * s ^ 3 / 216, 0)

noncomputable def inverseBaseChange (p : ℂ × ℂ × ℂ × ℂ) : ℂ × ℂ :=
  (p.1, p.2.1 + p.1 ^ 2 / 8)

theorem main : Function.LeftInverse inverseBaseChange baseChange ∧
    Set.range baseChange = Set.range restrictedQuotient := by
  sorry

end OMA.S_arxiv_1807_09640
