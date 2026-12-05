import Mathlib

/-!
# A four-dimensional case of the pairwise-difference inequality
The question asks for a lower bound on a ratio formed from pairwise
squared differences of orthogonal unit vectors with zero coordinate sum.
For the explicit pair below in dimension four, all the hypotheses hold and
the ratio is 1/3, which exceeds the proposed bound 1/7. Both ordered and
unordered pairs give the same ratio.

Source: https://mathoverflow.net/questions/260169
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_260169

def f : Fin 4 → ℚ := ![1/2,-1/2,1/2,-1/2]
def g : Fin 4 → ℚ := ![1/2,1/2,-1/2,-1/2]

theorem main : (∑ i, f i) = 0 ∧ (∑ i, g i) = 0 ∧
    (∑ i, f i * g i) = 0 ∧ (∑ i, (f i)^2) = 1 ∧ (∑ i, (g i)^2) = 1 ∧
    (∑ i, ∑ j, min ((f i-f j)^2) ((g i-g j)^2)) /
      (∑ i, ∑ j, max ((f i-f j)^2) ((g i-g j)^2)) = 1/3 ∧
    (1:ℚ)/7 ≤ 1/3 := by sorry

end OMA.S_mo_260169