import Mathlib

open Filter

namespace OMA.S_arxiv_1808_09719

noncomputable def completeQuotientStep (x : ℝ) : ℝ :=
  (x - (Int.floor x : ℝ))⁻¹

noncomputable def partialQuotient (x : ℝ) (n : ℕ) : ℕ :=
  (Int.floor ((completeQuotientStep^[n]) x)).toNat

/-- The second component is the last digit that a later input one can increase. -/
noncomputable def convertedPrefix (x : ℝ) : ℕ → List ℕ × ℕ
  | 0 => (List.replicate (partialQuotient x 0 - 1) 1, 2)
  | n + 1 =>
    let (sealed, pending) := convertedPrefix x n
    let digit := partialQuotient x (n + 1)
    if digit = 1 then (sealed, pending + 1)
    else (sealed ++ [pending] ++ List.replicate (digit - 2) 1, 2)

noncomputable def finiteFraction (digits : List ℕ) : ℝ :=
  digits.foldr (fun d tail => (d : ℝ) + tail⁻¹) 0

noncomputable def jimmApproximation (x : ℝ) (n : ℕ) : ℝ :=
  let magnitude := |x|
  let largeInput := if magnitude < 1 then magnitude⁻¹ else magnitude
  let fraction := finiteFraction (convertedPrefix largeInput n).1
  let positiveImage := if magnitude < 1 then fraction⁻¹ else fraction
  if x < 0 then -positiveImage⁻¹ else positiveImage

/-- The modular involution sends real algebraic numbers of degree above two to transcendental numbers. -/
theorem main :
    ∀ x : ℝ, IsAlgebraic ℚ x → 2 < (minpoly ℚ x).natDegree →
      ∃ y : ℝ, Tendsto (jimmApproximation x) atTop (nhds y) ∧ ¬ IsAlgebraic ℚ y := by
  sorry

end OMA.S_arxiv_1808_09719
