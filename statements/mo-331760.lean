import Mathlib

namespace OMA.S_mo_331760

/-- Given (A=(0,0)), (B=(1,0)), (C=(x,1)), the second intersection of
the circle about (C) through (A) with (AB) can agree with the second
intersection for the farther of (A,B) on an open family of mutually
nonsimilar labeled triangles, yet disagree on another open family. -/
theorem main :
    ∃ P Q : ℝ → ℝ,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, P x ≠ 0 ∧ (P x - x)^2 + 1 = x^2 + 1) ∧
      (∀ x ∈ Set.Ioo (1/2 : ℝ) 1, Q x ≠ 0 ∧ (Q x - x)^2 + 1 = x^2 + 1 ∧
        x^2 + 1 > (1 - x)^2 + 1 ∧ P x = Q x) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) (1/2), Q x ≠ 1 ∧
        (Q x - x)^2 + 1 = (1 - x)^2 + 1 ∧
        x^2 + 1 < (1 - x)^2 + 1 ∧ P x ≠ Q x) ∧
      (Set.Ioo (1/2 : ℝ) 1).Infinite ∧
      Set.InjOn (fun x : ℝ => x^2 + 1) (Set.Ioo (1/2 : ℝ) 1) := by
  sorry

end OMA.S_mo_331760
