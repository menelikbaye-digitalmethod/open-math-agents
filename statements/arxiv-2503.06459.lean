import Mathlib

/-!
Source: https://arxiv.org/abs/2503.06459 (Lemma C.4)

Deterministically approximating the volume of a Kostka polytope, Appendix C, Lemma C.4:
for every positive real number `z`, `|log(1 - exp(-z))| ≤ max {1, log(2/z)}`.
-/

namespace OMA.S_arxiv_2503_06459

/-- Lemma C.4: for every real `z > 0`, `|log(1 - exp(-z))| ≤ max {1, log(2/z)}`. -/
theorem main : ∀ z : ℝ, 0 < z →
    |Real.log (1 - Real.exp (-z))| ≤ max 1 (Real.log (2 / z)) := by
  sorry

end OMA.S_arxiv_2503_06459
