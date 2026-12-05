import Mathlib

/-!
# Distance comparison for reflection across a Lipschitz graph

D. Harutyunyan, T. Mengesha, H. Mikayelyan, and J. M. Scott,
*Fractional Korn's inequalities without boundary conditions*, Lemma A.1.
https://arxiv.org/abs/2302.14588

In horizontal and vertical coordinates, the inverse of the paper's reflection
sends the vertical coordinate a to f(x) + (f(x) - a) / λ. Between any two
points of the epigraph, the original distance is controlled by the distance
from the reflected first point to the second point. The constant depends
only on the reflection parameter and the Lipschitz bound.
-/

namespace OMA.S_arxiv_2302_14588

abbrev Horizontal (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def separation {n : ℕ} (x y : Horizontal n) (a b : ℝ) : ℝ :=
  Real.sqrt (dist x y ^ 2 + (a - b) ^ 2)

theorem main : ∀ (lam : ℝ) (_hlam : 0 < lam) (M : NNReal),
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Horizontal n → ℝ) (_hf : LipschitzWith M f)
      (x y : Horizontal n) (a b : ℝ), f x < a → f y < b →
      separation x y a b ≤ C * separation x y (f x + (f x - a) / lam) b := by
  sorry

end OMA.S_arxiv_2302_14588
