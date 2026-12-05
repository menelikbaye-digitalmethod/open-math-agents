import Mathlib

/-!
# Measurable selection of subdifferential of convex function

Let $(X, \Sigma)$ be a measurable space, and let $f : X \times \mathbb{R}^n \to \mathbb{R}$
be a $(\Sigma \otimes \mathcal{B}(\mathbb{R}^n))$-measurable function such that
$y \mapsto f(x, y)$ is convex on $\mathbb{R}^n$ for every $x \in X$.
Does there exist a $(\Sigma \otimes \mathcal{B}(\mathbb{R}^n))$-measurable map
$g : X \times \mathbb{R}^n \to \mathbb{R}^n$ such that $g(x, y) \in \partial f(x, \cdot)(y)$
for every $(x, y) \in X \times \mathbb{R}^n$, i.e.
$$\sum_{i=1}^n g(x, y)_i v_i \le f(x, y + v) - f(x, y) \quad \forall v \in \mathbb{R}^n?$$

Source: https://mathoverflow.net/questions/496033
Credit: @CydeWeys
-/

namespace OMA.S_mo_496033

theorem main :
    ∀ (X : Type) [MeasurableSpace X] (n : ℕ) (f : X × (Fin n → ℝ) → ℝ),
      Measurable f →
      (∀ x : X, ConvexOn ℝ Set.univ (fun y => f (x, y))) →
      ∃ g : X × (Fin n → ℝ) → (Fin n → ℝ),
        Measurable g ∧
        ∀ (x : X) (y v : Fin n → ℝ),
          (∑ i : Fin n, g (x, y) i * v i) ≤ f (x, y + v) - f (x, y) := by
  sorry

end OMA.S_mo_496033
