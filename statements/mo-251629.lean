import Mathlib

/-!
# Separately convex decreasing homogeneous functions

Source: https://mathoverflow.net/questions/251629
Credit: @marcusbuffett

A counterexample in dimension four answers the question. Each coordinate
restriction is convex, strictly decreasing, and twice continuously
differentiable, including at the boundary from within the orthant.
-/
namespace OMA.S_mo_251629

def orthant : Set (Fin 4 → ℝ) := {x | ∀ i, 0 ≤ x i}

theorem main : ∃ f : (Fin 4 → ℝ) → ℝ,
    (∀ x ∈ orthant, ∀ t : ℝ, 0 ≤ t → f (t • x) = t * f x) ∧
    (∀ x ∈ orthant, ∀ i, let g := fun t => f (Function.update x i t)
      ConvexOn ℝ (Set.Ici 0) g ∧ StrictAntiOn g (Set.Ici 0) ∧
        ∀ t ∈ Set.Ici 0, ContDiffWithinAt ℝ 2 g (Set.Ici 0) t) ∧
    ¬ QuasiconvexOn ℝ orthant f := by sorry

end OMA.S_mo_251629
