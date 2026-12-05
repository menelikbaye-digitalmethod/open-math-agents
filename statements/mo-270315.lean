import Mathlib

/-!
# Sequences of flips and flops
Source: https://mathoverflow.net/questions/270315

Numerical formulation on the model Y just obtained by flipping. `N` is its space of numerical curve classes, `C` its closed cone of curves, and `d` is intersection with K_Y + D'. Index the small extremal contractions from Y under consideration by `I`; `push i` models numerical push-forward (only its kernel matters). The relative cone of an elementary contraction is one ray with nonzero generator `r i`. Relative ampleness for these contractions is tested by strict positivity on the nonzero relative cone (relative Kleiman criterion).

Iteration is conditional: this does not assert that another small negative contraction always exists. It characterizes the possible next contractions in terms of the negative generators, and separates their contracted curves from those of the flipped morphism.
-/
namespace OMA.S_mo_270315

def RelPos {N W : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup W] [Module ℝ W]
    (C : Set N) (f : N →ₗ[ℝ] W) (d : N →ₗ[ℝ] ℝ) : Prop :=
  ∀ x ∈ C, f x = 0 → x ≠ 0 → 0 < d x

theorem main : ∀ {N W I : Type*} [AddCommGroup N] [Module ℝ N] [AddCommGroup W] [Module ℝ W]
    (C : Set N) (push : I → N →ₗ[ℝ] W) (r : I → N) (d : N →ₗ[ℝ] ℝ),
    (∀ i, r i ≠ 0) →
    (∀ i x, (x ∈ C ∧ push i x = 0) ↔ ∃ t : ℝ, 0 ≤ t ∧ x = t • r i) →
    ∀ flipped : I, RelPos C (push flipped) d →
    ¬ RelPos C (push flipped) (-d) ∧
      ∀ i, d (r i) < 0 ↔ RelPos C (push i) (-d) ∧ i ≠ flipped ∧
        ∀ x ∈ C, push i x = 0 → push flipped x = 0 → x = 0 := by
  sorry

end OMA.S_mo_270315
