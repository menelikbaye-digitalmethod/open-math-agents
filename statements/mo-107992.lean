import Mathlib

/-!
# Relation between solution of a linear program and its perturbation

Source: https://mathoverflow.net/questions/107992
Credit: @yhay81

The question considers the linear program `max_j c' x_j` over finitely many points
`x_1, ..., x_m` of `ℝ^n`, with optimum attained at `x_{j₁}`, and a perturbed program
`max_j d' y_j` with `‖c - d‖ < δ` and `‖x_j - y_j‖ < ε` for every `j`, with optimum attained
at `y_{j₂}`. It asks for upper bounds on `‖x_{j₁} - y_{j₂}‖`.

Stated here: the existence of such a bound in terms of the perturbation sizes, that is, for
all `n`, `m` and all `δ, ε > 0` there is a constant `B` with `‖x_{j₁} - y_{j₂}‖ ≤ B` under
exactly these conditions. A comment on the question says no such bound exists, even when
`y_j = x_j` for all `j`: take `x₁ = -x₂ = M` with `c = δ/3` and `d = -δ/3`, so the optimum
jumps from `x₁` to `x₂` while `M` is arbitrary. The statement is therefore expected to be
false.

Not stated here: bounds that depend on the points themselves (such as the diameter of the
point set), conditions on the angle between `c` and `d` raised in a later comment, and the
remark that the optimal value (as opposed to the optimizer) changes little.
-/

namespace OMA.S_mo_107992

/-- The location of the maximizer of a finite linear program moves by an amount bounded in
terms of the sizes `δ` and `ε` of the perturbations of the objective and of the points. -/
theorem main : ∀ (n m : ℕ) (δ ε : ℝ), 0 < δ → 0 < ε → ∃ B : ℝ,
    ∀ (x y : Fin m → EuclideanSpace ℝ (Fin n)) (c d : EuclideanSpace ℝ (Fin n))
      (j₁ j₂ : Fin m),
      ‖c - d‖ < δ → (∀ j, ‖x j - y j‖ < ε) →
      (∀ j, inner ℝ c (x j) ≤ inner ℝ c (x j₁)) →
      (∀ j, inner ℝ d (y j) ≤ inner ℝ d (y j₂)) →
      ‖x j₁ - y j₂‖ ≤ B := by
  sorry

end OMA.S_mo_107992
