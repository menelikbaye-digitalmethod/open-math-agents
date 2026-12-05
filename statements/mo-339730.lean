import Mathlib

/-!
# Complementability of finite dimensional subspaces

Source: https://mathoverflow.net/questions/339730
Credit: @ssepic

The question: suppose `X` is a separable infinite dimensional Banach space and `E` a finite
dimensional subspace which is `c`-complemented in `X`. Is the following true? For any `ε > 0`
one can find `x ∉ E` such that `span {E, x}` is `(c + ε)`-complemented in `X`. (The post notes
that this is obviously true in Hilbert spaces; the side question about reflexivity is not
stated here.)

Formalization notes:
* Banach spaces are taken over `ℝ` (the post does not name the scalar field).
* A subspace `F` is `c`-complemented when there is a bounded linear projection of `X` onto `F`
  of norm at most `c`: a continuous linear `P : X → X` with range in `F`, `P x = x` for
  `x ∈ F`, and `‖P‖ ≤ c`.
* We assume `1 ≤ c`. A nonzero projection has norm at least `1`, so this is automatic when
  `E ≠ 0`; for `E = 0` it excludes the degenerate case `c < 1` (where `E = 0` is
  `0`-complemented by `P = 0` but no line is `(c + ε)`-complemented for small `ε`), which is
  clearly not what the post intends.
* `span {E, x}` is `E ⊔ ℝ ∙ x`.
* The statement is the affirmative answer.
-/

namespace OMA.S_mo_339730

/-- `F` is `c`-complemented in `X`: there is a bounded projection onto `F` of norm `≤ c`. -/
def IsCComplemented {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (c : ℝ) (F : Submodule ℝ X) : Prop :=
  ∃ P : X →L[ℝ] X, (∀ x, P x ∈ F) ∧ (∀ x ∈ F, P x = x) ∧ ‖P‖ ≤ c

/-- In a separable infinite dimensional real Banach space, a `c`-complemented finite
dimensional subspace `E` extends, for every `ε > 0`, to a `(c + ε)`-complemented subspace
`span {E, x}` with `x ∉ E`. -/
theorem main :
    ∀ (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [TopologicalSpace.SeparableSpace X], ¬ FiniteDimensional ℝ X →
    ∀ (E : Submodule ℝ X), FiniteDimensional ℝ E →
    ∀ c : ℝ, 1 ≤ c → IsCComplemented c E →
    ∀ ε : ℝ, 0 < ε → ∃ x : X, x ∉ E ∧ IsCComplemented (c + ε) (E ⊔ ℝ ∙ x) := by
  sorry

end OMA.S_mo_339730
