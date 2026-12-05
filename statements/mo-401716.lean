import Mathlib

/-!
# On weak Hahn-Banach smoothness

Source: https://mathoverflow.net/questions/401716
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_401716

/-- The real sequence space `ℓ₁`. -/
abbrev ell1 : Type := lp (fun _ : ℕ => ℝ) 1

/-- The subspace `K(ℓ₁)` of compact linear operators in `B(ℓ₁)`. -/
def compactOpsEll1 : Submodule ℝ (ell1 →L[ℝ] ell1) where
  carrier := {T | IsCompactOperator T}
  add_mem' hS hT := hS.add hT
  zero_mem' := isCompactOperator_zero
  smul_mem' c _ hT := hT.smul c

/-- A subspace `Y` of a real normed space `X` is weak Hahn-Banach smooth if every continuous
linear functional `y* ∈ Y*` that attains its norm on the unit sphere `S_Y` has a unique
norm-preserving extension to `X*`. -/
def IsWeakHahnBanachSmooth {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Submodule ℝ X) : Prop :=
  ∀ yStar : StrongDual ℝ Y,
    (∃ y : Y, ‖y‖ = 1 ∧ ‖yStar y‖ = ‖yStar‖) →
    ∃! xStar : StrongDual ℝ X,
      (∀ y : Y, xStar (y : X) = yStar y) ∧ ‖xStar‖ = ‖yStar‖

/-- Is `K(ℓ₁)` a weak Hahn-Banach smooth subspace of `B(ℓ₁)`? -/
theorem main : IsWeakHahnBanachSmooth compactOpsEll1 := by
  sorry

end OMA.S_mo_401716
