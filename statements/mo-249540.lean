import Mathlib

/-!
# MathOverflow 249540: Projection on smooth manifold

Source: https://mathoverflow.net/questions/249540
Credit: @YevhenDiachenko0

`M` is a smooth (C^∞) embedded submanifold of Euclidean space `ℝⁿ`, in the standard local form:
near each of its points it is the zero set of a smooth map `F : ℝⁿ → ℝᵐ` whose derivative is
surjective at the points of `M` (the dimension may vary between components). `d(x, ·)` is the
Euclidean distance. The post recalls that every `x̂ ∈ M` has a neighbourhood `U` such that each
`x ∈ U` has a unique nearest point `x̄ ∈ M` (global minimum of `d(x, ·)` on `M`), and asks whether
`U` can be chosen so small that `d(x, ·)` has no other local minimum on `M` within `U`.
`main` asserts yes, together with the recalled uniqueness: for `x ∈ U` there is `x̄ ∈ M` with
`d(x, x̄) < d(x, z)` for every other `z ∈ M`, and every local minimiser of `d(x, ·)` on `M` lying in
`U` equals `x̄`.
-/

namespace OMA.S_mo_249540

/-- `M ⊆ ℝⁿ` is a smooth embedded submanifold: near each of its points it is the zero set of a
smooth map `F : ℝⁿ → ℝᵐ` whose derivative is surjective at the points of `M`. -/
def IsSmoothSubmanifold {n : ℕ} (M : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ p ∈ M, ∃ W ∈ nhds p, ∃ (m : ℕ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)),
    ContDiff ℝ (⊤ : ℕ∞) F ∧ (∀ y ∈ M ∩ W, Function.Surjective (fderiv ℝ F y)) ∧
    M ∩ W = {y | F y = 0} ∩ W

theorem main : ∀ (n : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))), IsSmoothSubmanifold M →
    ∀ x₀ ∈ M, ∃ U ∈ nhds x₀, ∀ x ∈ U, ∃ xbar ∈ M,
      (∀ z ∈ M, z ≠ xbar → dist x xbar < dist x z) ∧
      (∀ y ∈ M ∩ U, IsLocalMinOn (fun z => dist x z) M y → y = xbar) := by
  sorry

end OMA.S_mo_249540
