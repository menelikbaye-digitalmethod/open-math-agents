import Mathlib

/-!
# Differentiable non-convex function whose gradient has a prescribed modulus of continuity

Source: https://mathoverflow.net/questions/478579

Let `α := exp (-(1 + √2))` and define `ψ : ℝ₊ → ℝ₊` by `ψ(0) = 0`, `ψ(x) = x |ln x|^2` on
`(0, α]`, and `ψ(x) = x - 2 α ln α` on `(α, ∞)`. For any dimension `d ≥ 1`, does there exist
`V : ℝ^d → ℝ` such that:
1. `V` is differentiable and not convex,
2. `exp (-V)` is Lebesgue integrable on `ℝ^d`,
3. there exists `C > 0` with `V x ≥ -C` and `|V x| + ‖∇V x‖^2 ≤ C (1 + ‖x‖^2)` for all `x`,
4. `‖∇V x - ∇V y‖^2 ≤ C * ψ (‖x - y‖^2)` for all `x, y`,
5. `∇V` is not locally Lipschitz?
-/

namespace OMA.S_mo_478579

noncomputable def psi (x : ℝ) : ℝ :=
  let α := Real.exp (-(1 + Real.sqrt 2))
  if x ≤ 0 then 0
  else if x ≤ α then x * (Real.log x) ^ 2
  else x - 2 * α * Real.log α

theorem main : ∀ (d : ℕ), 0 < d →
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
      Differentiable ℝ V ∧
      ¬ ConvexOn ℝ Set.univ V ∧
      MeasureTheory.Integrable (fun x => Real.exp (-V x)) ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x, -C ≤ V x ∧ |V x| + ‖gradient V x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)) ∧
        (∀ x y, ‖gradient V x - gradient V y‖ ^ 2 ≤ C * psi (‖x - y‖ ^ 2))) ∧
      ¬ LocallyLipschitz (gradient V) := by
  sorry

end OMA.S_mo_478579
