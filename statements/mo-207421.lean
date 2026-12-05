import Mathlib

/-! # When an envelope of a family of lines exists?
https://mathoverflow.net/questions/207421

For the continuous characteristic envelope (line and parameter-derivative equations),
allow determinant zeros as long as regular parameters are dense. The criterion at each
singular parameter is a finite relative limit of the explicit Cramer coordinates.
-/
namespace OMA.S_mo_207421
open Set Filter Topology

theorem main : ∀ (I : Set ℝ), I.OrdConnected → I.Nontrivial →
    ∀ (a b c A B C : ℝ → ℝ),
    (∀ t ∈ I, HasDerivWithinAt a (A t) I t ∧ HasDerivWithinAt b (B t) I t ∧
      HasDerivWithinAt c (C t) I t) →
    ContinuousOn A I → ContinuousOn B I → ContinuousOn C I →
    (∀ t ∈ I, a t ^ 2 + b t ^ 2 ≠ 0) →
    let D := fun t : I => a t * B t - A t * b t
    let R : Set I := {t | D t ≠ 0}
    let K := fun t : R => ((b t.val * C t.val - B t.val * c t.val) / D t.val,
                            (A t.val * c t.val - a t.val * C t.val) / D t.val)
    Dense R → ((∃! E : I → ℝ × ℝ, Continuous E ∧ ∀ t : I,
      a t * (E t).1 + b t * (E t).2 + c t = 0 ∧
      A t * (E t).1 + B t * (E t).2 + C t = 0) ↔
      ∀ t : I, D t = 0 → ∃ z : ℝ × ℝ,
        Tendsto K (comap (Subtype.val : R → I) (𝓝 t)) (𝓝 z)) := by sorry

end OMA.S_mo_207421
