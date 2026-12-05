import Mathlib

/-!
# Analytic families of compact self-adjoint operators: eigenvalue extension

Source: https://mathoverflow.net/questions/302651

Given a real-analytic family `A : ℝ → (H →L[ℂ] H)` of compact self-adjoint operators on a
complex Hilbert space `H`, Kato's perturbation theory shows that any nonzero eigenvalue extends
locally as an analytic function as long as it stays nonzero. Does there exist an analytic
family `A(t)` of compact self-adjoint operators and an analytic nonzero eigenvalue branch
`λ(t)` on `(0, δ)` approaching `0` as `t → 0⁺` that cannot be extended to an analytic
eigenvalue branch on any open interval `(-ε, ε)` around `0`?
-/

namespace OMA.S_mo_302651

open Filter Topology

/-- Existence of a complex Hilbert space `H`, an everywhere real-analytic family `A` of compact
self-adjoint operators on `H`, and an analytic nonzero eigenvalue branch `λ` on `(0, δ)` tending
to `0` at `0⁺` that admits no analytic extension as an eigenvalue branch to any interval
`(-ε, ε)`. -/
theorem main :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : ℝ → (H →L[ℂ] H)) (δ : ℝ) (lam : ℝ → ℝ),
      0 < δ ∧
      (∀ t : ℝ, AnalyticAt ℝ A t) ∧
      (∀ t : ℝ, IsCompactOperator (A t)) ∧
      (∀ t : ℝ, IsSelfAdjoint (A t)) ∧
      AnalyticOnNhd ℝ lam (Set.Ioo 0 δ) ∧
      (∀ t ∈ Set.Ioo 0 δ, lam t ≠ 0 ∧ ∃ v : H, v ≠ 0 ∧ A t v = (lam t : ℂ) • v) ∧
      Tendsto lam (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      (∀ (ε : ℝ), 0 < ε → ∀ (mu : ℝ → ℝ),
        AnalyticOnNhd ℝ mu (Set.Ioo (-ε) ε) →
        (∀ t ∈ Set.Ioo 0 (min δ ε), mu t = lam t) →
        ∃ t ∈ Set.Ioo (-ε) ε, ¬ ∃ v : H, v ≠ 0 ∧ A t v = (mu t : ℂ) • v) := by
  sorry

end OMA.S_mo_302651
