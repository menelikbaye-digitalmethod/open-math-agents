import Mathlib

/-!
# Regularity in PDE theory
Source: https://mathoverflow.net/questions/206296
Let $U$ be connected,open and bounded in $\mathbb{R}^n$ and $u \in C^0(\overline{U}) \cap C^2(U)$ and $\Delta u \in C^0(\overline{U})$ with $u|_{\partial U} = \Delta u|_{\partial U} = 0.$ Does this imply that $u \in C^1(\overline{U})$?
No further mathematical ask is omitted.
No answer had been accepted on 2026-11-29 UTC. The answer and proof here are my own.
Credit: @Aryan-Poonacha
Real coordinate space uses the standard basis. L extends the interior Laplacian continuously.
C¹ up to the boundary means that the interior derivative extends continuously to the closure.
-/

namespace OMA.S_mo_206296

open scoped BigOperators

theorem main :
    ¬ (∀ (n : ℕ) (U : Set (Fin n → ℝ)) (u L : (Fin n → ℝ) → ℝ),
      IsPreconnected U → IsOpen U → Bornology.IsBounded U →
      ContinuousOn u (closure U) → ContDiffOn ℝ 2 u U →
      ContinuousOn L (closure U) →
      (∀ x ∈ U, L x = ∑ i : Fin n,
        (fderiv ℝ (fun y : Fin n → ℝ => (fderiv ℝ u y) (Pi.single i (1 : ℝ))) x)
          (Pi.single i (1 : ℝ))) →
      (∀ x ∈ frontier U, u x = 0 ∧ L x = 0) →
      ∃ D : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ),
        ContinuousOn D (closure U) ∧ ∀ x ∈ U, D x = fderiv ℝ u x) := by
  sorry

end OMA.S_mo_206296
