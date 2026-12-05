import Mathlib

/-! # Rigorous results on the method of multiple scales
Source: https://mathoverflow.net/questions/98753
-/

namespace OMA.S_mo_98753

/-- A residual-based accuracy guarantee for a two-time-scale approximation of an ODE.
The two partial derivatives are the values of the total derivative `D` on the
coordinate directions. -/
theorem main :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (F : ℝ → E → E) (u : ℝ → E) (V : ℝ × ℝ → E)
      (D : ℝ → (ℝ × ℝ →L[ℝ] E)) (ε T δ : ℝ) (L : NNReal),
      (∀ t ∈ Set.Ico 0 T, LipschitzWith L (F t)) →
      ContinuousOn u (Set.Icc 0 T) →
      (∀ t ∈ Set.Ico 0 T, HasDerivWithinAt u (F t (u t)) (Set.Ici t) t) →
      ContinuousOn (fun t : ℝ => V (t, ε * t)) (Set.Icc 0 T) →
      (∀ t ∈ Set.Ico 0 T, HasFDerivAt V (D t) (t, ε * t)) →
      (∀ t ∈ Set.Ico 0 T,
        ‖D t (1, 0) + ε • D t (0, 1) - F t (V (t, ε * t))‖ ≤ δ) →
      u 0 = V (0, 0) →
      ∀ t ∈ Set.Icc 0 T,
        ‖u t - V (t, ε * t)‖ ≤
          if L = 0 then δ * t else δ * (Real.exp ((L : ℝ) * t) - 1) / (L : ℝ) := by
  sorry

end OMA.S_mo_98753
