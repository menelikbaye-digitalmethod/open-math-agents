import Mathlib

namespace OMA.S_mo_350551

/-- Clamp a real number into the interval `[a,b]`. -/
def clamp (a b t : ℝ) : ℝ := min b (max a t)

/-- The extension operator that repeats endpoint values outside `[a,b]`. -/
def extension {X : Type*} (a b : ℝ) (u : ℝ → X) : ℝ → X :=
  fun t => u (clamp a b t)

/-- The clamp map is 1-Lipschitz, maps into `[a,b]`, fixes `[a,b]`, and the
resulting extension operator preserves the Lipschitz constant, extends the
original function on `[a,b]`, and is linear pointwise. -/
theorem main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
      (a b : ℝ) (hab : a ≤ b) (u : ℝ → X) (L : NNReal),
      LipschitzOnWith L u (Set.Icc a b) →
      LipschitzWith 1 (clamp a b) ∧
      (∀ t : ℝ, clamp a b t ∈ Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, clamp a b t = t) ∧
      LipschitzWith L (extension a b u) ∧
      (∀ t ∈ Set.Icc a b, extension a b u t = u t) ∧
      (∀ (v : ℝ → X) (t : ℝ),
        extension a b (u + v) t = extension a b u t + extension a b v t) ∧
      (∀ (c : ℝ) (t : ℝ),
        extension a b (c • u) t = c • extension a b u t) := by
  sorry

end OMA.S_mo_350551
