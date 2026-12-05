import Mathlib

/-!
# Detecting smoothness of differential forms by low-dimensional pullbacks

Source: https://mathoverflow.net/questions/182129
Credit: @romechenko

Smoothness can be checked in charts, so the target and test manifolds are
represented by open subsets of finite-dimensional real coordinate spaces.
The pullback acts on alternating forms by precomposing with the derivative
in every argument, as clarified in the discussion of the original question.
-/

namespace OMA.S_mo_182129

abbrev Coord (n : ℕ) := Fin n → ℝ

abbrev Form (n k : ℕ) := ContinuousAlternatingMap ℝ (Coord n) ℝ (Fin k)

theorem main :
    ∀ (n k : ℕ), 1 ≤ k →
      ∀ (V : Set (Coord n)), IsOpen V →
        ∀ (ω : Coord n → Form n k),
          (∀ (m : ℕ), m ≤ k →
            ∀ (U : Set (Coord m)), IsOpen U →
              ∀ (f : Coord m → Coord n), ContDiffOn ℝ ⊤ f U → Set.MapsTo f U V →
                ContDiffOn ℝ ⊤
                  (fun p => (ω (f p)).compContinuousLinearMap (fderivWithin ℝ f U p)) U) →
          ContDiffOn ℝ ⊤ ω V := by
  sorry

end OMA.S_mo_182129
