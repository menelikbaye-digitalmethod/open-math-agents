import Mathlib

/-! # A microlocal representation for quantum operator dynamics
Source: https://mathoverflow.net/questions/135826

Abstract correction lemma, applicable to L²-valued paths. `A` is the approximate
solution on microlocalized data `u`, `V` the bounded exact homogeneous evolution,
and `R` the linear equation residual (hD_t+P(t)), at each h. The correction
preserves the residual exactly and is uniformly O(h^∞) in time. The real scalar
structure also applies to complex Hilbert spaces by restriction of scalars.
-/
namespace OMA.S_mo_135826

/-- Uniform O(h^∞) on a time set, in norm. -/
def negligible {E : Type*} [NormedAddCommGroup E]
    (T : Set ℝ) (f : ℝ → ℝ → E) : Prop :=
  ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
    ∀ t ∈ T, ‖f h t‖ ≤ C * h ^ N

theorem main :
    ∀ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      (T : Set ℝ) (u : ℝ → E) (A : ℝ → ℝ → E)
      (V : ℝ → ℝ → (E →L[ℝ] E))
      (R : ℝ → ((ℝ → E) →ₗ[ℝ] (ℝ → F))) (M : ℝ),
      0 ≤ M →
      (∀ h t : ℝ, t ∈ T → ‖V h t‖ ≤ M) →
      (∀ h : ℝ, V h 0 = ContinuousLinearMap.id ℝ E) →
      (∀ h : ℝ, R h (fun t => V h t (u h - A h 0)) = 0) →
      negligible T (fun h => R h (A h)) →
      (∀ N : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
        ‖u h - A h 0‖ ≤ K * h ^ N) →
      let C : ℝ → ℝ → E := fun h t => A h t + V h t (u h - A h 0)
      (∀ h, C h 0 = u h) ∧
      (∀ h, R h (C h) = R h (A h)) ∧
      negligible T (fun h => R h (C h)) ∧
      negligible T (fun h t => C h t - A h t) := by sorry

end OMA.S_mo_135826
