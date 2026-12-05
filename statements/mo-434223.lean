import Mathlib

/-! # Noether's theorem in the critical heat equation
https://mathoverflow.net/questions/434223 -/
namespace OMA.S_mo_434223

abbrev Space (N : ℕ) := Fin N → ℝ
noncomputable def direction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) (f : E → ℝ) (x : E) := fderiv ℝ f x v
noncomputable def basis {N : ℕ} (i : Fin N) : Space N := Pi.single i 1
noncomputable def lap {N : ℕ} (f : Space N → ℝ) (x : Space N) :=
  ∑ i, direction (basis i) (direction (basis i) f) x
noncomputable def exponent (N : ℕ) : ℝ := ((N : ℝ) + 2) / ((N : ℝ) - 2)

/-- The infinitesimal generator of any smooth one-parameter family of positive
stationary solutions is in the kernel of the linearization at its base point. -/
theorem main : ∀ (N : ℕ), 2 < N → ∀ (F : ℝ × Space N → ℝ),
    ContDiff ℝ 3 F → (∀ z, 0 < F z) →
    (∀ t x, lap (fun y => F (t, y)) x + F (t, x) ^ exponent N = 0) →
    ∀ x, let U := fun y => F (0, y)
         let φ := fun y => deriv (fun t => F (t, y)) 0
         lap φ x + exponent N * U x ^ (exponent N - 1) * φ x = 0 := by sorry

end OMA.S_mo_434223
