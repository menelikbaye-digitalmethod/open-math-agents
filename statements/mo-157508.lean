import Mathlib

/-! Source: https://mathoverflow.net/questions/157508 -/

namespace OMA.S_mo_157508

open scoped Matrix BigOperators

noncomputable def scaledProfile {n : ℕ} (eig : ℝ) (v : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-eig * t) * x t i / v i

noncomputable def mixingRate {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (i j : Fin n) : ℝ :=
  A i j * v j / v i

/-- The positive eigenvector of a Metzler system determines the coordinate scales for which the rescaled dynamics are weighted averaging. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (eig : ℝ) (v : Fin n → ℝ),
    (∀ i j, i ≠ j → 0 ≤ A i j) →
    eig < 0 → (∀ i, 0 < v i) → A *ᵥ v = eig • v →
    ∀ (x : ℝ → Fin n → ℝ) (t : ℝ),
      (∀ i, HasDerivAt (fun s => x s i) ((A *ᵥ x t) i) t) →
      (∀ i, HasDerivAt (fun s => scaledProfile eig v x s i)
        (∑ j, mixingRate A v i j *
          (scaledProfile eig v x t j - scaledProfile eig v x t i)) t) ∧
      (∀ i, (∀ j, scaledProfile eig v x t j ≤ scaledProfile eig v x t i) →
        deriv (fun s => scaledProfile eig v x s i) t ≤ 0) ∧
      (∀ i, (∀ j, scaledProfile eig v x t i ≤ scaledProfile eig v x t j) →
        0 ≤ deriv (fun s => scaledProfile eig v x s i) t) := by sorry

end OMA.S_mo_157508
