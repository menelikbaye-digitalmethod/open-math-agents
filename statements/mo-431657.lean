import Mathlib

/-! Source: https://mathoverflow.net/questions/431657 -/

namespace OMA.S_mo_431657

open scoped Matrix

/-- The bilinear least-squares problem can fail to attain its infimum even
when the number of observations exceeds the total number of coordinates. -/
theorem main :
    ∃ (k l n : ℕ) (A : Fin n → Matrix (Fin k) (Fin l) ℝ) (b : Fin n → ℝ),
      k + l < n ∧ ¬ ∃ (x : Fin k → ℝ) (y : Fin l → ℝ),
        ∀ (u : Fin k → ℝ) (v : Fin l → ℝ),
          (∑ i, (b i - x ⬝ᵥ (A i *ᵥ y)) ^ 2) ≤
            ∑ i, (b i - u ⬝ᵥ (A i *ᵥ v)) ^ 2 := by sorry

end OMA.S_mo_431657
