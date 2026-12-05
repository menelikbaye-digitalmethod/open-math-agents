import Mathlib

/-!
# Sharp simultaneous Schatten prefix bounds

Source: https://mathoverflow.net/questions/490183/

Schatten membership and norm are expressed through approximation numbers.
For compact operators between Hilbert spaces these are the singular values.
The bound is stated in p-th powers, with exponent min(p/2, 1).
-/

namespace OMA.S_mo_490183

open scoped BigOperators InnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F]

/-- The distance to operators of rank at most n, with zero-based indexing. -/
noncomputable def approximationNumber (A : E →L[ℂ] F) (n : ℕ) : ℝ :=
  sInf {r | ∃ B : E →L[ℂ] F,
    Module.rank ℂ (LinearMap.range B.toLinearMap) ≤ (n : Cardinal) ∧ r = ‖A - B‖}

/-- The p-th power of the Schatten norm, allowed to be infinite. -/
noncomputable def schattenPower (p : ℝ) (A : E →L[ℂ] F) : ENNReal :=
  ∑' n : ℕ, ENNReal.ofReal ((approximationNumber A n) ^ p)

theorem main :
    ∀ {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
      [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F],
    ∀ (p : ℝ) (N : ℕ) (A : Fin N → E →L[ℂ] F),
      1 ≤ p → 0 < N →
      (∀ i, schattenPower p (A i) ≠ ⊤) →
      (∀ i j, i ≠ j → ∀ x y, ⟪A i x, A j y⟫_ℂ = 0) →
      ∃ σ : Equiv.Perm (Fin N),
        ∀ (k : ℕ) (hk : k ≤ N),
          schattenPower p (∑ i : Fin k, A (σ (Fin.castLE hk i))) ≤
            ENNReal.ofReal (Real.rpow (k / (N : ℝ)) (min (p / 2) 1)) *
              schattenPower p (∑ i : Fin N, A i) := by
  sorry

end OMA.S_mo_490183
