import Mathlib

/-!
# Kouchnirenko's theorem for non-generic polynomials
[Source](https://mathoverflow.net/questions/445566)
-/

namespace OMA.S_mo_445566

noncomputable def newtonPolytope {k : ℕ} (f : AddMonoidAlgebra ℂ (Fin k → ℤ)) : Set (Fin k → ℝ) :=
  convexHull ℝ ((fun m j => (m j : ℝ)) '' (f.coeff.support : Set (Fin k → ℤ)))

def minkowskiSum {k : ℕ} (P : Fin k → Set (Fin k → ℝ)) : Set (Fin k → ℝ) :=
  {x | ∃ p : Fin k → (Fin k → ℝ), (∀ i, p i ∈ P i) ∧ ∑ i, p i = x}

noncomputable def evalLaurent {k : ℕ} (x : Fin k → ℂˣ) (f : AddMonoidAlgebra ℂ (Fin k → ℤ)) : ℂ :=
  f.coeff.sum fun m c => c * ∏ j, (x j : ℂ) ^ (m j)

theorem main : ∀ (k : ℕ), 0 < k → ∀ (f : Fin k → AddMonoidAlgebra ℂ (Fin k → ℤ)),
    (¬ ∃ x : Fin k → ℂˣ, ∀ i, evalLaurent x (f i) = 0) →
    MeasureTheory.volume (minkowskiSum (fun i => newtonPolytope (f i))) = 0 := by
  sorry

end OMA.S_mo_445566
