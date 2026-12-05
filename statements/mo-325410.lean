import Mathlib

/-! Source: https://mathoverflow.net/questions/325410 -/

namespace OMA.S_mo_325410

open Matrix

/-- The embedding picks the rows indexed by the ones on the diagonal of D. -/
noncomputable def selected {m n : ℕ} (e : Fin n ↪ Fin m) :
    Matrix (Fin m) (Fin m) ℂ := by
  classical
  exact diagonal (fun i => if i ∈ Set.range e then 1 else 0)

def rows {m n : ℕ} (e : Fin n ↪ Fin m) (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n) (Fin m) ℂ := fun i j => A (e i) j

/-- The characteristic polynomial of Aᴴ D A + M is recoverable using
only diagonal products and determinants of order equal to the number
of ones in D. Taking its least real root includes eigenvalues at the
exceptional shifts, where the displayed formula has removable poles. -/
theorem main : ∀ (m n : ℕ) (e : Fin n ↪ Fin m)
    (A : Matrix (Fin m) (Fin m) ℂ) (d : Fin m → ℝ),
    let C := Aᴴ * selected e * A + diagonal (fun i => (d i : ℂ))
    let U := rows e A
    (∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      C.charpoly.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det) ∧
    ∀ p : Polynomial ℂ, (∀ t : ℂ, (∀ i, t ≠ (d i : ℂ)) →
      p.eval t = (∏ i, (t - (d i : ℂ))) *
        (1 - U * diagonal (fun i => (t - (d i : ℂ))⁻¹) * Uᴴ).det) →
      p = C.charpoly := by sorry

end OMA.S_mo_325410
