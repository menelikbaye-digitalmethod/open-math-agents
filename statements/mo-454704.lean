import Mathlib

/-!
# A column matching criterion for right-half-plane eigenvalues

Source: https://mathoverflow.net/questions/454704

In each row choose a column whose entry is at least the sum of the absolute
values of the other entries. If the chosen columns are distinct, permuting
those entries onto the diagonal puts every complex eigenvalue in the closed
right half plane.
-/

open scoped BigOperators

namespace OMA.S_mo_454704

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      (∃ p : Equiv.Perm (Fin n), ∀ i : Fin n,
        (∑ j ∈ Finset.univ.erase (p i), |A i j|) ≤ A i (p i)) →
      ∃ p : Equiv.Perm (Fin n), ∀ z : ℂ,
        Module.End.HasEigenvalue
          (Matrix.toLin' (fun i j : Fin n => (A i (p j) : ℂ))) z →
        0 ≤ z.re := by
  sorry

end OMA.S_mo_454704
