import Mathlib

/-!
# Extending a map from a simplex times a horn

Source: https://mathoverflow.net/questions/408690
Credit: @marcusbuffett
-/

open CategoryTheory
open scoped Simplicial MonoidalCategory

namespace OMA.S_mo_408690

/-- For every Kan complex, a map from the product of a simplex and a
horn extends over the product of the two simplices. -/
theorem main :
    ∀ (n m : ℕ) (k : Fin (m + 2)) (K : SSet) [SSet.KanComplex K]
      (f : (Δ[n] ⊗ (Λ[m + 1, k] : SSet)) ⟶ K),
      ∃ F : (Δ[n] ⊗ Δ[m + 1]) ⟶ K, (Δ[n] ◁ Λ[m + 1, k].ι) ≫ F = f := by
  sorry

end OMA.S_mo_408690
