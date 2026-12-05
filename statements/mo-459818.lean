import Mathlib

namespace OMA.S_mo_459818

open Matrix
open scoped Matrix.Norms.Elementwise
open scoped ContDiff

abbrev E (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

theorem main : ∀ (n : ℕ) (g : E n → Mat n), ContDiff ℝ ∞ g → (∀ x, (g x).PosDef) →
    ∀ x, (∀ i j k : Fin n,
      (∑ s, (g x s i * (fderiv ℝ g x (Pi.single s 1)) j k -
             g x s k * (fderiv ℝ g x (Pi.single s 1)) j i)) = 0) ↔
      (∀ a b : E n, (fderiv ℝ g x ((g x) *ᵥ a)) *ᵥ b =
                    (fderiv ℝ g x ((g x) *ᵥ b)) *ᵥ a) := by
  sorry

end OMA.S_mo_459818
