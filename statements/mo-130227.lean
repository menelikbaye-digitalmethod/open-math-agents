import Mathlib

/-!
# Tenacious structure
Source: https://mathoverflow.net/questions/130227

A line through p has two other points, p + v and p - v. An affine
hyperplane is the level set of a nonzero linear functional.
-/

namespace OMA.S_mo_130227

theorem main : ¬ ∀ (d : ℕ), 0 < d →
    ∀ (p : Fin d → ZMod 3) (X : Set (Fin d → ZMod 3)),
      p ∉ X →
      (∀ v : Fin d → ZMod 3, v ≠ 0 → (p + v ∈ X ↔ p - v ∉ X)) →
      ∃ (a : Fin d → ZMod 3) (b : ZMod 3), a ≠ 0 ∧
        ∀ x, (∑ i, a i * x i) = b → x ∈ X := by sorry

end OMA.S_mo_130227
