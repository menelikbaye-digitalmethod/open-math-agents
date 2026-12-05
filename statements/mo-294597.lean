import Mathlib

/-!
# Why c.p.c order zero maps induce morphism between cuntz semigroups

Source: https://mathoverflow.net/questions/294597
Credit: @marcusbuffett

Entrywise amplification commutes with block sum for every completely positive
map. Order zero supplies the additional orthogonality needed to identify
the sum of two positive elements with their block sum in Cuntz comparison.
A rectangular matrix of square roots implements that identification.
An average of coordinate projections is completely positive and contractive
but can send orthogonal positive elements to nonorthogonal elements.
-/

namespace OMA.S_mo_294597

open scoped CStarAlgebra ComplexOrder Matrix

/-- An order-zero map preserves orthogonality of positive elements. -/
def PreservesOrthogonality {A B : Type*} [Zero A] [LE A] [Mul A] [Zero B] [Mul B]
    (φ : A → B) : Prop :=
  ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = 0 → φ a * φ b = 0

theorem main :
    (∀ (A B : Type*) [CStarAlgebra A] [CStarAlgebra B] [PartialOrder A] [PartialOrder B]
      [StarOrderedRing A] [StarOrderedRing B] (φ : A →CP B),
      (∀ (m n : ℕ) (X : Matrix (Fin m) (Fin m) A) (Y : Matrix (Fin n) (Fin n) A),
        (Matrix.fromBlocks X 0 0 Y).map φ = Matrix.fromBlocks (X.map φ) 0 0 (Y.map φ)) ∧
      (PreservesOrthogonality φ →
        ∀ a b : A, 0 ≤ a → 0 ≤ b → a * b = 0 →
          ∃ R : Matrix (Fin 1) (Fin 2) B,
            R * Rᴴ = !![φ (a + b)] ∧
            Rᴴ * R = !![φ a, 0; 0, φ b])) ∧
    ∃ φ : (ℂ × ℂ) →CP ℂ, (∀ x, ‖φ x‖ ≤ ‖x‖) ∧ ¬ PreservesOrthogonality φ := by
  sorry

end OMA.S_mo_294597
