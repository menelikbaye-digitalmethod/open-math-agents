import Mathlib

/-!
# Is there an non-finite etale map of varieties in char 0 with constant fiber size?

Source: https://mathoverflow.net/questions/160336
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_160336

open AlgebraicGeometry CategoryTheory

universe u

/-- The number of closed points in a scheme. -/
noncomputable def NumberOfClosedPoints (X : Scheme.{u}) : ℕ :=
  {x : X | IsClosed ({x} : Set X)}.ncard

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k],
      ∃ (X Y : Scheme.{u}) (x : X ⟶ Spec (CommRingCat.of k))
          (y : Y ⟶ Spec (CommRingCat.of k)) (f : X ⟶ Y),
        LocallyOfFiniteType x ∧ QuasiCompact x ∧ IsSeparated x ∧ IsIntegral X ∧
        LocallyOfFiniteType y ∧ QuasiCompact y ∧ IsSeparated y ∧ IsIntegral Y ∧
        (f ≫ y = x) ∧ Etale f ∧ ¬ IsFinite f ∧
        ∃ d : ℕ, ∀ y₀ : Y, IsClosed ({y₀} : Set Y) →
          NumberOfClosedPoints (f.fiber y₀) = d := by
  sorry

end OMA.S_mo_160336

