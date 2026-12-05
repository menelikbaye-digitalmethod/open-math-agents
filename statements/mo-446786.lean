import Mathlib

/-!
# Product of locally Borel sets

Source: Andromeda, MathOverflow 446786, May 2023.
https://mathoverflow.net/questions/446786/product-of-locally-borel-sets-locally-borel

The Borel sets on the product come from its product topology. The regular
Radon product is characterized on compact rectangles. Regularity on the
product then determines its values on open sets and on all Borel sets.
-/

namespace OMA.S_mo_446786

open Set MeasureTheory

universe u v

/-- A set whose intersection with every finite-measure Borel set is Borel. -/
def LocallyBorel {X : Type*} [TopologicalSpace X] (μ : @Measure X (borel X))
    (E : Set X) : Prop :=
  letI : MeasurableSpace X := borel X
  ∀ A : Set X, MeasurableSet A → μ A < ⊤ → MeasurableSet (E ∩ A)

/-- Does the product of locally Borel sets remain locally Borel for the
Radon product of two given Radon measures? -/
theorem main : ∀ (X : Type u) (Y : Type v)
    [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y],
    letI : MeasurableSpace X := borel X
    letI : MeasurableSpace Y := borel Y
    letI : MeasurableSpace (X × Y) := borel (X × Y)
    ∀ (μ : Measure X) (ν : Measure Y) (ρ : Measure (X × Y)),
      μ.Regular → ν.Regular → ρ.Regular →
      (∀ (K : Set X) (L : Set Y), IsCompact K → IsCompact L →
        ρ (K ×ˢ L) = μ K * ν L) →
      ∀ (E : Set X) (F : Set Y), LocallyBorel μ E → LocallyBorel ν F →
        LocallyBorel ρ (E ×ˢ F) := by
  sorry

end OMA.S_mo_446786
