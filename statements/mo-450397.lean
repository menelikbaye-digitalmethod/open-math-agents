import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.RingTheory.RamificationInertia.Ramification

/-!
Source: https://mathoverflow.net/questions/450397
We state the proposed negative answer, with unramified taken at both finite
and infinite places. The maximality condition is containment up to
base-field embedding of each finite everywhere unramified Galois extension.
-/
open scoped NumberField

namespace OMA.S_mo_450397

def EverywhereUnramified (F L : Type) [Field F] [Field L]
    [NumberField F] [NumberField L] [Algebra F L] : Prop :=
  (∀ P : Ideal (𝓞 L), P.IsPrime → P ≠ ⊥ → P.ramificationIdx (𝓞 F) = 1) ∧
  IsUnramifiedAtInfinitePlaces F L

def IsMaximalUnramifiedRealization (G : Type) [Group G] : Prop :=
  ∃ (F L : Type) (_ : Field F) (_ : Field L) (_ : NumberField F) (_ : NumberField L)
    (_ : Algebra F L), IsGalois F L ∧ EverywhereUnramified F L ∧
      Nonempty ((L ≃ₐ[F] L) ≃* G) ∧
      ∀ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E),
        IsGalois F E → EverywhereUnramified F E → Nonempty (E →ₐ[F] L)

theorem main :
    ∃ (G : Type) (_ : Group G), Finite G ∧ ¬ IsMaximalUnramifiedRealization G := by
  sorry

end OMA.S_mo_450397
