import Mathlib

/-!
# Extension of valuations and completion
Source: https://mathoverflow.net/questions/335356

A faithful formulation of the requested explicit description: after specifying
all extensions of the valuation and valuation-preserving identifications of the
completed local algebras, the values on the completion are exactly the values
of the extensions on the original element.
-/

namespace OMA.S_mo_335356

open UniformSpace

theorem main :
    ∀ (K L Γ : Type*) [Field K] [NumberField K] [Field L] [Algebra K L]
      [FiniteDimensional K L] [LinearOrderedCommGroupWithZero Γ] [Valued K Γ]
      (s : ℕ) (w : Fin s → Valuation L Γ),
      (∀ u : Valuation L Γ,
        u.comap (algebraMap K L) = Valued.v ↔ ∃ i, u = w i) →
      (∀ i, letI := Valued.mk' (w i)
        ∃ e : Completion L ≃+* Completion K,
          (∀ k : K, e ((algebraMap K L k : L) : Completion L) = (k : Completion K)) ∧
          ∀ x : Completion L, Valued.extensionValuation (e x) = Valued.extensionValuation x) →
      ∀ a : L,
      {t : Γ | ∃ f : L →+* Completion K, (∀ k : K, f (algebraMap K L k) = (k : Completion K)) ∧
        Valued.extensionValuation (f a) = t} = Set.range (fun i => w i a) := by
  sorry

end OMA.S_mo_335356
