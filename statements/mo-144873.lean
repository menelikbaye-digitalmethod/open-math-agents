import Mathlib

namespace OMA.S_mo_144873

noncomputable def coverMap {R : Type*} [CommRing R] {n : ℕ} (f : Fin n → R) :
    PowerSeries R →+* ((i : Fin n) → PowerSeries (Localization.Away (f i))) :=
  RingHom.pi fun i => PowerSeries.map (algebraMap R (Localization.Away (f i)))

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (f : Fin n → R),
    Ideal.span (Set.range f) = ⊤ → (coverMap f).FaithfullyFlat := by
  sorry

end OMA.S_mo_144873
