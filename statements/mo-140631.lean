import Mathlib

/-! # Localisation of injectives
Source: https://mathoverflow.net/questions/140631

Commutative von Neumann regular rings satisfy (1). Countable products of copies of a field
provide such rings that fail (2). -/
namespace OMA.S_mo_140631

/-- Preservation of injectivity under localization at each prime. -/
def Preserves (R : Type) [CommRing R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M], Module.Injective R M →
    ∀ (p : Ideal R) [p.IsPrime],
      Module.Injective (Localization.AtPrime p) (LocalizedModule p.primeCompl M)

/-- Reflection of injectivity by the family of prime localizations. -/
def Reflects (R : Type) [CommRing R] : Prop :=
  ∀ (M : Type) [AddCommGroup M] [Module R M],
    (∀ (p : Ideal R) [p.IsPrime],
      Module.Injective (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) →
    Module.Injective R M

theorem main :
    (∀ (R : Type) [CommRing R], (∀ a : R, ∃ b : R, a * a * b = a) → Preserves R) ∧
    (∀ (K : Type) [Field K], ¬ Reflects (ℕ → K)) := by sorry

end OMA.S_mo_140631
