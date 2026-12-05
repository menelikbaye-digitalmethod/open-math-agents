import Mathlib

/-! # Relative Stone duality
https://mathoverflow.net/questions/28932

Realize the Boolean extension as the algebra of locally representable sections of its relative family of fiber rings, over the Stone spectrum of the base.
-/
namespace OMA.S_mo_28932
variable {A B : Type*} [BooleanRing A] [BooleanRing B] [Algebra A B]
abbrev Fiber (B : Type*) [BooleanRing B] [Algebra A B] (p : PrimeSpectrum A) := B ⧸ p.asIdeal.map (algebraMap A B)
def residue (p : PrimeSpectrum A) : B →ₐ[A] Fiber B p := Ideal.Quotient.mkₐ A _

theorem main : Function.Injective (algebraMap A B) →
    ∀ s : (p : PrimeSpectrum A) → Fiber B p,
      (∃! b : B, ∀ p, residue p b = s p) ↔
      ∀ p : PrimeSpectrum A, ∃ a : A, a ∉ p.asIdeal ∧ ∃ b : B,
        ∀ q : PrimeSpectrum A, a ∉ q.asIdeal → residue q b = s q := by sorry
end OMA.S_mo_28932
