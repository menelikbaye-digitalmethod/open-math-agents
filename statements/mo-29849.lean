import Mathlib

/-!
# Uniqueness of the module structure on a localized module

Source: MathOverflow question 29849, Localization of module,
https://mathoverflow.net/questions/29849. Let M be an A-module and S a multiplicative subset
of A. Is it possible for S⁻¹M to carry an S⁻¹A-module structure satisfying
(a/1)·(m/1) = (am)/1, other than the usual one given by (a/s)·(m/t) = (am)/(st)?

The statement below asserts that the usual structure is the only one; the underlying additive
group of S⁻¹M is kept fixed.
-/

namespace OMA.S_mo_29849

/-- The usual `S⁻¹A`-module structure on `S⁻¹M`. -/
noncomputable def usual (A : Type) [CommRing A] (S : Submonoid A) (M : Type) [AddCommGroup M]
    [Module A M] : Module (Localization S) (LocalizedModule S M) := inferInstance

theorem main :
    ∀ (A : Type) [CommRing A] (S : Submonoid A) (M : Type) [AddCommGroup M] [Module A M]
      (inst : Module (Localization S) (LocalizedModule S M)),
      (∀ (a : A) (m : M), @SMul.smul _ _ inst.toSMul (algebraMap A (Localization S) a)
          (LocalizedModule.mk m 1) = LocalizedModule.mk (a • m) 1) →
      inst = usual A S M := by sorry
end OMA.S_mo_29849
