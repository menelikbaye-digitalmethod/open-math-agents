import Mathlib

/-!
# MathOverflow 458116

Source: https://mathoverflow.net/questions/458116

Let L be the field of p-th roots of unity (p prime) and L⁺ its maximal real
subfield. The transfer of ideal classes ι : Cl(L⁺) → Cl(L) is injective, and
the minus class group Cl(L)⁻ is the resulting factor group (the cokernel of ι).
The relative class group Cl(L/L⁺) is the kernel of the norm map
Cl(L) → Cl(L⁺). The question is whether these two groups are isomorphic.

The transfer is Mathlib's ClassGroup.extendedHom. Mathlib's Ideal.relNorm
gives the relative ideal norm; classGroupRelNorm below sends a class to the
class of the relative norm of a representative nonzero ideal (independent of
the representative, as a matter of the usual theory). The relative class group
is then the set of classes of relative norm 1. The isomorphism is stated as a
bijection that preserves the ambient multiplication, so it is a group
isomorphism onto that kernel.
-/

open NumberField ClassGroup Ideal
open scoped NumberField nonZeroDivisors

namespace OMA.S_mo_458116

universe u

variable (R S : Type u) [CommRing R] [CommRing S]
  [IsDedekindDomain R] [IsDedekindDomain S]
  [Algebra R S] [Module.Finite R S] [Module.IsTorsionFree R S]

/-- Relative ideal norm, restricted to nonzero ideals. -/
noncomputable def relNorm0 (I : (Ideal S)⁰) : (Ideal R)⁰ :=
  ⟨relNorm R (I : Ideal S),
    mem_nonZeroDivisors_iff_ne_zero.mpr <|
      (relNorm_eq_bot_iff (R := R)).not.mpr (mem_nonZeroDivisors_iff_ne_zero.mp I.2)⟩

/-- The class-group norm induced by the relative ideal norm of a representative. -/
noncomputable def classGroupRelNorm : ClassGroup S → ClassGroup R :=
  fun c =>
    ClassGroup.mk0 (relNorm0 R S (ClassGroup.mk0_surjective (R := S) c).choose)

/-- The minus class group of the p-th cyclotomic field, as the cokernel of the
transfer of ideal classes from the maximal real subfield. -/
abbrev minusClassGroup (p : ℕ) : Type :=
  ClassGroup (𝓞 (CyclotomicField p ℚ)) ⧸
    (extendedHom
      (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))
      (𝓞 (CyclotomicField p ℚ))).range

/-- The relative class group of L/L⁺, as the kernel of the class-group norm. -/
abbrev relativeClassGroup (p : ℕ) : Type :=
  { c : ClassGroup (𝓞 (CyclotomicField p ℚ)) //
    classGroupRelNorm
      (𝓞 (maximalRealSubfield (CyclotomicField p ℚ)))
      (𝓞 (CyclotomicField p ℚ)) c = 1 }

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ e : minusClassGroup p ≃ relativeClassGroup p,
        ∀ a b : minusClassGroup p,
          (e (a * b)).1 = (e a).1 * (e b).1 := by
  sorry

end OMA.S_mo_458116
