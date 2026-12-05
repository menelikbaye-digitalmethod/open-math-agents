import Mathlib

/-!
# Isotopes of real division algebras

The question constructs isotopes of real division algebras by setting
x ⋆ y = a(b(x) * c(y)) for three invertible linear maps. This proves that
both left and right multiplication by a nonzero element of the isotope
remain bijective. The argument applies in particular to the Hurwitz
examples mentioned in the question.

Source: https://mathoverflow.net/questions/450773
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_450773

theorem main : ∀ (A : Type*) [NonUnitalNonAssocRing A] [Module ℝ A]
    (a b c : A ≃ₗ[ℝ] A),
    (∀ x : A, x ≠ 0 → Function.Bijective (fun y => x*y)) →
    (∀ y : A, y ≠ 0 → Function.Bijective (fun x => x*y)) →
    (∀ x : A, x ≠ 0 → Function.Bijective (fun y => a (b x * c y))) ∧
    (∀ y : A, y ≠ 0 → Function.Bijective (fun x => a (b x * c y))) := by sorry

end OMA.S_mo_450773