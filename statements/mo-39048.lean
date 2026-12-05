import Mathlib

/-!
# Splitting an extension by the additive group of a division ring

Source: https://mathoverflow.net/questions/39048
Credit: @futurum-dev

The kernel is the additive group of the possibly noncommutative division ring
`A`, written multiplicatively to use `GroupExtension`. The prescribed action
of the quotient on the kernel is left multiplication in `A`.
-/

universe u v

namespace OMA.S_mo_39048

theorem main :
    ∀ (A : Type u) [DivisionRing A] (G : Subgroup Aˣ)
      (E : Type v) [Group E] (S : GroupExtension (Multiplicative A) E G),
      (∀ (e : E) (a : A),
        e * S.inl (Multiplicative.ofAdd a) * e⁻¹ =
          S.inl (Multiplicative.ofAdd (((S.rightHom e : Aˣ) : A) * a))) →
      Nonempty S.Splitting := by
  sorry

end OMA.S_mo_39048
