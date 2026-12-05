import Mathlib

/-!
# Lifting an abelianized action to outer automorphisms

Source: https://mathoverflow.net/questions/368086
Credit: curious math guy (MathOverflow question).

Given a presentation of the acting group, choose an automorphism of H
above each prescribed generator action on the abelianization. A lift
exists exactly when these choices can be made so that each relator
evaluates to an inner automorphism.
-/

namespace OMA.S_mo_368086

abbrev Inner (H : Type) [Group H] : Subgroup (MulAut H) :=
  (MulAut.conj (G := H)).range

instance innerNormal (H : Type) [Group H] : (Inner H).Normal where
  conj_mem _ := by
    rintro ⟨h, rfl⟩ a
    refine ⟨a h, ?_⟩
    apply MulEquiv.ext
    intro x
    simp [MulAut.mul_apply, MulAut.inv_apply]

abbrev Outer (H : Type) [Group H] := MulAut H ⧸ Inner H

def abelianized (H : Type) [Group H] : MulAut H →* MulAut (Abelianization H) where
  toFun a := a.abelianizationCongr
  map_one' := by
    change (MulEquiv.refl H).abelianizationCongr = MulEquiv.refl (Abelianization H)
    exact abelianizationCongr_refl
  map_mul' a b := by
    apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro h
    change Abelianization.of (a (b h)) = Abelianization.of (a (b h))
    rfl

def outerAction (H : Type) [Group H] : Outer H →* MulAut (Abelianization H) :=
  QuotientGroup.lift (Inner H) (abelianized H) (by
    rintro _ ⟨h, rfl⟩
    change abelianized H (MulAut.conj h) = 1
    apply MulEquiv.ext
    intro x
    refine QuotientGroup.induction_on x ?_
    intro y
    change Abelianization.of (h * y * h⁻¹) = Abelianization.of y
    simp [mul_assoc])

theorem main :
    ∀ (X H : Type) [Group H] (R : Set (FreeGroup X))
      (ρ : PresentedGroup R →* MulAut (Abelianization H)),
      (∃ φ : PresentedGroup R →* Outer H, (outerAction H).comp φ = ρ) ↔
      ∃ s : X → MulAut H,
        (∀ x, abelianized H (s x) = ρ (PresentedGroup.of x)) ∧
        ∀ r ∈ R, FreeGroup.lift s r ∈ Inner H := by
  sorry

end OMA.S_mo_368086
