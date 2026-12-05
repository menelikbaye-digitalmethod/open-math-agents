import OMAStatements.S_mo_131874
import Mathlib

/-! Proof. Let `C = changeBasis P Q`, so `Q ∘ C = P`. Take `σ = conj C ∘ ρ`: a composite of an
injective homomorphism and a group isomorphism, hence injective, and `σ g = C * ρ g * C⁻¹` by
definition. It preserves `B`: `form B (C ρ(g) C⁻¹ x) = lorentz (P (ρ g (C⁻¹ x)))
= form A (ρ g (C⁻¹ x)) = form A (C⁻¹ x) = lorentz (P (C⁻¹ x)) = lorentz (Q x) = form B x`. -/

open OMA.S_mo_131874 in
theorem OMA.solution : type_of% @OMA.S_mo_131874.main := by
  intro n A B P Q hA hB G _ ρ hρ hρA
  refine ⟨(MulAut.conj (changeBasis P Q)).toMonoidHom.comp ρ,
    (MulAut.conj (changeBasis P Q)).injective.comp hρ, ?_, fun g => rfl⟩
  intro g x
  have key : Q (((MulAut.conj (changeBasis P Q)).toMonoidHom.comp ρ) g x)
      = P (ρ g ((changeBasis P Q).symm x)) := by
    show Q (Q.symm (P (ρ g ((changeBasis P Q).symm x)))) = _
    exact Q.apply_symm_apply _
  have key2 : P ((changeBasis P Q).symm x) = Q x := by
    show P (P.symm (Q.symm.symm x)) = Q x
    rw [P.apply_symm_apply]
    rfl
  rw [hB, key, ← hA, hρA, hA, key2, ← hB]
