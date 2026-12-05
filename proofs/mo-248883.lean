import OMAStatements.S_mo_248883
import Mathlib

open Equiv MonoidHom

private def tau : ℤˣ →* Perm (Fin 2) where
  toFun u := if u = 1 then 1 else swap 0 1
  map_one' := by simp
  map_mul' := by decide

private def blk : Perm (Fin 2) × Perm (Fin 5) →* Perm (Fin 7) :=
  finSumFinEquiv.permCongrHom.toMonoidHom.comp (Perm.sumCongrHom (Fin 2) (Fin 5))

private def psi : Perm (Fin 2) →* Perm (Fin 7) := blk.comp (inl _ _)
private def phi : Perm (Fin 5) →* Perm (Fin 7) := blk.comp ((tau.comp Perm.sign).prod (MonoidHom.id _))

private lemma moves : ∀ x : Fin 7, ∃ a b : Fin 5, phi (swap a b) x ≠ x := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_248883.main) := by
  intro h
  have binj : Function.Injective blk := finSumFinEquiv.permCongrHom.injective.comp Perm.sumCongrHom_injective
  have psi_inj : Function.Injective psi := fun _ _ e => by simpa using binj e
  have phi_inj : Function.Injective phi := fun _ _ e => (Prod.mk.inj (binj e)).2
  have comm : ∀ a ∈ psi.range, ∀ b ∈ phi.range, a * b = b * a := by
    rintro _ ⟨p, rfl⟩ _ ⟨s, rfl⟩
    simp only [psi, phi, comp_apply, ← map_mul]
    congr 1; ext1
    · exact (by decide : ∀ p q : Perm (Fin 2), p * q = q * p) _ _
    · simp
  obtain ⟨-, T, hT, hmem⟩ := h 7 (by decide) (by decide) 2 (by decide) psi.range phi.range
    ⟨(ofInjective psi_inj).symm⟩ ⟨(ofInjective phi_inj).symm⟩ comm
  obtain ⟨x, hx⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, b, hs⟩ := moves x
  exact hs ((hmem (phi (swap a b))).1 ⟨swap a b, rfl⟩ x hx)
