import OMAStatements.S_mo_348075
import Mathlib
open CategoryTheory OMA.S_mo_348075
theorem OMA.solution : type_of% @OMA.S_mo_348075.main := by
  classical
  constructor
  · intro C _ F Y
    let ρ : Aut F →* Equiv.Perm (F.obj Y) := {
      toFun := fun g => (g.app Y).toEquiv
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
    refine ⟨ρ, fun _ _ => rfl, ?_⟩
    intro d e
    exact ⟨e.permCongrHom.toMonoidHom.comp ρ, by intro g x; simp⟩
  · letI : Fintype L := Fintype.ofFinite L
    have hc : Fintype.card L = 4 := by rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 2 (by decide)
    refine ⟨inferInstance, ?_, ?_⟩
    · rw [Nat.card_eq_fintype_card, AlgHom.card, GaloisField.finrank]; decide
    · intro i
      let j := (FiniteField.frobeniusAlgEquiv k Ω 2).toAlgHom.comp i
      have hj (x : L) : j x = (i x)^2 := by simp [j, FiniteField.frobeniusAlgEquiv, k]
      refine ⟨j, ?_, hj, ?_⟩
      · intro h
        have hh (x : L) : x^2 = x := by
          apply i.injective
          change i (x^2) = i x
          rw [map_pow, ← hj, h]
        have hs : (Finset.univ : Finset L) ⊆ {0,1} := by
          intro x _
          have hz : x * (x - 1) = 0 := by linear_combination hh x
          simpa [sub_eq_zero] using mul_eq_zero.mp hz
        have := Finset.card_le_card hs
        simp [hc] at this
      · intro x
        rw [hj, ← pow_mul, ← map_pow]
        exact congrArg i (by simpa [hc] using (FiniteField.pow_card x).symm)
