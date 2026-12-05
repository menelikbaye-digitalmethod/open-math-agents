import OMAStatements.S_mo_408148
import Mathlib

namespace OMA.Aux_mo_408148
open OMA.S_mo_408148

lemma mat_eq {R : Type} [Subsingleton R] (r r' c c' : ℕ) (e : Matrix (Fin r) (Fin c) R)
    (e' : Matrix (Fin r') (Fin c') R) (h1 : r = r') (h2 : c = c') :
    (Mat.mk r c e : Mat R) = Mat.mk r' c' e' := by
  subst h1 h2
  congr
  exact Subsingleton.elim _ _

end OMA.Aux_mo_408148

theorem OMA.solution : type_of% @OMA.S_mo_408148.main := by
  intro R _ _
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have := h ⟨1, 1, Matrix.of fun _ _ => a⟩ ⟨1, 1, Matrix.of fun _ _ => b⟩
    unfold OMA.S_mo_408148.dsum at this
    obtain ⟨_, _, h3⟩ := OMA.S_mo_408148.Mat.mk.inj this
    have h4 := eq_of_heq h3
    have h5 := congrFun (congrFun h4 0) 0
    have e0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = (Sum.inl (0 : Fin 1) : Fin 1 ⊕ Fin 1) := rfl
    simpa [Matrix.reindex_apply, e0] using h5
  · intro h A B
    exact OMA.Aux_mo_408148.mat_eq _ _ _ _ _ _ (Nat.add_comm _ _) (Nat.add_comm _ _)
