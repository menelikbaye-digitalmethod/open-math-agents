import OMAStatements.S_mo_365873
import Mathlib

open OMA.S_mo_365873

private def adjB (u v : Fin 8) : Bool :=
  if u == 0 then v == 0 || v == 5
  else if u == 2 then v == 1 || v == 4
  else v.val == (2 * u.val) % 8 || v.val == (2 * u.val + 1) % 8

private def G0 : Digraph (Fin 8) := ⟨fun u v => adjB u v = true⟩
private instance : DecidableRel G0.Adj := fun u v => inferInstanceAs (Decidable (adjB u v = true))

theorem OMA.solution : type_of% @OMA.S_mo_365873.main := by
  refine ⟨3, Fin 8, inferInstance, inferInstance, G0, inferInstance, by decide,
    ⟨by ext u v; rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, pow_two, Matrix.mul_apply]; simp only [Matrix.mul_apply, adjMat, Matrix.of_apply, G0]; revert u v; decide, by decide⟩, ?_⟩
  rintro ⟨e, he⟩
  let y : Fin 3 → Fin 2 := fun i => if i = 0 then e 0 0 + 1 else e 0 i
  have hy : e.symm y ≠ 0 := fun h =>
    (by decide : ∀ a : Fin 2, a + 1 ≠ a) (e 0 0)
      (by simpa [y] using congrFun (((congrArg e h).symm.trans (e.apply_symm_apply y))).symm 0)
  exact (by decide : ∀ v : Fin 8, v ≠ 0 → ¬ ∀ w, G0.Adj 0 w ↔ G0.Adj v w) (e.symm y) hy fun w => by
    rw [he, he, e.apply_symm_apply]
    exact forall₂_congr fun i hi => by simp [y, show (⟨i + 1, hi⟩ : Fin 3) ≠ 0 by simp [Fin.ext_iff]]
