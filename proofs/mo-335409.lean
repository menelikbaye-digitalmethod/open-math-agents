import OMAStatements.S_mo_335409
import Mathlib

namespace MO335409

open EuclideanSpace

abbrev E := EuclideanSpace ℝ (Fin 4)

noncomputable def B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x v : E => -x 1 * v 0 + x 0 * v 1 + x 3 * v 2 - x 2 * v 3)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

noncomputable def L : E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap ∘ₗ B)

lemma L_apply (x v : E) : L x v = -x 1 * v 0 + x 0 * v 1 + x 3 * v 2 - x 2 * v 3 := rfl

theorem disproof : ¬ (type_of% @OMA.S_mo_335409.main) := by
  intro h
  have hd : ∀ x, fderiv ℝ (fun y => L y) x = L := fun x => L.fderiv
  have := h (fun y => L y) L.contDiff
    (fun x _ => by rw [L_apply]; ring)
    (fun x _ => by
      simp only [hd, L_apply]
      simp)
    0 (by simp) (single 0 1) (single 1 1)
  rw [hd, L_apply, L_apply] at this
  simp at this

end MO335409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_335409.main) := MO335409.disproof
