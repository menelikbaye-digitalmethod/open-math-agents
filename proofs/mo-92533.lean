import OMAStatements.S_mo_92533
import Mathlib

open OMA.S_mo_92533 MeasureTheory

private lemma rot1_eq_one (R : Rot 1) : R = 1 := by
  apply Subtype.ext
  ext i j
  fin_cases i
  fin_cases j
  have hdet : (R : Matrix (Fin 1) (Fin 1) ℝ).det = 1 := R.2.2
  simpa [Matrix.det_fin_one] using hdet

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_92533.main) := by
  intro h
  let μ : Measure (Rot 1) := Measure.dirac 1
  have hinv : μ.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    rw [rot1_eq_one g]
    have hid : (fun x : Rot 1 => (1 : Rot 1) * x) = id := by
      funext x
      exact one_mul x
    rw [hid, Measure.map_id]
  have hzero := h 1 Nat.one_pos μ (fun _ => (0 : ℂ)) (integrable_zero _ _ _) (fun ε hε => by
    refine ⟨0, Fin.elim0, Fin.elim0, ?_⟩
    simpa [radial] using hε) (fun _ => (0 : ℝ))
  apply hzero
  simp [OMA.S_mo_92533.fourier]
