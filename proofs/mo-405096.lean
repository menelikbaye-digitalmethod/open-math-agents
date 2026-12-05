import OMAStatements.S_mo_405096
import Mathlib

open OMA.S_mo_405096

private noncomputable def w (x : R3) : R3 :=
  ![x 2, x 0 * Real.sin (x 2) - x 1 * Real.cos (x 2), 0]

private lemma dw (c i : Fin 3) (x : R3) : partialDeriv i (fun y => w y c) x =
    match c, i with
    | 0, 2 => 1
    | 1, 0 => Real.sin (x 2)
    | 1, 1 => -Real.cos (x 2)
    | 1, 2 => x 0 * Real.cos (x 2) + x 1 * Real.sin (x 2)
    | _, _ => 0 := by
  fin_cases c <;> fin_cases i <;> simp [partialDeriv, w, Function.update]

private lemma cw (a b j : Fin 3) (x : R3) : codiff w a b j x =
    (if a = 0 ∧ b = 1 then ![Real.cos (x 2), Real.sin (x 2), 0] j
     else if a = 1 ∧ b = 0 then -![Real.cos (x 2), Real.sin (x 2), 0] j else 0) := by
  have hz (c i : Fin 3) : wedgeEntry w c c i j = fun _ => 0 := funext fun _ => by unfold wedgeEntry; ring
  fin_cases a <;> fin_cases b <;> fin_cases j <;>
    simp only [codiff, Fin.sum_univ_three, hz] <;> unfold partialDeriv <;>
    simp [wedgeEntry, dw, Function.update]

theorem OMA.solution : type_of% @OMA.S_mo_405096.main := by
  refine ⟨w, contDiff_pi.2 fun i => by fin_cases i <;> simp [w] <;> fun_prop, fun x c a b => ?_,
    ⟨0, 0, 1, 0, by simp [cw]⟩⟩
  fin_cases c <;> fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, dw, cw] <;> ring
