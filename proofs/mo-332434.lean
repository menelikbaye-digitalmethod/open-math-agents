import OMAStatements.S_mo_332434
import Mathlib.Tactic

open OMA.S_mo_332434

namespace ResolvingFamily

def delta (x : Block) (j : Fin 3) : ℤ :=
  (differences x (mask j) : ℤ) - differences x (fun _ => false)

lemma detects : ∀ x y : Block, (∀ j, delta x j = delta y j) → x = y := by
  decide

lemma isolate {m : ℕ} (x : Word m) (i : Fin m) (j : Fin 3) :
    (distance x (landmark (some (i,j))) : ℤ) - distance x (landmark none) = delta (x i) j := by
  classical
  unfold distance
  push_cast
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [landmark, delta]
  · intro k _ hk
    simp [landmark, hk]
  · simp

end ResolvingFamily

theorem OMA.solution : type_of% @OMA.S_mo_332434.main := by
  intro m x y h
  funext i
  apply ResolvingFamily.detects
  intro j
  rw [← ResolvingFamily.isolate x i j, ← ResolvingFamily.isolate y i j]
  rw [show distance x (landmark (some (i,j))) = distance y (landmark (some (i,j))) from
    congrFun h (some (i,j)), show distance x (landmark none) = distance y (landmark none) from
    congrFun h none]
