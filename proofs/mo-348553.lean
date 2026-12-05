import OMAStatements.S_mo_348553
import Mathlib

open OMA.S_mo_348553

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_348553.main) := by
  intro h
  let t : Fin 2 → ℝ := fun i => (i.val : ℝ)
  have ht : StrictMono t := by
    intro i j hij
    exact Nat.cast_lt.mpr (show i.val < j.val from hij)
  obtain ⟨b, hb⟩ := h 1 1 (by decide) (by decide) 1 (by norm_num) t ht (by simp [t]) (by norm_num [t, Fin.last]) (fun _ c => Real.exp c) (fun _ c => Real.exp_pos c) (fun _ => continuous_const) (fun _ _ => 0)
  specialize hb (b-1)
  simp [likelihood, t] at hb
  linarith
