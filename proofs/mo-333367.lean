import OMAStatements.S_mo_333367
import Mathlib

open OMA.S_mo_333367

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_333367.main) := by
  rintro ⟨c, hc, h⟩
  have ht (θ : ℝ) : trig 1 (fun _ => 1) θ = 1 := by
    simp [trig, Fin.sum_univ_one]
  have hn : l4norm 1 (fun _ => 1) = 1 := by
    unfold l4norm
    simp [ht, intervalIntegral.integral_const, ne_of_gt Real.pi_pos]
  have hh := h 1 (by decide) (fun _ => 1) (fun _ => Or.inl rfl)
  rw [hn] at hh
  linarith