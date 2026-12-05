import OMAStatements.S_mo_145331
import Mathlib


open OMA.S_mo_145331
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_145331.main := by
  intro H _ _ D E C hC u f hf
  have hmain : ∀ v : D, E u v = ⟪f, (v : H)⟫_ℝ := by
    intro v
    obtain ⟨p, q, hp, hq, hv⟩ := hC v
    have hpq : E u (p - q) = E u p - E u q := by simp
    have hipq : ⟪f, ((p - q : D) : H)⟫_ℝ = ⟪f, (p : H)⟫_ℝ - ⟪f, (q : H)⟫_ℝ := by
      rw [Submodule.coe_sub, inner_sub_right]
    calc
      E u v = E u (p - q) := by rw [hv]
      _ = E u p - E u q := hpq
      _ = ⟪f, (p : H)⟫_ℝ - ⟪f, (q : H)⟫_ℝ := by rw [hf p hp, hf q hq]
      _ = ⟪f, ((p - q : D) : H)⟫_ℝ := hipq.symm
      _ = ⟪f, (v : H)⟫_ℝ := by rw [hv]
  constructor
  · change ∃ g : H, ∀ v : D, E u v = ⟪g, (v : H)⟫_ℝ
    exact ⟨f, hmain⟩
  · exact hmain
