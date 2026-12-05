import OMAStatements.S_mo_200983
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_200983.main := by
  intro k _ ⟨Ω, g, m, d, h⟩
  obtain ⟨f, hf, -⟩ := h (Ω × k) ⊥
  have hi := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp hf)
  rw [Module.finrank_prod, Module.finrank_self] at hi
  omega
