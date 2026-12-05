import OMAStatements.S_arxiv_2312_17577
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_17577.main := by
  intro n m r N Ω A Abar B Bbar M hM C hC x w z v
  have key : ∀ k ω, A (x k ω) + B (M (z k ω - Abar (x k ω), v k ω)) +
      w k ω • (Abar (x k ω) + Bbar (M (z k ω - Abar (x k ω), v k ω))) =
      C.symm (x k ω) + (B (M (z k ω, 0)) + B (M (0, v k ω)) + w k ω • z k ω) := by
    intro k ω
    have hu : (z k ω - Abar (x k ω), v k ω) =
        (z k ω, 0) - (Abar (x k ω), 0) + (0, v k ω) := by
      ext <;> simp
    rw [hM, hC, hu, map_add, map_sub, map_add, map_sub]
    simp only [add_sub_cancel]
    abel
  constructor
  · intro h k hk ω
    have h1 := h k hk ω
    simp only [] at h1
    rw [key] at h1
    rw [h1, map_add, LinearEquiv.apply_symm_apply, map_add, map_add, map_smul]
    abel
  · intro h k hk ω
    have h1 := h k hk ω
    show x (k + 1) ω = _
    rw [key]
    have h2 : C.symm (x k ω) = x (k + 1) ω - (B (M (z k ω, 0)) + B (M (0, v k ω)) + w k ω • z k ω) := by
      rw [h1]
      simp only [map_sub, map_smul, LinearEquiv.symm_apply_apply]
      abel
    rw [h2]
    abel
