import OMAReductions.R_Erdos890_erdos_890_parts_a_R2
import Mathlib

open Filter Finset

theorem OMA.solution : OMA.R_Erdos890_erdos_890_parts_a_R2.H1 := by
  intro hcore k hk
  apply Filter.liminf_le_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N₀
  obtain ⟨n, hn, hs⟩ := hcore k hk N₀
  refine ⟨n, hn, ?_⟩
  have e : (∑ i ∈ range k, (Erdos890.omegaGt k (n + i) : EReal)) =
      ((∑ i ∈ range k, Erdos890.omegaGt k (n + i) : ℕ) : EReal) := by
    push_cast
    rfl
  rw [e]
  exact_mod_cast hs
