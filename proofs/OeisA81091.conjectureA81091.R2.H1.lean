import OMAReductions.R_OeisA81091_conjectureA81091_R2
import Mathlib

open Filter Asymptotics OeisA81091

theorem OMA.solution : OMA.R_OeisA81091_conjectureA81091_R2.H1 := by
  unfold OMA.R_OeisA81091_conjectureA81091_R2.H1
  intro h 
  by_contra hfin
  rw [Set.not_infinite] at hfin
  obtain ⟨N, hN⟩ := h  ((({p : ℕ | A p})).ncard + 1)
  have h2 : (({p : ℕ | A p}) ∩ Set.Iio N).ncard ≤ (({p : ℕ | A p})).ncard :=
    Set.ncard_le_ncard Set.inter_subset_left hfin
  omega
