import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H1_R1

-- Step JugglerConjecture.juggler_conjecture.R2.H1.R1.H1: hypothesis H1 of reduction JugglerConjecture.juggler_conjecture.R2.H1.R1
-- Credit: @brunopjacob
-- H1 := 

theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H1_R1.H1 := by
  intro h n hn htend
  obtain ⟨B, hB⟩ := h n hn
  have hev := Filter.tendsto_atTop.mp htend (B + 1)
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨k, hk, hle⟩ := hB K
  have hge : B + 1 ≤ JugglerConjecture.jugglerStep^[k] n := hK k hk
  omega
