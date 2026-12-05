import OMAStatements.S_oeis_a290191
open OMA.S_oeis_a290191
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a290191.main) := by
  intro h
  obtain ⟨m, h1, h2⟩ := h 2
  have : m = 1 := by exact_mod_cast (by rw [h1]; norm_num : (m : ℚ) = 1)
  subst this
  exact absurd h2 (by decide)
