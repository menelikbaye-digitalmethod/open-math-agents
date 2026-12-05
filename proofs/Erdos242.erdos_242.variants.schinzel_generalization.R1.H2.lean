import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R1

theorem OMA.solution : OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R1.H2 := by
  intro a n ha _ _
  have h := n.div_add_mod a
  have := n.mod_lt ha
  generalize n / a = q, n % a = r at *
  have : 2 ≤ q := by nlinarith
  rcases (by omega : r = 0 ∨ a = r + 1 ∨ a = r + 2) with rfl | rfl | rfl <;> [refine ⟨2 * q, 3 * q, 2 * (3 * q), ?_⟩; refine ⟨q + 1, (q + 1) * n + 1, (q + 1) * n * ((q + 1) * n + 1), ?_⟩; obtain ⟨m, hm | hm⟩ := ((q + 1) * n).even_or_odd' <;> [(refine ⟨q + 1, m + 1, m * (m + 1), ?_⟩; have : 0 < m := by nlinarith); refine ⟨q + 1, m + 1, (q + 1) * n * (m + 1), ?_⟩]]
  all_goals refine ⟨by omega, by nlinarith, lt_mul_left (by omega) (by nlinarith), ?_⟩; subst h; qify at *; field_simp
  · ring
  · ring
  · linear_combination -(m + 1) * hm
  · linear_combination -hm
