import OMAReductions.R_opg_nearly_spanning_regular_subgraphs_R1

theorem OMA.solution : OMA.R_opg_nearly_spanning_regular_subgraphs_R1.H1 := by
  intro h ε hε k hk
  set j : ℕ := ⌈1 / ε⌉₊ + 1 with hjdef
  have hj : 0 < j := by omega
  have hjε : 1 ≤ (j : ℝ) * ε := by
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (j : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by rw [hjdef]; push_cast; ring
    have h3 : 1 / ε * ε = 1 := by field_simp
    nlinarith
  obtain ⟨r₀, hr⟩ := h j hj k hk
  refine ⟨r₀, fun V _ G _ r hr0 hreg => ?_⟩
  obtain ⟨S, H, hHG, h1, h2, h3⟩ := hr V G r hr0 hreg
  refine ⟨S, H, hHG, h1, h2, ?_⟩
  have h3r : ((j : ℝ) - 1) * (Fintype.card V : ℝ) ≤ (j : ℝ) * (S.card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 h3
    push_cast [Nat.cast_sub (show 1 ≤ j by omega)] at this
    linarith
  have hjpos : (0 : ℝ) < j := by exact_mod_cast hj
  have hV : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  by_contra hcon
  push Not at hcon
  nlinarith
