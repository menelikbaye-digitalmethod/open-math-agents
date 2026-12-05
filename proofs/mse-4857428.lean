import OMAStatements.S_mse_4857428

open Filter
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mse_4857428.main := by
  intro z θ hz hw
  dsimp only
  let w := Complex.exp ((θ : ℂ) * Complex.I) * z
  change Tendsto (fun n : ℕ =>
    ((n : ℂ) ^ w / (n : ℂ) ^ z) *
      (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) /
      (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))))
    atTop (𝓝 (Complex.Gamma w / Complex.Gamma z))
  refine ((Complex.GammaSeq_tendsto_Gamma w).div
    (Complex.GammaSeq_tendsto_Gamma z) (Complex.Gamma_ne_zero hz)).congr' ?_
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hpz : (∏ j ∈ Finset.range (n + 1), (z + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by simpa [add_eq_zero_iff_eq_neg] using hz j
  have hpw : (∏ j ∈ Finset.range (n + 1), (w + (j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by simpa [add_eq_zero_iff_eq_neg] using hw j
  have hnz : (n : ℂ) ^ z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hn')
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  dsimp [Complex.GammaSeq]
  field_simp
