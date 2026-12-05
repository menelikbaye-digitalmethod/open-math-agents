import OMAReductions.R_Erdos813_erdos_813_variants_upper_R1

-- Step Erdos813.erdos_813.variants.upper.R1.H1: hypothesis H1 of reduction Erdos813.erdos_813.variants.upper.R1

/-!
Take `c₂ = 1/q`. For `n ≥ 7` the assumed graph `G` has clique number at most `k`, so
`h n ≤ k` and `(h n)^(2q) ≤ C n^(q-2) = (C^(1/(2q)) n^(1/2 - 1/q))^(2q)`; taking `2q`-th roots
gives `h n ≤ C^(1/(2q)) n^(1/2 - 1/q)`.
-/

theorem OMA.solution : OMA.R_Erdos813_erdos_813_variants_upper_R1.H1 := by
  rintro ⟨q, hq, C, hC, hG⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  refine ⟨1 / q, by positivity, ?_⟩
  refine Asymptotics.IsBigO.of_bound ((C : ℝ) ^ (1 / (2 * q : ℝ))) ?_
  filter_upwards [Filter.eventually_ge_atTop 7] with n hn
  obtain ⟨G, hG7, k, hk, hcf⟩ := hG n hn
  have hle : Erdos813.h n ≤ k := by
    have h1 : Erdos813.h n ≤ G.cliqueNum := Nat.sInf_le ⟨G, hG7, rfl⟩
    have h2 : G.cliqueNum ≤ k := by
      obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
      refine le_of_not_gt fun hlt => ?_
      obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq (show k + 1 ≤ s.card by
        rw [hs.card_eq]; omega)
      exact hcf t ⟨hs.isClique.subset (by exact_mod_cast hts), ht⟩
    omega
  have hpow : (Erdos813.h n : ℝ) ^ (2 * q) ≤ (C : ℝ) * (n : ℝ) ^ (q - 2) := by
    have : Erdos813.h n ^ (2 * q) ≤ C * n ^ (q - 2) :=
      (Nat.pow_le_pow_left hle _).trans hk
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hy : ((C : ℝ) ^ (1 / (2 * q : ℝ)) * (n : ℝ) ^ (1 / 2 - 1 / q : ℝ)) ^ (2 * q) =
      (C : ℝ) * (n : ℝ) ^ (q - 2) := by
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hC0,
      ← Real.rpow_mul hn0, ← Real.rpow_natCast (n : ℝ) (q - 2)]
    have e1 : 1 / (2 * q : ℝ) * ((2 * q : ℕ) : ℝ) = 1 := by
      push_cast; field_simp
    have e2 : (1 / 2 - 1 / q : ℝ) * ((2 * q : ℕ) : ℝ) = ((q - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; field_simp
    rw [e1, e2, Real.rpow_one]
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  rw [← hy] at hpow
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 hpow
