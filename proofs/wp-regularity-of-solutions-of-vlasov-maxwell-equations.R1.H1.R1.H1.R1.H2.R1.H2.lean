import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1

/-!
# Step H2: no admissible gap sequence of length `k` fits below `H` for large `k`

Fix `M, A > 0` and put `c = min ((1 / (4096 M))^2) (1 / (4 * 1024^2 * A)) > 0`.
If a gap `g ≥ 0` satisfies `1/2 ≤ 1024 M √g + 1024^2 A g (j + 1)`, then one of the two
summands is at least `1/4`. In the first case `√g ≥ 1 / (4096 M)`, so `g ≥ c`; in the second
case `g ≥ 1 / (4 * 1024^2 * A * (j + 1))`. Either way `g ≥ c / (j + 1)`.
Summing over `j < k` and telescoping, `t k - t 0 ≥ c * ∑_{j<k} 1 / (j + 1)`. By divergence
of the harmonic series we may choose `k` with `c * ∑_{j<k} 1/(j+1) > H`, which contradicts
`0 ≤ t 0` and `t k ≤ H`.
-/

namespace OMAProof.VlasovGapH2

/-- A single admissible gap is at least `c / (j + 1)`. -/
lemma gap_lower {M A g : ℝ} (j : ℕ) (hM : 0 < M) (hA : 0 < A) (hg : 0 ≤ g)
    (h : (1 : ℝ) / 2 ≤ 1024 * M * Real.sqrt g + 1024 ^ 2 * A * g * ((j : ℝ) + 1)) :
    min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1) ≤ g := by
  have hj : (1 : ℝ) ≤ (j : ℝ) + 1 := by
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by linarith
  have hc0 : 0 ≤ min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) :=
    le_min (by positivity) (by positivity)
  by_cases h1 : (1 : ℝ) / 4 ≤ 1024 * M * Real.sqrt g
  · have hs : 1 / (4096 * M) ≤ Real.sqrt g := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hsq : (1 / (4096 * M)) ^ 2 ≤ g := by
      have h0 : 0 ≤ 1 / (4096 * M) := by positivity
      calc (1 / (4096 * M)) ^ 2 ≤ Real.sqrt g ^ 2 := pow_le_pow_left₀ h0 hs 2
        _ = g := Real.sq_sqrt hg
    calc min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1)
        ≤ min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) := div_le_self hc0 hj
      _ ≤ (1 / (4096 * M)) ^ 2 := min_le_left _ _
      _ ≤ g := hsq
  · have h2 : (1 : ℝ) / 4 ≤ 1024 ^ 2 * A * g * ((j : ℝ) + 1) := by linarith
    calc min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1)
        ≤ (1 / (4 * 1024 ^ 2 * A)) / ((j : ℝ) + 1) :=
          div_le_div_of_nonneg_right (min_le_right _ _) hj0.le
      _ ≤ g := by
          rw [div_div, div_le_iff₀ (by positivity)]
          nlinarith

end OMAProof.VlasovGapH2

open OMAProof.VlasovGapH2 in
theorem OMA.solution :
    OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro M A H hM hA
  set c := min ((1 / (4096 * M)) ^ 2) (1 / (4 * 1024 ^ 2 * A)) with hc
  have hcpos : 0 < c := lt_min (by positivity) (by positivity)
  obtain ⟨k, hk⟩ :=
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (H / c)).exists
  refine ⟨k, fun t ht0 htk hcost => ?_⟩
  beta_reduce at hcost
  have hsum : ∑ j ∈ Finset.range k, c / ((j : ℝ) + 1) ≤ t k - t 0 := by
    rw [← Finset.sum_range_sub t k]
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨h0, h1⟩ := hcost j (Finset.mem_range.1 hj)
    exact gap_lower j hM hA h0 h1
  have heq : ∑ j ∈ Finset.range k, c / ((j : ℝ) + 1) =
      c * ∑ j ∈ Finset.range k, (1 / ((j : ℝ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlt := (div_lt_iff₀ hcpos).1 hk
  nlinarith
