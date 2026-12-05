import OMAStatements.S_mo_468076

-- Problem: Limit of lacunar power series at $1^-$
-- Upstream: formal-conjectures statements/mo-468076.lean:0 (declaration OMA.S_mo_468076.main)
-- Credit: @jonradoff (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter Topology

namespace OMA.P_mo_468076

/-- For `0 < x < 1` the alternating series is squeezed between its first two truncations. -/
lemma S_mem_Icc (σ : ℕ → ℕ) (hσ : StrictMono σ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 ≤ OMA.S_mo_468076.S σ x ∧ OMA.S_mo_468076.S σ x ≤ 1 := by
  have hanti : Antitone (fun n => x ^ σ n) := fun a b hab =>
    pow_le_pow_of_le_one hx0.le hx1.le (hσ.monotone hab)
  have hsum : Summable (fun n => x ^ σ n) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0.le hx1) (fun n => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg hx0.le _)]
    exact pow_le_pow_of_le_one hx0.le hx1.le (hσ.id_le n)
  have ht := hsum.tendsto_alternating_series_tsum
  have h1 := hanti.alternating_series_le_tendsto ht 0
  have h2 := hanti.tendsto_le_alternating_series ht 0
  simp only [mul_zero, zero_add, Finset.range_zero, Finset.sum_empty, Finset.sum_range_one,
    pow_zero, one_mul] at h1 h2
  exact ⟨h1, h2.trans (pow_le_one₀ hx0.le hx1.le)⟩

/-- Every limit value lies in `[0, 1]`. -/
lemma part_a (c : ℝ) (h : OMA.S_mo_468076.IsLimitValue c) : c ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨σ, hσ, ht⟩ := h
  apply isClosed_Icc.mem_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  exact S_mem_Icc σ hσ hx.1 hx.2

/-- The exponents `0, 3, 10, 13, 20, 23, ...`. -/
def sig (n : ℕ) : ℕ := 10 * (n / 2) + 3 * (n % 2)

lemma sig_strictMono : StrictMono sig :=
  strictMono_nat_of_lt_succ (fun n => by unfold sig; omega)

/-- On `(0, 1)` the series sums to `(1 - x^3) / (1 - x^10)`. -/
lemma S_sig {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    OMA.S_mo_468076.S sig x = (1 - x ^ 3) * (1 - x ^ 10)⁻¹ := by
  have hy0 : 0 ≤ x ^ 10 := pow_nonneg hx0.le _
  have hy1 : x ^ 10 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have hg := hasSum_geometric_of_lt_one hy0 hy1
  have he : HasSum (fun k => (-1 : ℝ) ^ (2 * k) * x ^ sig (2 * k)) (1 - x ^ 10)⁻¹ := by
    have hfun : (fun k => (-1 : ℝ) ^ (2 * k) * x ^ sig (2 * k)) = fun k => (x ^ 10) ^ k := by
      funext k
      have hk : sig (2 * k) = 10 * k := by unfold sig; omega
      rw [hk, pow_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hfun]
    exact hg
  have ho : HasSum (fun k => (-1 : ℝ) ^ (2 * k + 1) * x ^ sig (2 * k + 1))
      (-(x ^ 3 * (1 - x ^ 10)⁻¹)) := by
    have hfun : (fun k => (-1 : ℝ) ^ (2 * k + 1) * x ^ sig (2 * k + 1)) =
        fun k => -(x ^ 3 * (x ^ 10) ^ k) := by
      funext k
      have hk : sig (2 * k + 1) = 10 * k + 3 := by unfold sig; omega
      rw [hk, pow_succ, pow_mul, neg_one_sq, one_pow, pow_add, pow_mul]
      ring
    rw [hfun]
    exact (hg.mul_left (x ^ 3)).neg
  have hs := HasSum.even_add_odd (f := fun n => (-1 : ℝ) ^ n * x ^ sig n) he ho
  unfold OMA.S_mo_468076.S
  rw [hs.tsum_eq]
  ring

/-- The cancelled form `(1 + x + x^2) / (1 + x + ... + x^9)`. -/
noncomputable def g (x : ℝ) : ℝ :=
  (1 + x + x ^ 2) / (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9)

lemma g_tendsto : Tendsto g (𝓝 1) (𝓝 (3 / 10)) := by
  have hc : ContinuousAt g 1 := by
    unfold g
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    norm_num
  have h := hc.tendsto
  have h1 : g 1 = 3 / 10 := by unfold g; norm_num
  rwa [h1] at h

lemma g_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : g x = (1 - x ^ 3) * (1 - x ^ 10)⁻¹ := by
  have hy1 : x ^ 10 < 1 := pow_lt_one₀ hx0.le hx1 (by norm_num)
  have hne : (1 : ℝ) - x ^ 10 ≠ 0 := by linarith
  have hD : (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6 + x ^ 7 + x ^ 8 + x ^ 9) ≠ 0 := by
    positivity
  unfold g
  field_simp
  ring

/-- The value `3 / 10` is attained. -/
lemma part_b : OMA.S_mo_468076.IsLimitValue (3 / 10) := by
  refine ⟨sig, sig_strictMono, ?_⟩
  refine (g_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
  rw [S_sig hx.1 hx.2, g_eq hx.1 hx.2]

end OMA.P_mo_468076

theorem OMA.solution : type_of% @OMA.S_mo_468076.main :=
  ⟨OMA.P_mo_468076.part_a, OMA.P_mo_468076.part_b⟩
