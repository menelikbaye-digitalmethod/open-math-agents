import OMAReductions.R_oeis_a245769_R1
-- Step oeis-a245769.R1.H1: hypothesis H1 of reduction oeis-a245769.R1
-- Credit: @muhuuh

open Filter Topology

/-- Cauchy–d'Alembert: `b(n+1)/b(n) → L > 0` and `b` eventually positive give `b(n)^(1/n) → L`
(Cesàro on `log b(i+1) - log b(i)`, telescoped by `Finset.sum_range_sub`). -/
lemma root_tendsto_of_ratio (b : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => b (n + 1) / b n) atTop (𝓝 L)) (hpos : ∀ᶠ n in atTop, 0 < b n) :
    Tendsto (fun n : ℕ => b n ^ ((1 : ℝ) / (n : ℝ))) atTop (𝓝 L) := by
  have hw : Tendsto (fun i : ℕ => Real.log (b (i + 1)) - Real.log (b i)) atTop
      (𝓝 (Real.log L)) := by
    have h1 : Tendsto (fun n : ℕ => Real.log (b (n + 1) / b n)) atTop (𝓝 (Real.log L)) :=
      h.log hL.ne'
    refine h1.congr' ?_
    obtain ⟨N, hN⟩ := eventually_atTop.mp hpos
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [Real.log_div (hN (n + 1) (by omega)).ne' (hN n hn).ne']
  have hc := hw.cesaro
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (Real.log (b (i + 1)) - Real.log (b i)) =
      Real.log (b n) - Real.log (b 0) := fun n => Finset.sum_range_sub (fun i => Real.log (b i)) n
  simp only [hsum] at hc
  have hz : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (b 0)) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Real.log (b 0))
  have hl : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * Real.log (b n)) atTop (𝓝 (Real.log L)) := by
    have h2 := hc.add hz
    rw [add_zero] at h2
    refine h2.congr (fun n => ?_)
    ring
  have he := (Real.continuous_exp.tendsto _).comp hl
  rw [Real.exp_log hL] at he
  refine he.congr' ?_
  filter_upwards [hpos] with n hn
  show Real.exp ((n : ℝ)⁻¹ * Real.log (b n)) = b n ^ ((1 : ℝ) / (n : ℝ))
  rw [Real.rpow_def_of_pos hn, one_div]
  congr 1
  ring

/-- Root ratios tend to `1` when the ratios tend to `L > 0`. -/
lemma root_ratio_tendsto_one (b : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (h : Tendsto (fun n : ℕ => b (n + 1) / b n) atTop (𝓝 L)) (hpos : ∀ᶠ n in atTop, 0 < b n) :
    Tendsto (fun n : ℕ => b (n + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1)) / b n ^ ((1 : ℝ) / (n : ℝ)))
      atTop (𝓝 1) := by
  have hf := root_tendsto_of_ratio b L hL h hpos
  have hf1 : Tendsto (fun n : ℕ => b (n + 1) ^ ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 L) := by
    have h3 := hf.comp (tendsto_add_atTop_nat 1)
    refine h3.congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
  have h4 := hf1.div hf hL.ne'
  rwa [div_self hL.ne'] at h4

theorem OMA.solution : OMA.R_oeis_a245769_R1.H1 := by
  intro h hpos
  have hL : (0 : ℝ) < 3 + 2 * Real.sqrt 2 := by positivity
  exact root_ratio_tendsto_one (fun n => ((OMA.S_oeis_a245769.a n : ℚ) : ℝ)) _ hL h hpos
