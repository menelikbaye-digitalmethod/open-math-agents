import OMAStatements.S_oeis_a264906

open Filter Topology OMA.S_oeis_a264906

lemma OMA.cubic_unique (d : ℕ → ℝ) (hd : d 0 = 0)
    (hs : ∀ t : ℝ, HasSum (fun k => d k * t ^ (2 * k + 1)) 0) : d 1 = 0 := by
  have hdSum : Summable d := by simpa using (hs 1).summable
  have hbound := ((summable_nat_add_iff 1).2 hdSum).norm
  let f (t : ℝ) (k : ℕ) := d (k + 1) * t ^ (2 * k)
  have hlim : Tendsto (fun t => ∑' k, f t k) (𝓝 (0 : ℝ)) (𝓝 (∑' k, f 0 k)) := by
    apply tendsto_tsum_of_dominated_convergence hbound
    · intro k
      exact (continuous_const.mul (continuous_id.pow _)).continuousAt
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < (1 : ℝ) by norm_num)] with t ht k
      have ht' : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using ht
      simpa [f, norm_mul, norm_pow] using
        (mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2 * k) (norm_nonneg t) ht'.le) (norm_nonneg (d (k + 1))))
  have hzero (t : ℝ) (ht : t ≠ 0) : (∑' k, f t k) = 0 := by
    have htail := (hasSum_nat_add_iff' 1).2 (hs t)
    simp [hd] at htail
    have he : HasSum (f t) 0 := by
      convert! (htail.div_const (t ^ 3)) using 1
      · funext k
        dsimp [f]
        rw [show 2 * (k + 1) + 1 = 2 * k + 3 by omega, pow_add]
        field_simp
      · simp
    exact he.tsum_eq
  have heq : (fun t => ∑' k, f t k) =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hzero t ht
  have hz := tendsto_nhds_unique (hlim.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' heq.symm)
  simpa [f, zero_pow_eq, mul_ite] using hz

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a264906.main) := by
  intro h
  obtain ⟨c, _, hs, hc, hn, _⟩ := h 132 (by decide)
  have hs' (t : ℝ) : HasSum (fun k => (c k : ℝ) * t ^ (2 * k + 1))
      (64 * t * Real.cos (t / 132)) := by
    convert! hs t using 1
    norm_num [show Nat.gcd 132 4 = 4 by decide]
  let b (k : ℕ) : ℝ := 64 * (-1) ^ k / (132 ^ (2 * k) * (2 * k).factorial)
  have hb (t : ℝ) : HasSum (fun k => b k * t ^ (2 * k + 1))
      (64 * t * Real.cos (t / 132)) := by
    convert! (Real.hasSum_cos (t / 132)).mul_left (64 * t) using 1
    funext k
    dsimp [b]
    rw [pow_succ, div_pow]
    ring
  have hc0 : c 0 = 64 := by norm_num [a060819, Nat.gcd] at hc ⊢; exact hc
  have hdiff := OMA.cubic_unique (fun k => (c k : ℝ) - b k) (by norm_num [hc0, b])
    (fun t => by simpa only [sub_mul, sub_self] using (hs' t).sub (hb t))
  have hc1 : c 1 = -2 / 1089 := by
    apply Rat.cast_injective (α := ℝ)
    norm_num [b] at hdiff ⊢
    linarith
  have hodd : a000265 128 = 1 := by
    unfold a000265
    rw [show 128 = 2 ^ 7 by decide, padicValNat.prime_pow]
    decide
  norm_num [hc1, hodd] at hn
