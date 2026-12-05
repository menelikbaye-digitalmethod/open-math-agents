import OMAReductions.R_Mandelbrot_MLC_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `Mandelbrot.MLC.R1.H2.R1.H1`

Proves that every irrational `θ ∈ [0, 1]` lies in `(0, 1)` and strictly inside every canonical open
dyadic interval `(⌊2^n θ⌋₊ / 2^n, (⌊2^n θ⌋₊ + 1) / 2^n)` (since `2^n θ` cannot be an integer), and
that single-point convergence of `p` along these canonical intervals at tolerances `1 / (k + 1)`
implies arbitrarily small pairwise oscillation via the Archimedean property and triangle inequality.
-/

theorem OMA.solution : OMA.R_Mandelbrot_MLC_R1_H2_R1.H1 := by
  intro p θ hθ hirr
  have hθ0 : 0 < θ := lt_of_le_of_ne hθ.1 hirr.ne_zero.symm
  have hθ1 : θ < 1 := lt_of_le_of_ne hθ.2 hirr.ne_one
  refine ⟨⟨hθ0, hθ1⟩, ?_⟩
  rintro ⟨c, hc⟩ ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  obtain ⟨n, hn⟩ := hc k
  set a : ℕ := ⌊(2 : ℝ) ^ n * θ⌋₊
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have ha_le : (a : ℝ) ≤ (2 : ℝ) ^ n * θ := Nat.floor_le (mul_nonneg hpow_pos.le hθ0.le)
  have ha_ne : (a : ℝ) ≠ (2 : ℝ) ^ n * θ := by
    intro heq
    have hrat : θ = (((a : ℚ) / (2 : ℚ) ^ n : ℚ) : ℝ) := by
      push_cast
      rw [eq_div_iff hpow_pos.ne', mul_comm]
      exact heq.symm
    exact hirr.ne_rat ((a : ℚ) / (2 : ℚ) ^ n) hrat
  have ha_lt : (a : ℝ) < (2 : ℝ) ^ n * θ := lt_of_le_of_ne ha_le ha_ne
  have hlt_a1 : (2 : ℝ) ^ n * θ < (a : ℝ) + 1 := Nat.lt_floor_add_one ((2 : ℝ) ^ n * θ)
  have hθ_mem : θ ∈ Set.Ioo ((a : ℝ) / (2 : ℝ) ^ n) (((a : ℝ) + 1) / (2 : ℝ) ^ n) := by
    refine ⟨(div_lt_iff₀ hpow_pos).mpr ?_, (lt_div_iff₀ hpow_pos).mpr ?_⟩
    · linarith
    · linarith
  have hk_bound : 1 / ((k : ℝ) + 1) < ε / 2 := by
    have hkp : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_div_iff₀ hkp (by norm_num : (0 : ℝ) < 2)]
    have h2 : 2 < ε * (k : ℝ) := by
      have h := (div_lt_iff₀ hε).mp hk
      linarith
    nlinarith
  refine ⟨n, a, hθ_mem, fun q t hq ht => ?_⟩
  have hqc : dist (p q) c < 1 / ((k : ℝ) + 1) := hn q hq
  have htc : dist (p t) c < 1 / ((k : ℝ) + 1) := hn t ht
  calc dist (p q) (p t)
      ≤ dist (p q) c + dist c (p t) := dist_triangle (p q) c (p t)
    _ = dist (p q) c + dist (p t) c := by rw [dist_comm c (p t)]
    _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by linarith
    _ < ε := by linarith
