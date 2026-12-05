import OMAReductions.R_oeis_a369967_R1

-- Step oeis-a369967.R1.H1: hypothesis H1 of reduction oeis-a369967.R1
-- Credit: @simonchenjh98

private lemma tendsto_one_fifth (s : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |5 * ((s N : ℕ) : ℤ) - 1 * ((N : ℕ) : ℤ)| < 5 * ((N : ℕ) : ℤ)) :
    Filter.Tendsto (fun N : ℕ => (s N : ℝ) / (N : ℝ)) Filter.atTop (nhds (1 / 5)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set k : ℕ := Nat.ceil (1 / ε)
  obtain ⟨N₀, hN₀⟩ := h k
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left N₀ 1) hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN1)
  have h5N : (0 : ℝ) < 5 * (N : ℝ) := by linarith
  have hk_int := hN₀ N hN0
  have h1eps : 1 / ε ≤ (k : ℝ) := Nat.le_ceil (1 / ε)
  have hk1 : (1 : ℝ) / ε < (k : ℝ) + 1 := by linarith
  have hkeps : 1 < ((k : ℝ) + 1) * ε := by
    have hmul : (1 / ε) * ε < ((k : ℝ) + 1) * ε := mul_lt_mul_of_pos_right hk1 hε
    rwa [div_mul_cancel₀ _ (ne_of_gt hε)] at hmul
  have hZ1 : -(5 * (N : ℤ)) < ((k : ℤ) + 1) * (5 * (s N : ℤ) - (N : ℤ)) ∧
      ((k : ℤ) + 1) * (5 * (s N : ℤ) - (N : ℤ)) < 5 * (N : ℤ) := by
    have hposk : (0 : ℤ) < (k : ℤ) + 1 := by omega
    have habs : |((k : ℤ) + 1) * (5 * (s N : ℤ) - (N : ℤ))| < 5 * (N : ℤ) := by
      rw [abs_mul, abs_of_pos hposk]
      simpa [one_mul] using hk_int
    exact abs_lt.mp habs
  have hR1 : -(5 * (N : ℝ)) < ((k : ℝ) + 1) * (5 * (s N : ℝ) - (N : ℝ)) := by
    have hcast : ((-(5 * (N : ℤ)) : ℤ) : ℝ) <
        ((((k : ℤ) + 1) * (5 * (s N : ℤ) - (N : ℤ)) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.1
    push_cast at hcast
    exact hcast
  have hR2 : ((k : ℝ) + 1) * (5 * (s N : ℝ) - (N : ℝ)) < 5 * (N : ℝ) := by
    have hcast : ((((k : ℤ) + 1) * (5 * (s N : ℤ) - (N : ℤ)) : ℤ) : ℝ) <
        ((5 * (N : ℤ) : ℤ) : ℝ) :=
      Int.cast_lt.mpr hZ1.2
    push_cast at hcast
    exact hcast
  have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h5N_lt : 5 * (N : ℝ) < ((k : ℝ) + 1) * (ε * (5 * (N : ℝ))) := by
    have hm := mul_lt_mul_of_pos_right hkeps h5N
    rw [one_mul, mul_assoc] at hm
    exact hm
  have hbound : |5 * (s N : ℝ) - (N : ℝ)| < ε * (5 * (N : ℝ)) := by
    rw [abs_lt]
    constructor
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      rw [mul_neg]
      linarith
    · refine lt_of_mul_lt_mul_left ?_ (le_of_lt hkpos)
      linarith
  rw [Real.dist_eq]
  have hdiff : (s N : ℝ) / (N : ℝ) - 1 / 5 = (5 * (s N : ℝ) - (N : ℝ)) / (5 * (N : ℝ)) := by
    apply mul_right_cancel₀ (ne_of_gt h5N)
    calc ((s N : ℝ) / (N : ℝ) - 1 / 5) * (5 * (N : ℝ))
        = 5 * ((s N : ℝ) / (N : ℝ) * (N : ℝ)) - (N : ℝ) := by ring
      _ = 5 * (s N : ℝ) - (N : ℝ) := by rw [div_mul_cancel₀ _ (ne_of_gt hNR)]
      _ = (5 * (s N : ℝ) - (N : ℝ)) / (5 * (N : ℝ)) * (5 * (N : ℝ)) :=
          (div_mul_cancel₀ _ (ne_of_gt h5N)).symm
  rw [hdiff, abs_div, abs_of_pos h5N, div_lt_iff₀ h5N]
  exact hbound

theorem OMA.solution : OMA.R_oeis_a369967_R1.H1 := by
  unfold OMA.R_oeis_a369967_R1.H1
  exact tendsto_one_fifth _
