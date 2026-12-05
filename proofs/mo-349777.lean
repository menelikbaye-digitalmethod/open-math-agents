import OMAStatements.S_mo_349777

open OMA.S_mo_349777

private noncomputable def kk (n : ℕ) (p : (Fin 1 → ℂ) × (Fin 1 → ℂ)) : ℂ :=
  (((n + 1 : ℕ) : ℂ))⁻¹ * Complex.exp (((n + 1 : ℕ) : ℂ) * (p.1 0 - (starRingEnd ℂ) (p.2 0)) ^ 2)

private lemma re_sq_le (z : ℂ) : ((z - (starRingEnd ℂ) z) ^ 2).re ≤ 0 := by
  rw [Complex.sub_conj, mul_pow, Complex.I_sq, mul_neg_one, Complex.neg_re, ← Complex.ofReal_pow,
    Complex.ofReal_re]
  have := sq_nonneg (2 * z.im)
  linarith

private lemma kk_diag (n : ℕ) (z : Fin 1 → ℂ) : ‖kk n (z, z)‖ ≤ 1 / ((n : ℝ) + 1) := by
  unfold kk
  simp only [norm_mul, norm_inv, Complex.norm_exp]
  have h1 : ‖(((n + 1 : ℕ) : ℂ))‖ = (n : ℝ) + 1 := by rw [Complex.norm_natCast]; push_cast; rfl
  rw [h1]
  have h2 : (((n + 1 : ℕ) : ℂ) * (z 0 - (starRingEnd ℂ) (z 0)) ^ 2).re ≤ 0 := by
    have : (((n + 1 : ℕ) : ℂ) * (z 0 - (starRingEnd ℂ) (z 0)) ^ 2).re
        = ((n + 1 : ℕ) : ℝ) * ((z 0 - (starRingEnd ℂ) (z 0)) ^ 2).re := by
      rw [← Complex.re_ofReal_mul]; simp
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (re_sq_le _)
  have h3 : Real.exp (((n + 1 : ℕ) : ℂ) * (z 0 - (starRingEnd ℂ) (z 0)) ^ 2).re ≤ 1 :=
    Real.exp_le_one_iff.mpr h2
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [one_div]
  calc _ ≤ ((n : ℝ) + 1)⁻¹ * 1 := by gcongr
    _ = _ := by ring

private lemma kk_herm (n : ℕ) : HermitianSesqui Set.univ (kk n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w _
    dsimp only [kk]
    apply Differentiable.differentiableOn
    fun_prop
  · intro z _
    have : (fun w : Fin 1 → ℂ => (starRingEnd ℂ) (kk n (z, w))) =
        fun w => (((n + 1 : ℕ) : ℂ))⁻¹ *
          Complex.exp (((n + 1 : ℕ) : ℂ) * ((starRingEnd ℂ) (z 0) - w 0) ^ 2) := by
      funext w
      simp [kk, ← Complex.exp_conj]
    rw [this]
    apply Differentiable.differentiableOn
    fun_prop
  · intro z _ w _
    simp only [kk, map_mul, map_inv₀, ← Complex.exp_conj, map_pow, map_sub, Complex.conj_conj,
      map_natCast]
    congr 3
    ring

private lemma zero_herm : HermitianSesqui (Set.univ : Set (Fin 1 → ℂ)) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [differentiableOn_const]

theorem OMA.solution : type_of% @OMA.S_mo_349777.main := by
  intro h
  have hd : ∀ C : Set (Fin 1 → ℂ), IsCompact C → C ⊆ Set.univ →
      TendstoUniformlyOn (fun n z => kk n (z, z)) (fun z => (fun _ => (0:ℂ)) (z, z)) Filter.atTop C := by
    intro C _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn z _
    rw [dist_comm, dist_eq_norm, sub_zero]
    have h1 := kk_diag n z
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).mp (lt_of_lt_of_le hN (by linarith : (N:ℝ) ≤ (n:ℝ) + 1))
      linarith
    linarith
  have key := h 1 Set.univ isOpen_univ isConnected_univ kk (fun _ => 0) kk_herm zero_herm hd
    {((fun _ => 1 : Fin 1 → ℂ), (fun _ => 0 : Fin 1 → ℂ))} isCompact_singleton (by simp)
  have ht := key.tendsto_at (x := ((fun _ => 1 : Fin 1 → ℂ), (fun _ => 0 : Fin 1 → ℂ))) (by simp)
  have hn := ht.norm
  have hge : ∀ n : ℕ, 1 ≤ ‖kk n ((fun _ => 1 : Fin 1 → ℂ), (fun _ => 0 : Fin 1 → ℂ))‖ := by
    intro n
    unfold kk
    simp only [norm_mul, norm_inv, Complex.norm_exp]
    have h1 : ‖(((n + 1 : ℕ) : ℂ))‖ = (n : ℝ) + 1 := by rw [Complex.norm_natCast]; push_cast; rfl
    rw [h1]
    have h2 : (((n + 1 : ℕ) : ℂ) * (((fun _ => 1 : Fin 1 → ℂ) : Fin 1 → ℂ) 0 -
        (starRingEnd ℂ) (((fun _ => 0 : Fin 1 → ℂ)) 0)) ^ 2).re = (n : ℝ) + 1 := by
      simp
    rw [h2]
    have := Real.add_one_le_exp ((n : ℝ) + 1)
    have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [inv_mul_eq_div, le_div_iff₀ hp]
    linarith
  simp only [norm_zero] at hn
  obtain ⟨n, hn1⟩ := (hn.eventually (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))).exists
  exact absurd (hge n) (not_le.mpr hn1)
