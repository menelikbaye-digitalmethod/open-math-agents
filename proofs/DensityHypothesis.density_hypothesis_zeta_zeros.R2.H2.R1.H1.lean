import OMAReductions.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `DensityHypothesis.density_hypothesis_zeta_zeros.R2.H2.R1.H1`

We prove:
1. `N(1, T) = 0` for all `T : ℝ` by `Complex.zeroCountOn_eq_zero_of_forall_ne_zero` and
   `riemannZeta_ne_zero_of_one_le_re`.
2. Monotonicity of `Complex.zeroCountOn riemannZeta` on zero-counting boxes `{σ ≤ Re s ≤ 1,
   0 < Im s ≤ T}` via `dh_finite_zero_support`.
3. Dyadic height bracketing: for every `T ≥ 2`, choosing `k = Nat.log 2 ⌊T⌋₊ + 1` gives `1 ≤ k`,
   `T ≤ 2 ^ k`, and `2 ^ k ≤ 2 * T`, transferring dyadic bounds at `(q, m)` to continuous `T ≥ 2`
   at `(σ, ε)` with constant `C' = C * 2 ^ (2 * (1 - q) + 1 / (m + 1))`.
-/

private lemma zeroCountOn_box_mono {σ₁ σ₂ T₁ T₂ : ℝ} (hσ : σ₁ ≤ σ₂) (hT : T₁ ≤ T₂) :
    Complex.zeroCountOn riemannZeta
      {s : ℂ | σ₂ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₁} ≤
    Complex.zeroCountOn riemannZeta
      {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₂} := by
  let A : Set ℂ := {s : ℂ | σ₂ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₁}
  let B : Set ℂ := {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T₂}
  have hAB : A ⊆ B := fun s hs => ⟨hσ.trans hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans hT⟩
  have hBfin : (B ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2.dh_finite_zero_support
      (σ := σ₁) (T := T₂) (S := B) Set.Subset.rfl
  have hAfin : (A ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
    hBfin.subset fun s hs => ⟨hAB hs.1, hs.2⟩
  change Complex.zeroCountOn riemannZeta A ≤ Complex.zeroCountOn riemannZeta B
  unfold Complex.zeroCountOn
  rw [finsum_mem_eq_sum _ hAfin, finsum_mem_eq_sum _ hBfin]
  refine Finset.sum_le_sum_of_subset fun s hs => ?_
  rw [Set.Finite.mem_toFinset] at hs ⊢
  exact ⟨hAB hs.1, hs.2⟩

theorem OMA.solution : OMA.R_DensityHypothesis_density_hypothesis_zeta_zeros_R2_H2_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro T
    exact Complex.zeroCountOn_eq_zero_of_forall_ne_zero fun s hs =>
      riemannZeta_ne_zero_of_one_le_re hs.1
  · intro q m σ ε C _ hq1 hqσ hexp hC hdyad
    let α : ℝ := 2 * (1 - (q : ℝ)) + 1 / ((m : ℝ) + 1)
    have hqR : (q : ℝ) < 1 := by exact_mod_cast hq1
    have hα_pos : 0 < α := by
      have h1 : 0 < 2 * (1 - (q : ℝ)) := by linarith
      have h2 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    refine ⟨C * (2 : ℝ) ^ α, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) α), ?_⟩
    intro T hT
    have hT0 : 0 < T := by linarith
    have hT1 : (1 : ℝ) ≤ T := by linarith
    have hfl_ge2 : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hfl_ne0 : ⌊T⌋₊ ≠ 0 := by omega
    let k : ℕ := Nat.log 2 ⌊T⌋₊ + 1
    have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le (Nat.log 2 ⌊T⌋₊))
    have hT_le_pow : T ≤ (2 : ℝ) ^ k := by
      have hlt_nat : ⌊T⌋₊ < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊
      have hle_nat : ⌊T⌋₊ + 1 ≤ 2 ^ k := hlt_nat
      have hle_real : (⌊T⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ k := by exact_mod_cast hle_nat
      exact (Nat.lt_floor_add_one T).le.trans hle_real
    have hpow_le_twoT : (2 : ℝ) ^ k ≤ 2 * T := by
      have hle_nat : 2 ^ Nat.log 2 ⌊T⌋₊ ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 hfl_ne0
      have hle_real : (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast hle_nat
      have hfl_le : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT0.le
      calc (2 : ℝ) ^ k = (2 : ℝ) ^ Nat.log 2 ⌊T⌋₊ * 2 := by rw [pow_succ]
        _ ≤ T * 2 := by nlinarith
        _ = 2 * T := by ring
    have hmono :
        (Complex.zeroCountOn riemannZeta
          {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} : ℝ) ≤
        (Complex.zeroCountOn riemannZeta
          {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k} : ℝ) := by
      exact_mod_cast zeroCountOn_box_mono hqσ hT_le_pow
    have hpow_rpow : ((2 : ℝ) ^ k) ^ α ≤ (2 : ℝ) ^ α * T ^ α := by
      calc ((2 : ℝ) ^ k) ^ α ≤ (2 * T) ^ α :=
            Real.rpow_le_rpow (by positivity) hpow_le_twoT hα_pos.le
        _ = (2 : ℝ) ^ α * T ^ α := Real.mul_rpow (by norm_num) hT0.le
    have hexp_rpow : T ^ α ≤ T ^ (2 * (1 - σ) + ε) :=
      Real.rpow_le_rpow_of_exponent_le hT1 hexp
    calc (Complex.zeroCountOn riemannZeta
            {s : ℂ | σ ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ T} : ℝ)
        ≤ (Complex.zeroCountOn riemannZeta
            {s : ℂ | (q : ℝ) ≤ s.re ∧ s.re ≤ 1 ∧ 0 < s.im ∧ s.im ≤ (2 : ℝ) ^ k} : ℝ) := hmono
      _ ≤ C * ((2 : ℝ) ^ k) ^ α := hdyad k hk1
      _ ≤ C * ((2 : ℝ) ^ α * T ^ α) := mul_le_mul_of_nonneg_left hpow_rpow hC.le
      _ = (C * (2 : ℝ) ^ α) * T ^ α := by ring
      _ ≤ (C * (2 : ℝ) ^ α) * T ^ (2 * (1 - σ) + ε) :=
            mul_le_mul_of_nonneg_left hexp_rpow (by positivity)
