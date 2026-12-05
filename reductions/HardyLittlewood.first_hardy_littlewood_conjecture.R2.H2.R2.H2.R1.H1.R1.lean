import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1: Separating the Zero-Frequency Major Arc from Nonzero Frequencies

This reduction splits the Circle Method pairwise exponential-sum target `R2.H2.R2.H2.R1.H1`
by separating the `ξ = 0` (DC / zero-frequency) major arc from the nonzero frequencies
`ξ ∈ Finset.Ico 1 (N + 1)`:
- `H1`: Vanishing of the normalized zero-frequency balanced sum
  `(1 / N) * ∑_{1 ≤ n ≤ N, n ≡ r (mod W)} ((W.totient / W) * Λ(n + c) - 1) → 0`
  for every `W > 0`, `r : ZMod W`, and `c` with `IsUnit (r + c)`. (Provable directly from
  PNT in arithmetic progressions / `R2.H2.R2.H1`.)
- `H2`: Cancellation of the nonzero-frequency (`1 ≤ ξ ≤ N`) Parseval correlation sum.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- Vanishing of the zero-frequency (`ξ = 0`) balanced `W`-tricked exponential sum on every
arithmetic progression `n ≡ r (mod W)` with `r + c` a unit modulo `W`. -/
def H1 : Prop :=
  ∀ (W : ℕ), 0 < W → ∀ (r : ZMod W) (c : ℕ), IsUnit (r + (c : ZMod W)) →
    Tendsto (fun N : ℕ =>
      (1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + c) - 1))
      atTop (𝓝 0)

/-- Circle Method cancellation over nonzero frequencies `ξ ∈ Finset.Ico 1 (N + 1)` for
pairwise (`|I| = 2`) balanced `W`-tricked correlations on every surviving residue class. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

lemma range_succ_eq_insert_Ico (N : ℕ) :
    Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
  ext x
  simp only [mem_range, mem_insert, mem_Ico]
  omega

lemma zero_freq_parseval_tendsto_zero (hH1 : H1) (W : ℕ) (hW : 0 < W)
    (r : ZMod W) (c₁ c₂ : ℕ)
    (hu₁ : IsUnit (r + (c₁ : ZMod W))) (hu₂ : IsUnit (r + (c₂ : ZMod W))) :
    Tendsto (fun N : ℕ =>
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₁) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((0 : ℕ) : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((0 : ℕ) : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))))‖)
      atTop (𝓝 0) := by
  have h1 := hH1 W hW r c₁ hu₁
  have h2 := hH1 W hW r c₂ hu₂
  have hratio : Tendsto (fun N : ℕ => (N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h := (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
      rw [add_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      simp only [Pi.inv_apply]; push_cast; field_simp
    have h := hinv.inv₀ one_ne_zero
    rw [inv_one] at h
    refine h.congr' ?_
    filter_upwards with N
    simp [inv_div]
  have hprod : Tendsto (fun N : ℕ =>
      |(W : ℝ) * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₁) - 1)) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₂) - 1))|)
      atTop (𝓝 0) := by
    have h := (((hratio.const_mul (W : ℝ)).mul h1).mul h2).abs
    simpa using h
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hN1' : ((N + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hexp0 : ∀ n : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * (((0 : ℕ) : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))) = 1 := by
    intro n; simp
  simp_rw [hexp0, mul_one]
  set S₁ : ℝ := ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
    ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₁) - 1)
  set S₂ : ℝ := ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
    ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₂) - 1)
  have hS1 : (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₁) - 1 : ℝ) : ℂ)) = (S₁ : ℂ) := by
    simp [S₁]
  have hS2 : starRingEnd ℂ (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₂) - 1 : ℝ) : ℂ)) = (S₂ : ℂ) := by
    have hcast : (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + c₂) - 1 : ℝ) : ℂ)) = (S₂ : ℂ) := by
      simp [S₂]
    rw [hcast, Complex.conj_ofReal]
  rw [hS1, hS2]
  have hreal : ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) * ((S₁ : ℂ) * (S₂ : ℂ)) =
      (((W : ℝ) * ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₂) : ℝ) : ℂ) := by
    push_cast
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hN1c : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    field_simp [hNc, hN1c]
  rw [hreal, Complex.norm_real, Real.norm_eq_abs]

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (half_pos hε)
  filter_upwards [h2] with s hs
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  have h0 := Metric.tendsto_nhds.mp
    (zero_freq_parseval_tendsto_zero hH1 W hWpos r (m i₁) (m i₂) (hr i₁) (hr i₂))
    (ε / 2) (half_pos hε)
  filter_upwards [h0, hs r hr] with N h0N h2N
  have hsplit :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.range (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ((∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((0 : ℕ) : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((0 : ℕ) : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    rw [range_succ_eq_insert_Ico N, Finset.sum_insert (by simp), mul_add]
  rw [hsplit]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h0N
  exact (norm_add_le _ _).trans_lt (by linarith)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1
