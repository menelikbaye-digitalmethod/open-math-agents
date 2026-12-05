import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2

-- Reduction HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H2.R2.H1.R1 of step HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R2.H2.R1.H2.R1.H1.R1.H2.R2.H1

/-!
# Elimination of the small-`n` von Mangoldt cutoff from the ternary Vaughan Type I sum

Splits the first exponential sum `E₁` in the Vaughan Type I step `H1` into:
- the small-`n` truncation branch (`n + m i₁ ≤ U = ⌊N^(1/4)⌋ + 1`), whose contribution to the
  strictly interior 2D ternary Fourier sum vanishes unconditionally as `O(W U (log(N + M) + 1)³ / N)`
  via discrete Fourier orthogonality and Parseval's identity (`H1`); and
- the pure Vaughan Type I bilinear/divisor sum with zero small-`n` branch (`H2`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Any interior 2D ternary Fourier sum whose first weight vanishes above `⌊N^(1/4)⌋ + 1` and
whose three weights grow at most logarithmically tends to zero as `N → ∞`. -/
def H1 : Prop :=
  ∀ (W M : ℕ) (ε : ℝ), 1 ≤ M → 0 < ε →
    ∀ (a₁ a₂ a₃ : ℕ → ℕ → ℝ),
      (∀ N n, Nat.sqrt (Nat.sqrt N) + 1 < n → a₁ N n = 0) →
      (∀ N n, 1 ≤ n → n ≤ N → |a₁ N n| ≤ Real.log ((N + M : ℕ) : ℝ) + 1) →
      (∀ N n, 1 ≤ n → n ≤ N → |a₂ N n| ≤ Real.log ((N + M : ℕ) : ℝ) + 1) →
      (∀ N n, 1 ≤ n → n ≤ N → |a₃ N n| ≤ Real.log ((N + M : ℕ) : ℝ) + 1) →
      ∀ᶠ N : ℕ in atTop,
        let F : (ℕ → ℕ → ℝ) → ℕ → ℂ := fun a ξ =>
          ∑ n ∈ Finset.Ioc 0 N, (a N n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
        ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
          ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
            F a₁ ξ₁ * F a₂ ξ₂ * starRingEnd ℂ (F a₃ (ξ₁ + ξ₂))‖ < ε

/-- Strictly interior 2D ternary Fourier cancellation for the pure Vaughan Type I sum with zero
small-`n` branch (`n + m i₁ ≤ U` set to `0`). -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      let E₁' : ℕ → ℂ := fun ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) *
            (if n + m i₁ ≤ U then 0 else
              (∑ d ∈ (n + m i₁).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)) -
              (∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
                (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E₁' ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2.H1 := by
  intro hsmall hmain k m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
  have hm := hmain m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 (ε / 2) (half_pos hε)
  filter_upwards [hm] with s hs
  intro W r hr
  let M : ℕ := m i₁ + m i₂ + m i₃ + 1
  have hM : 1 ≤ M := by dsimp [M]; omega
  let a₁ : ℕ → ℕ → ℝ := fun N n =>
    if (n : ZMod W) = r ∧ n + m i₁ ≤ Nat.sqrt (Nat.sqrt N) + 1 then
      (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₁)
    else 0
  let a₂ : ℕ → ℕ → ℝ := fun _ n =>
    if (n : ZMod W) = r then (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 else 0
  let a₃ : ℕ → ℕ → ℝ := fun _ n =>
    if (n : ZMod W) = r then (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₃) - 1 else 0
  have hW_nn : (0 : ℝ) ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hW_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (Nat.cast_le.mpr (Nat.totient_le W)) (Nat.cast_nonneg W)
  have hterm_bd : ∀ (j : Fin (k + 2)), m j ≤ M → ∀ N n, 1 ≤ n → n ≤ N →
      0 ≤ (W.totient : ℝ) / (W : ℝ) * Λ (n + m j) ∧
      (W.totient : ℝ) / (W : ℝ) * Λ (n + m j) ≤ Real.log ((N + M : ℕ) : ℝ) := by
    intro j hmj N n hn1 hnN
    refine ⟨mul_nonneg hW_nn ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
    have hlog_le : Real.log ((n + m j : ℕ) : ℝ) ≤ Real.log ((N + M : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n + m j))
        (by exact_mod_cast (by omega : n + m j ≤ N + M))
    have hv : Λ (n + m j) ≤ Real.log ((N + M : ℕ) : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans hlog_le
    calc (W.totient : ℝ) / (W : ℝ) * Λ (n + m j)
        ≤ 1 * Λ (n + m j) := mul_le_mul_of_nonneg_right hW_le ArithmeticFunction.vonMangoldt_nonneg
      _ = Λ (n + m j) := one_mul _
      _ ≤ Real.log ((N + M : ℕ) : ℝ) := hv
  have hlog_nn : ∀ N : ℕ, 0 ≤ Real.log ((N + M : ℕ) : ℝ) := fun N =>
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N + M))
  have ha1_supp : ∀ N n, Nat.sqrt (Nat.sqrt N) + 1 < n → a₁ N n = 0 := fun N n hn => by
    dsimp [a₁]
    exact if_neg (by omega)
  have ha1_bd : ∀ N n, 1 ≤ n → n ≤ N → |a₁ N n| ≤ Real.log ((N + M : ℕ) : ℝ) + 1 := by
    intro N n hn1 hnN
    dsimp [a₁]
    split_ifs
    · obtain ⟨h0, hle⟩ := hterm_bd i₁ (by dsimp [M]; omega) N n hn1 hnN
      rw [abs_of_nonneg h0]
      linarith
    · rw [abs_zero]
      linarith [hlog_nn N]
  have ha2_bd : ∀ N n, 1 ≤ n → n ≤ N → |a₂ N n| ≤ Real.log ((N + M : ℕ) : ℝ) + 1 := by
    intro N n hn1 hnN
    dsimp [a₂]
    split_ifs
    · obtain ⟨h0, hle⟩ := hterm_bd i₂ (by dsimp [M]; omega) N n hn1 hnN
      calc |(W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1|
          ≤ |(W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂)| + |1| := abs_sub _ _
        _ = (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) + 1 := by rw [abs_of_nonneg h0, abs_one]
        _ ≤ Real.log ((N + M : ℕ) : ℝ) + 1 := by linarith
    · rw [abs_zero]
      linarith [hlog_nn N]
  have ha3_bd : ∀ N n, 1 ≤ n → n ≤ N → |a₃ N n| ≤ Real.log ((N + M : ℕ) : ℝ) + 1 := by
    intro N n hn1 hnN
    dsimp [a₃]
    split_ifs
    · obtain ⟨h0, hle⟩ := hterm_bd i₃ (by dsimp [M]; omega) N n hn1 hnN
      calc |(W.totient : ℝ) / (W : ℝ) * Λ (n + m i₃) - 1|
          ≤ |(W.totient : ℝ) / (W : ℝ) * Λ (n + m i₃)| + |1| := abs_sub _ _
        _ = (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₃) + 1 := by rw [abs_of_nonneg h0, abs_one]
        _ ≤ Real.log ((N + M : ℕ) : ℝ) + 1 := by linarith
    · rw [abs_zero]
      linarith [hlog_nn N]
  have hsm := hsmall W M (ε / 2) hM (half_pos hε) a₁ a₂ a₃ ha1_supp ha1_bd ha2_bd ha3_bd
  filter_upwards [hs r hr, hsm] with N hN_main hN_small
  set U := Nat.sqrt (Nat.sqrt N) + 1
  let expN : ℕ → ℕ → ℂ := fun ξ n =>
    Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  let F : (ℕ → ℕ → ℝ) → ℕ → ℂ := fun a ξ => ∑ n ∈ Finset.Ioc 0 N, (a N n : ℂ) * expN ξ n
  let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i) - 1 : ℝ) : ℂ) * expN ξ n
  let E₁ : ℕ → ℂ := fun ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) *
        (if n + m i₁ ≤ U then Λ (n + m i₁) else
          (∑ d ∈ (n + m i₁).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)) -
          (∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))) - 1 : ℝ) : ℂ) *
        expN ξ n
  let E₁' : ℕ → ℂ := fun ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) *
        (if n + m i₁ ≤ U then 0 else
          (∑ d ∈ (n + m i₁).divisors.filter (· ≤ U), (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)) -
          (∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))) - 1 : ℝ) : ℂ) *
        expN ξ n
  have hE2 : ∀ ξ, E i₂ ξ = F a₂ ξ := fun ξ => by
    dsimp [E, F, a₂]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hE3 : ∀ ξ, E i₃ ξ = F a₃ ξ := fun ξ => by
    dsimp [E, F, a₃]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs <;> simp
  have hE1 : ∀ ξ, E₁ ξ = F a₁ ξ + E₁' ξ := fun ξ => by
    dsimp [E₁, F, E₁', a₁, U]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnr : (n : ZMod W) = r
    · by_cases hle : n + m i₁ ≤ Nat.sqrt (Nat.sqrt N) + 1
      · simp only [hnr, hle, and_self, ↓reduceIte, mul_zero, zero_sub, Complex.ofReal_neg,
          Complex.ofReal_one]
        push_cast
        ring
      · simp only [hnr, hle, and_false, ↓reduceIte, Complex.ofReal_zero, zero_mul, zero_add]
    · simp only [hnr, false_and, ↓reduceIte, Complex.ofReal_zero, zero_mul, add_zero]
  have hsplit :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)) =
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          F a₁ ξ₁ * F a₂ ξ₂ * starRingEnd ℂ (F a₃ (ξ₁ + ξ₂)) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E₁' ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ξ₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ξ₂ _ => ?_
    rw [hE1 ξ₁, add_mul, add_mul, hE2 ξ₂, hE3 (ξ₁ + ξ₂)]
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
    ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
      E₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε
  rw [hsplit]
  exact (norm_add_le _ _).trans_lt (by linarith)

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H1_R1
