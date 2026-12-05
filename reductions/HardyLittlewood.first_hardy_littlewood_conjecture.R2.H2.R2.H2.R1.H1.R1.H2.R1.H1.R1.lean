import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1: Vaughan Type I Split and Small-n Cutoff Elimination

This reduction takes the Vaughan Type I (plus small-`n` and balanced `-1`) correlation sum
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H1` with cutoff `U = ⌊N^(1/4)⌋ + 1`:
1. Unconditionally proves via exact discrete Parseval that the small-`n` cutoff piece
   (`n + m i₁ ≤ U`) contributes `o(1)` as `N → ∞`.
2. Splits the remaining `U < n + m i₁` Type I weight into:
   - `H1` (Type Ia): smooth divisor-log sum `∑_{d ≤ U, d ∣ n + m i₁} μ(d) log((n + m i₁) / d)`
     balanced by `-1`.
   - `H2` (Type Ib): double-truncated `μ * Λ` sum
     `-∑_{a ∣ n + m i₁, (n + m i₁) / a ≤ U} (∑_{d ≤ U, d ∣ a} μ(d)) Λ((n + m i₁) / a)`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Nonzero-frequency Circle Method cancellation for the Vaughan Type Ia (smooth divisor-log
minus `1`) part of the first exponential sum with cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((if U < n + m i₁ then
                (W.totient : ℝ) / (W : ℝ) *
                  ∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
                    (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)
              else 0) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- Nonzero-frequency Circle Method cancellation for the Vaughan Type Ib (double-truncated
`μ * Λ`) part of the first exponential sum with cutoff `U = ⌊N^(1/4)⌋ + 1`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((if U < n + m i₁ then
                -((W.totient : ℝ) / (W : ℝ)) *
                  ∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
                    (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)
              else 0 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

lemma typeI_weight_split (W U x : ℕ) :
    ((W.totient : ℝ) / (W : ℝ) *
      (if x ≤ U then Λ x else
        (∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)) -
        (∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
          (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a))) - 1) =
    (if x ≤ U then (W.totient : ℝ) / (W : ℝ) * Λ x else 0) +
    ((if U < x then
        (W.totient : ℝ) / (W : ℝ) *
          ∑ d ∈ x.divisors.filter (· ≤ U), (μ d : ℝ) * Real.log (x / d : ℕ)
      else 0) - 1) +
    (if U < x then
        -((W.totient : ℝ) / (W : ℝ)) *
          ∑ a ∈ x.divisors.filter (fun a => x / a ≤ U),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ (x / a)
      else 0) := by
  by_cases hx : x ≤ U
  · have hnot : ¬ U < x := not_lt.mpr hx
    simp only [hx, hnot, ↓reduceIte]
    ring
  · have hlt : U < x := Nat.lt_of_not_ge hx
    simp only [hx, hlt, ↓reduceIte]
    ring

lemma nonzero_freq_parseval (W N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N)
    (f g : ℕ → ℝ) :
    ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ Finset.Ico 1 (N + 1),
        (∑ n ∈ A, (f n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ A, (g n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
    (((W : ℝ) / (N : ℝ) * ∑ n ∈ A, f n * g n -
      (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ A, f n) * (∑ n ∈ A, g n) : ℝ) : ℂ) := by
  have hpars := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.discrete_parseval
    N A hA f g
  have hrange :
      ∑ ξ ∈ Finset.range (N + 1),
        (∑ n ∈ A, (f n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ A, (g n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      ((∑ n ∈ A, f n : ℝ) : ℂ) * ((∑ n ∈ A, g n : ℝ) : ℂ) +
      ∑ ξ ∈ Finset.Ico 1 (N + 1),
        (∑ n ∈ A, (f n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ A, (g n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos N)]
    congr 1
    simp [← Complex.ofReal_sum, Complex.conj_ofReal]
  have hmul :
      ((W : ℂ) / (N : ℂ)) * ((∑ n ∈ A, f n * g n : ℝ) : ℂ) =
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        (((∑ n ∈ A, f n : ℝ) : ℂ) * ((∑ n ∈ A, g n : ℝ) : ℂ)) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ A, (f n : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ A, (g n : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    rw [hpars, hrange]
    ring
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast]
  linear_combination -hmul

lemma vonMangoldt_le_log_of_le {x M : ℕ} (hx : x ≤ M) (hM : 1 ≤ M) :
    Λ x ≤ Real.log (M : ℝ) := by
  calc
    Λ x ≤ Real.log (x : ℝ) := ArithmeticFunction.vonMangoldt_le_log
    _ ≤ Real.log (M : ℝ) := by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast hM)
      · exact Real.log_le_log (by positivity) (by exact_mod_cast hx)

lemma small_n_vanishes (W c₁ c₂ : ℕ) (r : ZMod W) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((if n + c₁ ≤ U then (W.totient : ℝ) / (W : ℝ) * Λ (n + c₁) else 0 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε := by
  set C : ℕ := c₁ + c₂ + 2
  set K : ℝ := 200 * (W : ℝ) / ε + 1
  have hKpos : 0 < K := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K ^ 4)
  filter_upwards [eventually_ge_atTop (max (max C 1) N₀)] with N hN
  have hNC : C ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN₀ : N₀ ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set A := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set f : ℕ → ℝ := fun n => if n + c₁ ≤ U then (W.totient : ℝ) / (W : ℝ) * Λ (n + c₁) else 0
  set g : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) - 1
  have hA : A ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  dsimp only
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
    ∑ ξ ∈ Finset.Ico 1 (N + 1),
      (∑ n ∈ A, (f n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      starRingEnd ℂ
        (∑ n ∈ A, (g n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε
  rw [nonzero_freq_parseval W N A hA f g, Complex.norm_real, Real.norm_eq_abs]
  set M : ℕ := N + C
  have hM1 : 1 ≤ M := by omega
  set L : ℝ := Real.log (M : ℝ) + 1
  have hlogM_nonneg : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM1)
  have hLnonneg : 0 ≤ L := by linarith
  have hphi_nonneg : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
  have hphi_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos W with rfl | hWpos
    · simp
    · rw [div_le_one (by exact_mod_cast hWpos)]
      exact_mod_cast Nat.totient_le W
  have hf_bound : ∀ n ∈ A, |f n| ≤ L := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Ioc.mp (hA hn)).2
    dsimp only [f]
    split_ifs with hle
    · have hlam_nonneg : 0 ≤ Λ (n + c₁) := ArithmeticFunction.vonMangoldt_nonneg
      have hprod_nonneg : 0 ≤ (W.totient : ℝ) / (W : ℝ) * Λ (n + c₁) :=
        mul_nonneg hphi_nonneg hlam_nonneg
      rw [abs_of_nonneg hprod_nonneg]
      have hlam_le : Λ (n + c₁) ≤ Real.log (M : ℝ) :=
        vonMangoldt_le_log_of_le (by omega) hM1
      calc
        (W.totient : ℝ) / (W : ℝ) * Λ (n + c₁) ≤ 1 * Real.log (M : ℝ) :=
          mul_le_mul hphi_le hlam_le hlam_nonneg zero_le_one
        _ ≤ L := by linarith
    · rw [abs_zero]; exact hLnonneg
  have hg_bound : ∀ n ∈ A, |g n| ≤ L := by
    intro n hn
    have hnN : n ≤ N := (Finset.mem_Ioc.mp (hA hn)).2
    dsimp only [g]
    have hlam_nonneg : 0 ≤ Λ (n + c₂) := ArithmeticFunction.vonMangoldt_nonneg
    have hlam_le : Λ (n + c₂) ≤ Real.log (M : ℝ) :=
      vonMangoldt_le_log_of_le (by omega) hM1
    have hprod_nonneg : 0 ≤ (W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) :=
      mul_nonneg hphi_nonneg hlam_nonneg
    have hprod_le : (W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) ≤ Real.log (M : ℝ) := by
      calc
        (W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) ≤ 1 * Real.log (M : ℝ) :=
          mul_le_mul hphi_le hlam_le hlam_nonneg zero_le_one
        _ = Real.log (M : ℝ) := one_mul _
    calc
      |(W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) - 1|
          ≤ |(W.totient : ℝ) / (W : ℝ) * Λ (n + c₂)| + |(-1 : ℝ)| := by
            simpa [sub_eq_add_neg] using abs_add_le ((W.totient : ℝ) / (W : ℝ) * Λ (n + c₂)) (-1)
      _ = (W.totient : ℝ) / (W : ℝ) * Λ (n + c₂) + 1 := by
            rw [abs_of_nonneg hprod_nonneg]; norm_num
      _ ≤ L := by linarith
  set Asmall := A.filter (fun n => n + c₁ ≤ U)
  have hAsmall_card : (Asmall.card : ℝ) ≤ (U : ℝ) := by
    have hsub : Asmall ⊆ Finset.Ioc 0 U := by
      intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hnIoc := Finset.mem_Ioc.mp (hA hn'.1)
      exact Finset.mem_Ioc.mpr ⟨hnIoc.1, by omega⟩
    have hle : Asmall.card ≤ (Finset.Ioc 0 U).card := Finset.card_le_card hsub
    rw [Nat.card_Ioc, Nat.sub_zero] at hle
    exact_mod_cast hle
  have hA_card : (A.card : ℝ) ≤ (N : ℝ) := by
    have hle : A.card ≤ (Finset.Ioc 0 N).card := Finset.card_le_card hA
    rw [Nat.card_Ioc, Nat.sub_zero] at hle
    exact_mod_cast hle
  have hfg_sum : |∑ n ∈ A, f n * g n| ≤ (U : ℝ) * L ^ 2 := by
    have heq : ∑ n ∈ A, f n * g n = ∑ n ∈ Asmall, f n * g n := by
      symm
      exact Finset.sum_filter_of_ne (fun n _ hne => by
        by_contra hnot
        exact hne (by simp [f, hnot]))
    rw [heq]
    calc
      |∑ n ∈ Asmall, f n * g n| ≤ ∑ n ∈ Asmall, |f n * g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Asmall, L ^ 2 := by
        apply Finset.sum_le_sum
        intro n hn
        have hnA : n ∈ A := (Finset.mem_filter.mp hn).1
        rw [abs_mul, sq]
        exact mul_le_mul (hf_bound n hnA) (hg_bound n hnA) (abs_nonneg _) hLnonneg
      _ = (Asmall.card : ℝ) * L ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right hAsmall_card (sq_nonneg L)
  have hf_sum : |∑ n ∈ A, f n| ≤ (U : ℝ) * L := by
    have heq : ∑ n ∈ A, f n = ∑ n ∈ Asmall, f n := by
      symm
      exact Finset.sum_filter_of_ne (fun n _ hne => by
        by_contra hnot
        exact hne (by simp [f, hnot]))
    rw [heq]
    calc
      |∑ n ∈ Asmall, f n| ≤ ∑ n ∈ Asmall, |f n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Asmall, L := Finset.sum_le_sum fun n hn => hf_bound n (Finset.mem_filter.mp hn).1
      _ = (Asmall.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (U : ℝ) * L := mul_le_mul_of_nonneg_right hAsmall_card hLnonneg
  have hg_sum : |∑ n ∈ A, g n| ≤ (N : ℝ) * L := by
    calc
      |∑ n ∈ A, g n| ≤ ∑ n ∈ A, |g n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ A, L := Finset.sum_le_sum fun n hn => hg_bound n hn
      _ = (A.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * L := mul_le_mul_of_nonneg_right hA_card hLnonneg
  have hmain_bound :
      |(W : ℝ) / (N : ℝ) * ∑ n ∈ A, f n * g n -
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ A, f n) * (∑ n ∈ A, g n)| ≤
      2 * (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) := by
    have htri := abs_sub ((W : ℝ) / (N : ℝ) * ∑ n ∈ A, f n * g n)
      ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ A, f n) * (∑ n ∈ A, g n))
    have h1 : |(W : ℝ) / (N : ℝ) * ∑ n ∈ A, f n * g n| ≤
        (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (W : ℝ) / (N : ℝ))]
      calc
        (W : ℝ) / (N : ℝ) * |∑ n ∈ A, f n * g n|
            ≤ (W : ℝ) / (N : ℝ) * ((U : ℝ) * L ^ 2) :=
              mul_le_mul_of_nonneg_left hfg_sum (by positivity)
        _ = (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) := by ring
    have h2 : |(W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ A, f n) * (∑ n ∈ A, g n)| ≤
        (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) := by
      rw [abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)))]
      have hprod : |∑ n ∈ A, f n| * |∑ n ∈ A, g n| ≤ ((U : ℝ) * L) * ((N : ℝ) * L) :=
        mul_le_mul hf_sum hg_sum (abs_nonneg _) (by positivity)
      have hN1_le : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ N
      calc
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * |∑ n ∈ A, f n| * |∑ n ∈ A, g n|
            = (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (|∑ n ∈ A, f n| * |∑ n ∈ A, g n|) := by
              ring
        _ ≤ (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (((U : ℝ) * L) * ((N : ℝ) * L)) :=
              mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = (W : ℝ) * (U : ℝ) * L ^ 2 / ((N + 1 : ℕ) : ℝ) := by
              field_simp [hNpos.ne']
        _ ≤ (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hNpos hN1_le
    calc
      _ ≤ _ := htri
      _ ≤ (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) + (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) :=
        add_le_add h1 h2
      _ = 2 * (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) := by ring
  set t : ℝ := Real.sqrt (Real.sqrt (M : ℝ))
  have ht1 : 1 ≤ t := by
    have h1 : (1 : ℝ) ≤ Real.sqrt (M : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hM1)
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  have htpos : 0 < t := by linarith
  have ht4 : t ^ 4 = (M : ℝ) := by
    have hsq1 : t ^ 2 = Real.sqrt (M : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (M : ℝ)) ^ 2 := by rw [hsq1]
      _ = (M : ℝ) := Real.sq_sqrt (by positivity)
  have hlog_le : Real.log (M : ℝ) ≤ 4 * t := by
    rw [← ht4, Real.log_pow]
    have hlt := Real.log_le_sub_one_of_pos htpos
    push_cast
    linarith
  have hL_le : L ≤ 5 * t := by dsimp only [L]; linarith
  have hL2_le : L ^ 2 ≤ 25 * t ^ 2 := by nlinarith
  have hu_le : (Nat.sqrt (Nat.sqrt N) : ℝ) ≤ t := by
    set u := Nat.sqrt (Nat.sqrt N)
    have hu4_nat : u ^ 4 ≤ N := by
      have h1 : u * u ≤ Nat.sqrt N := Nat.sqrt_le (Nat.sqrt N)
      have h2 : Nat.sqrt N * Nat.sqrt N ≤ N := Nat.sqrt_le N
      have h3 : (u * u) * (u * u) ≤ Nat.sqrt N * Nat.sqrt N := Nat.mul_le_mul h1 h1
      calc
        u ^ 4 = (u * u) * (u * u) := by ring
        _ ≤ N := le_trans h3 h2
    have hu4 : (u : ℝ) ^ 4 ≤ t ^ 4 := by
      rw [ht4]
      have : u ^ 4 ≤ M := by omega
      exact_mod_cast this
    by_contra hgt
    push Not at hgt
    have hsq1 : t ^ 2 < (u : ℝ) ^ 2 := by nlinarith
    have hsq2 : t ^ 4 < (u : ℝ) ^ 4 := by nlinarith
    linarith
  have hU_le : (U : ℝ) ≤ 2 * t := by
    have hUcast : (U : ℝ) = (Nat.sqrt (Nat.sqrt N) : ℝ) + 1 := by
      dsimp only [U]; push_cast; rfl
    linarith
  have ht4_le_2N : t ^ 4 ≤ 2 * (N : ℝ) := by
    rw [ht4]
    have : M ≤ 2 * N := by omega
    exact_mod_cast this
  have hbound_t : 2 * (W : ℝ) * (U : ℝ) * L ^ 2 / (N : ℝ) ≤ 200 * (W : ℝ) / t := by
    have hnum : 2 * (W : ℝ) * (U : ℝ) * L ^ 2 ≤ 2 * (W : ℝ) * (2 * t) * (25 * t ^ 2) := by
      have hUL : (U : ℝ) * L ^ 2 ≤ (2 * t) * (25 * t ^ 2) :=
        mul_le_mul hU_le hL2_le (sq_nonneg L) (by positivity)
      have hW0 : 0 ≤ 2 * (W : ℝ) := by positivity
      calc
        2 * (W : ℝ) * (U : ℝ) * L ^ 2 = (2 * (W : ℝ)) * ((U : ℝ) * L ^ 2) := by ring
        _ ≤ (2 * (W : ℝ)) * ((2 * t) * (25 * t ^ 2)) := mul_le_mul_of_nonneg_left hUL hW0
        _ = 2 * (W : ℝ) * (2 * t) * (25 * t ^ 2) := by ring
    rw [div_le_div_iff₀ hNpos htpos]
    calc
      2 * (W : ℝ) * (U : ℝ) * L ^ 2 * t ≤ 2 * (W : ℝ) * (2 * t) * (25 * t ^ 2) * t :=
        mul_le_mul_of_nonneg_right hnum htpos.le
      _ = 100 * (W : ℝ) * t ^ 4 := by ring
      _ ≤ 100 * (W : ℝ) * (2 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left ht4_le_2N (by positivity)
      _ = 200 * (W : ℝ) * (N : ℝ) := by ring
  have hKt : K < t := by
    have hK4 : K ^ 4 < t ^ 4 := by
      rw [ht4]
      have hN₀M : (N₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : N₀ ≤ M)
      linarith
    by_contra hle
    push Not at hle
    have hsq1 : t ^ 2 ≤ K ^ 2 := by nlinarith
    have hsq2 : t ^ 4 ≤ K ^ 4 := by nlinarith
    linarith
  have hlt_eps : 200 * (W : ℝ) / t < ε := by
    rw [div_lt_iff₀ htpos]
    have h1 : 200 * (W : ℝ) / ε < t := by dsimp only [K] at hKt; linarith
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith
  linarith

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 3) (by positivity)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 3) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hsmall := small_n_vanishes W (m i₁) (m i₂) r (ε / 3) (by positivity)
  filter_upwards [hs1 r hr, hs2 r hr, hsmall] with N h1N h2N hsmallN
  set U := Nat.sqrt (Nat.sqrt N) + 1
  have hsplit :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) *
              (if n + m i₁ ≤ U then Λ (n + m i₁) else
                (∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
                  (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)) -
                (∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
                  (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((if n + m i₁ ≤ U then (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₁) else 0 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((if U < n + m i₁ then
                (W.totient : ℝ) / (W : ℝ) *
                  ∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
                    (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)
              else 0) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
        ∑ ξ ∈ Finset.Ico 1 (N + 1),
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((if U < n + m i₁ then
                -((W.totient : ℝ) / (W : ℝ)) *
                  ∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
                    (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)
              else 0 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) := by
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro ξ _
    rw [← add_mul, ← add_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [← add_mul, ← add_mul, ← Complex.ofReal_add, ← Complex.ofReal_add,
      ← typeI_weight_split W U (n + m i₁)]
  dsimp only at h1N h2N hsmallN ⊢
  rw [hsplit]
  have htri1 := norm_add_le
    (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ Finset.Ico 1 (N + 1),
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((if n + m i₁ ≤ U then (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₁) else 0 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) +
    ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ Finset.Ico 1 (N + 1),
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((if U < n + m i₁ then
              (W.totient : ℝ) / (W : ℝ) *
                ∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
                  (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)
            else 0) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))))
    (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ Finset.Ico 1 (N + 1),
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((if U < n + m i₁ then
              -((W.totient : ℝ) / (W : ℝ)) *
                ∑ a ∈ (n + m i₁).divisors.filter (fun a => (n + m i₁) / a ≤ U),
                  (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)
            else 0 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))))
  have htri2 := norm_add_le
    (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ Finset.Ico 1 (N + 1),
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((if n + m i₁ ≤ U then (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₁) else 0 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))))
    (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) *
      ∑ ξ ∈ Finset.Ico 1 (N + 1),
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((if U < n + m i₁ then
              (W.totient : ℝ) / (W : ℝ) *
                ∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
                  (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)
            else 0) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))))
  calc
    _ ≤ _ := htri1
    _ ≤ _ := add_le_add htri2 le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := add_lt_add (add_lt_add hsmallN h1N) h2N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
