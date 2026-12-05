import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1: Discrete Parseval Reduction of the Ternary Boundary Sum

This reduction resolves the boundary frequency (`ξ₁ = 0` or `ξ₂ = 0`) sum of the 2D discrete
ternary Fourier expansion in `R2.H2.R2.H2.R1.H2.R1.H1.R1.H1` into two clean ingredients:
- `H1`: **Zero-frequency vanishing** (PNT in arithmetic progressions): for every `W > 0`,
  `r : ZMod W`, and `c : ℕ` with `IsUnit (r + c)`, the normalized balanced sum
  `(1 / N) * ∑_{1 ≤ n ≤ N, n ≡ r (mod W)} ((W.totient / W) * Λ(n + c) - 1)` tends to `0`.
- `H2`: **Unconditional `O(1)` upper bound on pairwise correlations** (Selberg/Brun sieve):
  for every valid `m` and `i₁ ≠ i₂`, eventually in `s`, for every surviving `r : ZMod W`,
  the normalized pairwise correlation `|(W / N) * ∑_{n ≡ r (mod W)} f_{i₁}(n) * f_{i₂}(n)|`
  is eventually bounded by a constant `C > 0`.

Inside this file we apply `discrete_parseval` to evaluate the two 1D boundary sums in terms of
pairwise correlations and the zero-frequency sums `E i 0`, showing `H1 → H2 → parent.H1`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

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

/-- Unconditional `O(1)` upper bound (Selberg/Brun sieve) on pairwise balanced `W`-tricked
von Mangoldt correlations on every surviving residue class `r : ZMod W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁) - 1) *
          ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂) - 1)| ≤ C

/- ### Part 1: Parseval evaluation of the 1D boundary sums -/

lemma sum_Ico_eq_sum_range_sub_zero {α : Type*} [AddCommGroup α] (N : ℕ) (g : ℕ → α) :
    ∑ ξ ∈ Finset.Ico 1 (N + 1), g ξ = (∑ ξ ∈ Finset.range (N + 1), g ξ) - g 0 := by
  have hset : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hset, Finset.sum_insert (by simp)]
  abel

lemma parseval_sum_eq (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Ioc 0 N) (f g : ℕ → ℝ) :
    ∑ ξ ∈ Finset.range (N + 1),
      (∑ n ∈ A, (f n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      starRingEnd ℂ
        (∑ n ∈ A, (g n : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
    ((N + 1 : ℕ) : ℂ) * ((∑ n ∈ A, f n * g n : ℝ) : ℂ) := by
  have hM0 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hpars := OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1.discrete_parseval
    N A hA f g
  rw [hpars, ← mul_assoc, mul_one_div_cancel hM0, one_mul]

/- ### Part 2: Main reduction theorem -/

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
  have h23_bd := hH2 m hzero heven hinj hlocal i₂ i₃ h23
  have h13_bd := hH2 m hzero heven hinj hlocal i₁ i₃ h13
  filter_upwards [h23_bd, h13_bd] with s hs23 hs13
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  obtain ⟨C₂₃, hC₂₃, hN23⟩ := hs23 r hr
  obtain ⟨C₁₃, hC₁₃, hN13⟩ := hs13 r hr
  have ht1 := hH1 W hWpos r (m i₁) (hr i₁)
  have ht2 := hH1 W hWpos r (m i₂) (hr i₂)
  have ht3 := hH1 W hWpos r (m i₃) (hr i₃)
  have h1_small : ∀ᶠ N : ℕ in atTop,
      |(1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1)| < ε / (3 * C₂₃) := by
    have h := Metric.tendsto_nhds.mp ht1 (ε / (3 * C₂₃)) (by positivity)
    filter_upwards [h] with N hN
    simpa [Real.dist_eq] using hN
  have h2_small : ∀ᶠ N : ℕ in atTop,
      |(1 / (N : ℝ)) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1)| < ε / (3 * C₁₃) := by
    have h := Metric.tendsto_nhds.mp ht2 (ε / (3 * C₁₃)) (by positivity)
    filter_upwards [h] with N hN
    simpa [Real.dist_eq] using hN
  have hcubic :
      Tendsto (fun N : ℕ =>
        (W : ℝ) *
          ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1)) *
          ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1)) *
          ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1)))
        atTop (𝓝 0) := by
    simpa using (((ht2.const_mul (W : ℝ)).mul ht1).mul ht3)
  have h3_small : ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₂) - 1)) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₁) - 1)) *
        ((1 / (N : ℝ)) * ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i₃) - 1))| < ε / 3 := by
    have h := Metric.tendsto_nhds.mp hcubic (ε / 3) (by positivity)
    filter_upwards [h] with N hN
    simpa [Real.dist_eq] using hN
  filter_upwards [eventually_gt_atTop 0, hN23, hN13, h1_small, h2_small, h3_small] with
    N hN0 h23N h13N h1N h2N h3N
  set A : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set f : Fin (k + 2) → ℕ → ℝ := fun i n =>
    (W.totient : ℝ) / (W : ℝ) * vonMangoldt (n + m i) - 1
  set E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
    ∑ n ∈ A, (f i n : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  set S₁ : ℝ := ∑ n ∈ A, f i₁ n
  set S₂ : ℝ := ∑ n ∈ A, f i₂ n
  set S₃ : ℝ := ∑ n ∈ A, f i₃ n
  set P₂₃ : ℝ := ∑ n ∈ A, f i₂ n * f i₃ n
  set P₁₃ : ℝ := ∑ n ∈ A, f i₁ n * f i₃ n
  have hE0 : ∀ i : Fin (k + 2), E i 0 = ((∑ n ∈ A, f i n : ℝ) : ℂ) := by
    intro i
    simp [E]
  have hE0_1 : E i₁ 0 = (S₁ : ℂ) := hE0 i₁
  have hE0_2 : E i₂ 0 = (S₂ : ℂ) := hE0 i₂
  have hE0_3 : E i₃ 0 = (S₃ : ℂ) := hE0 i₃
  have hsum1 :
      ∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) =
        (S₁ : ℂ) * (((N + 1 : ℕ) : ℂ) * (P₂₃ : ℂ)) := by
    have hfactor :
        ∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) =
          E i₁ 0 * ∑ ξ₂ ∈ Finset.range (N + 1), E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ₂ _
      ring
    rw [hfactor, hE0_1, parseval_sum_eq N A (Finset.filter_subset _ _) (f i₂) (f i₃)]
  have hsum2 :
      ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁) =
        (S₂ : ℂ) * (((N + 1 : ℕ) : ℂ) * (P₁₃ : ℂ) - (S₁ : ℂ) * (S₃ : ℂ)) := by
    have hfactor :
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁) =
          E i₂ 0 * ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * starRingEnd ℂ (E i₃ ξ₁) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ξ₁ _
      ring
    rw [hfactor, hE0_2, sum_Ico_eq_sum_range_sub_zero N (fun ξ₁ => E i₁ ξ₁ * starRingEnd ℂ (E i₃ ξ₁)),
      parseval_sum_eq N A (Finset.filter_subset _ _) (f i₁) (f i₃), hE0_1, hE0_3,
      Complex.conj_ofReal]
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  have hN1c : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  set q : ℝ := (N : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    dsimp only [q]
    exact (div_le_one (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))).mpr
      (by exact_mod_cast Nat.le_succ N)
  have hq2_0 : 0 ≤ q ^ 2 := by positivity
  have hq2_1 : q ^ 2 ≤ 1 := by nlinarith
  set T₁ : ℝ := q * ((1 / (N : ℝ)) * S₁) * ((W : ℝ) / (N : ℝ) * P₂₃)
  set T₂ : ℝ := q * ((1 / (N : ℝ)) * S₂) * ((W : ℝ) / (N : ℝ) * P₁₃)
  set T₃ : ℝ := q ^ 2 * ((W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃))
  have hdecomp :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        (∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) +
         ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁)) =
      ((T₁ + T₂ - T₃ : ℝ) : ℂ) := by
    rw [hsum1, hsum2]
    dsimp only [T₁, T₂, T₃, q]
    push_cast
    field_simp [hNc, hN1c]
    ring
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
    (∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) +
     ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁))‖ < ε
  rw [hdecomp, Complex.norm_real, Real.norm_eq_abs]
  have hT1 : |T₁| < ε / 3 := by
    dsimp only [T₁]
    rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    calc
      q * |(1 / (N : ℝ)) * S₁| * |(W : ℝ) / (N : ℝ) * P₂₃|
          ≤ 1 * |(1 / (N : ℝ)) * S₁| * C₂₃ := by
            have hleft : q * |(1 / (N : ℝ)) * S₁| ≤ 1 * |(1 / (N : ℝ)) * S₁| :=
              mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
            exact mul_le_mul hleft h23N (abs_nonneg _) (by positivity)
      _ = |(1 / (N : ℝ)) * S₁| * C₂₃ := by ring
      _ < (ε / (3 * C₂₃)) * C₂₃ := mul_lt_mul_of_pos_right h1N hC₂₃
      _ = ε / 3 := by field_simp [hC₂₃.ne']
  have hT2 : |T₂| < ε / 3 := by
    dsimp only [T₂]
    rw [abs_mul, abs_mul, abs_of_nonneg hq0]
    calc
      q * |(1 / (N : ℝ)) * S₂| * |(W : ℝ) / (N : ℝ) * P₁₃|
          ≤ 1 * |(1 / (N : ℝ)) * S₂| * C₁₃ := by
            have hleft : q * |(1 / (N : ℝ)) * S₂| ≤ 1 * |(1 / (N : ℝ)) * S₂| :=
              mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
            exact mul_le_mul hleft h13N (abs_nonneg _) (by positivity)
      _ = |(1 / (N : ℝ)) * S₂| * C₁₃ := by ring
      _ < (ε / (3 * C₁₃)) * C₁₃ := mul_lt_mul_of_pos_right h2N hC₁₃
      _ = ε / 3 := by field_simp [hC₁₃.ne']
  have hT3 : |T₃| < ε / 3 := by
    dsimp only [T₃]
    rw [abs_mul, abs_of_nonneg hq2_0]
    calc
      q ^ 2 * |(W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃)|
          ≤ 1 * |(W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃)| :=
            mul_le_mul_of_nonneg_right hq2_1 (abs_nonneg _)
      _ = |(W : ℝ) * ((1 / (N : ℝ)) * S₂) * ((1 / (N : ℝ)) * S₁) * ((1 / (N : ℝ)) * S₃)| := one_mul _
      _ < ε / 3 := h3N
  have htri : |T₁ + T₂ - T₃| ≤ |T₁| + |T₂| + |T₃| := by
    linarith [abs_sub (T₁ + T₂) T₃, abs_add_le T₁ T₂]
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1
