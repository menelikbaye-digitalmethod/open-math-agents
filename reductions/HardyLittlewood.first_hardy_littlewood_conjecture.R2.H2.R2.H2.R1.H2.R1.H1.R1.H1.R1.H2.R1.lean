import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1: Selberg Sieve Split for Pairwise Correlations

This reduction splits the unconditional `O(1)` pairwise correlation bound `parent.H2` into two
clean ingredients by expanding `(Λ_W(n + m i₁) - 1) * (Λ_W(n + m i₂) - 1)` and separating prime
pairs from prime-power and linear contributions:
- `H1`: Unconditional `O(1)` bound on the prime-power and linear contributions.
- `H2`: Selberg sieve upper bound on shifted prime pairs in residue classes:
  `(W / N) * (log (N + 2)) ^ 2 * #{n ∈ (0, N] : n ≡ r (mod W), n + m i₁ prime, n + m i₂ prime} ≤ C`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology

/-- Unconditional `O(1)` upper bound on the prime-power and linear contributions to the pairwise
balanced `W`-tricked von Mangoldt correlation on every surviving residue class `r : ZMod W`. -/
def H1 : Prop :=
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
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
           else ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁)) *
                ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂)))| +
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (-((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₁)) -
           ((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₂)) + 1)| ≤ C

/-- Selberg sieve upper bound for shifted prime pairs in arithmetic progressions modulo `W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
        (((Finset.Ioc 0 N).filter (fun n : ℕ =>
          (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) ≤ C

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ h12
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ h12
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ h12
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  have hWpos : 0 < W :=
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2.wheel_pos s
  obtain ⟨C₁, hC₁, hN₁⟩ := hs1 r hr
  obtain ⟨C₂, hC₂, hN₂⟩ := hs2 r hr
  refine ⟨C₁ + 4 * C₂, by positivity, ?_⟩
  filter_upwards [hN₁, hN₂, eventually_ge_atTop (max (m i₁) (m i₂)), eventually_gt_atTop 0] with
    N h1N h2N hNmax hN0
  set A : Finset ℕ := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set cW : ℝ := (W.totient : ℝ) / (W : ℝ)
  have hcW0 : 0 ≤ cW := by positivity
  have hcW1 : cW ≤ 1 := by
    dsimp only [cW]
    exact (div_le_one (by exact_mod_cast hWpos)).mpr (by exact_mod_cast Nat.totient_le W)
  have hWN0 : 0 ≤ (W : ℝ) / (N : ℝ) := by positivity
  set S_pr : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
        (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
      else 0)
  set S_pp : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (if (n + m i₁).Prime ∧ (n + m i₂).Prime then (0 : ℝ)
      else (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂)))
  set S_lin : ℝ :=
    (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
      (-(cW * vonMangoldt (n + m i₁)) - (cW * vonMangoldt (n + m i₂)) + 1)
  have hsplit :
      (W : ℝ) / (N : ℝ) * ∑ n ∈ A,
        (cW * vonMangoldt (n + m i₁) - 1) * (cW * vonMangoldt (n + m i₂) - 1) =
      S_pr + S_pp + S_lin := by
    dsimp only [S_pr, S_pp, S_lin]
    rw [← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    split_ifs <;> ring
  have hSpr0 : 0 ≤ S_pr := by
    dsimp only [S_pr]
    apply mul_nonneg hWN0
    apply Finset.sum_nonneg
    intro n _
    split_ifs
    · exact mul_nonneg (mul_nonneg hcW0 vonMangoldt_nonneg) (mul_nonneg hcW0 vonMangoldt_nonneg)
    · exact le_rfl
  have hlog_bd : ∀ (n c : ℕ), n ∈ A → c ≤ N →
      cW * vonMangoldt (n + c) ≤ 2 * Real.log ((N : ℝ) + 2) := by
    intro n c hn hc
    have hn_mem : n ∈ Finset.Ioc 0 N := (Finset.mem_filter.mp hn).1
    have hn0 : 0 < n := (Finset.mem_Ioc.mp hn_mem).1
    have hnN : n ≤ N := (Finset.mem_Ioc.mp hn_mem).2
    have hpos : (0 : ℝ) < ((n + c : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + c)
    have hle_sq : ((n + c : ℕ) : ℝ) ≤ ((N : ℝ) + 2) ^ 2 := by
      have h1 : (n + c : ℕ) ≤ 2 * N := by omega
      have h2 : ((n + c : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast h1
      nlinarith
    have hlog_le : Real.log ((n + c : ℕ) : ℝ) ≤ 2 * Real.log ((N : ℝ) + 2) := by
      calc
        Real.log ((n + c : ℕ) : ℝ)
            ≤ Real.log (((N : ℝ) + 2) ^ 2) := Real.log_le_log hpos hle_sq
        _ = 2 * Real.log ((N : ℝ) + 2) := by rw [Real.log_pow]; norm_num
    have hL_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    calc
      cW * vonMangoldt (n + c)
          ≤ 1 * vonMangoldt (n + c) := mul_le_mul_of_nonneg_right hcW1 vonMangoldt_nonneg
      _ = vonMangoldt (n + c) := one_mul _
      _ ≤ Real.log ((n + c : ℕ) : ℝ) := vonMangoldt_le_log
      _ ≤ 2 * Real.log ((N : ℝ) + 2) := hlog_le
  have hSpr_le : S_pr ≤ 4 * C₂ := by
    dsimp only [S_pr]
    have hL_nn : 0 ≤ Real.log ((N : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hsum_le :
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
          else 0) ≤
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            4 * (Real.log ((N : ℝ) + 2)) ^ 2
          else 0) := by
      apply Finset.sum_le_sum
      intro n hn
      split_ifs
      · have h1b := hlog_bd n (m i₁) hn (le_trans (le_max_left _ _) hNmax)
        have h2b := hlog_bd n (m i₂) hn (le_trans (le_max_right _ _) hNmax)
        have hnn1 : 0 ≤ cW * vonMangoldt (n + m i₁) := mul_nonneg hcW0 vonMangoldt_nonneg
        have hnn2 : 0 ≤ cW * vonMangoldt (n + m i₂) := mul_nonneg hcW0 vonMangoldt_nonneg
        calc
          (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
              ≤ (2 * Real.log ((N : ℝ) + 2)) * (2 * Real.log ((N : ℝ) + 2)) :=
            mul_le_mul h1b h2b hnn2 (by positivity)
          _ = 4 * (Real.log ((N : ℝ) + 2)) ^ 2 := by ring
      · exact le_rfl
    have hsum_eq :
        ∑ n ∈ A,
          (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
            4 * (Real.log ((N : ℝ) + 2)) ^ 2
          else 0) =
        4 * (Real.log ((N : ℝ) + 2)) ^ 2 *
          (((Finset.Ioc 0 N).filter (fun n : ℕ =>
            (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      dsimp only [A]
      rw [Finset.filter_filter]
    calc
      (W : ℝ) / (N : ℝ) *
          ∑ n ∈ A,
            (if (n + m i₁).Prime ∧ (n + m i₂).Prime then
              (cW * vonMangoldt (n + m i₁)) * (cW * vonMangoldt (n + m i₂))
            else 0)
          ≤ (W : ℝ) / (N : ℝ) *
              (4 * (Real.log ((N : ℝ) + 2)) ^ 2 *
                (((Finset.Ioc 0 N).filter (fun n : ℕ =>
                  (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)) := by
            rw [← hsum_eq]
            exact mul_le_mul_of_nonneg_left hsum_le hWN0
      _ = 4 * ((W : ℝ) / (N : ℝ) * (Real.log ((N : ℝ) + 2)) ^ 2 *
            (((Finset.Ioc 0 N).filter (fun n : ℕ =>
              (n : ZMod W) = r ∧ (n + m i₁).Prime ∧ (n + m i₂).Prime)).card : ℝ)) := by ring
      _ ≤ 4 * C₂ := by linarith
  have htri : |S_pr + S_pp + S_lin| ≤ |S_pr| + |S_pp| + |S_lin| := by
    linarith [abs_add_le (S_pr + S_pp) S_lin, abs_add_le S_pr S_pp]
  rw [hsplit]
  rw [abs_of_nonneg hSpr0] at htri
  linarith

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
