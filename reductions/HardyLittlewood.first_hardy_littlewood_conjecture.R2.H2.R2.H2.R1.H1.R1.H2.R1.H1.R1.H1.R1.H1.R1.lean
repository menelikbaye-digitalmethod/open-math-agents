import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1: Zero-Frequency & Balanced Parseval Correction

This reduction factors the zero-frequency Parseval correction and balanced `-1` linear term
from `R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1` as:
`(1 + (∑ n ∈ S, fIa n) / (N + 1)) * ((W / N) * (∑ n ∈ S, f₂ n))`.

It splits the goal into:
- `H1`: PNT in arithmetic progressions zero-frequency vanishing for the balanced von Mangoldt sum.
- `H2`: Uniform `O(N)` bound on the Type Ia Möbius-log average over `n ∈ S`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- PNT in arithmetic progressions zero-frequency vanishing for the balanced von Mangoldt sum. -/
def H1 : Prop :=
  ∀ (W c : ℕ), 0 < W → ∀ (r : ZMod W), IsUnit (r + (c : ZMod W)) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      |(W : ℝ) / (N : ℝ) *
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + c) - 1)| < ε

/-- Uniform `O(N)` bound on the Type Ia Möbius-log average over an arithmetic progression. -/
def H2 : Prop :=
  ∀ (W c : ℕ), 0 < W → ∀ (r : ZMod W), IsUnit (r + (c : ZMod W)) →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |(∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          ((if U < n + c then
            (W.totient : ℝ) / (W : ℝ) *
              ∑ d ∈ (n + c).divisors.filter (· ≤ U),
                (μ d : ℝ) * Real.log ((n + c) / d : ℕ)
          else 0) - 1)) / ((N + 1 : ℕ) : ℝ)| ≤ C

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro hH1 hH2 k m _ _ _ _ i₁ i₂ _ ε hε
  refine Filter.Eventually.of_forall fun s => ?_
  intro W r hr
  have hWpos : 0 < W := mul_pos two_pos (Finset.prod_pos fun q _ => q.2.1.pos)
  obtain ⟨C, hCpos, hCev⟩ := hH2 W (m i₁) hWpos r (hr i₁)
  have h1Cpos : (0 : ℝ) < 1 + C := by linarith
  have h1ev := hH1 W (m i₂) hWpos r (hr i₂) (ε / (1 + C)) (div_pos hε h1Cpos)
  filter_upwards [h1ev, hCev, Filter.eventually_gt_atTop 0] with N h1N hCN hNpos
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set fIa : ℕ → ℝ := fun n =>
    (if U < n + m i₁ then
      (W.totient : ℝ) / (W : ℝ) *
        ∑ d ∈ (n + m i₁).divisors.filter (· ≤ U),
          (μ d : ℝ) * Real.log ((n + m i₁) / d : ℕ)
    else 0) - 1
  set f₂ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1
  dsimp only at h1N hCN ⊢
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hN1ne : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have havg_bound : |1 + (∑ n ∈ S, fIa n) / ((N + 1 : ℕ) : ℝ)| ≤ 1 + C := by
    calc
      |1 + (∑ n ∈ S, fIa n) / ((N + 1 : ℕ) : ℝ)|
          ≤ |1| + |(∑ n ∈ S, fIa n) / ((N + 1 : ℕ) : ℝ)| := abs_add_le _ _
      _ = 1 + |(∑ n ∈ S, fIa n) / ((N + 1 : ℕ) : ℝ)| := by norm_num
      _ ≤ 1 + C := by linarith
  have hfactor :
      (W : ℝ) / (N : ℝ) * (∑ n ∈ S, f₂ n) +
        (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) * (∑ n ∈ S, fIa n) * (∑ n ∈ S, f₂ n) =
      (1 + (∑ n ∈ S, fIa n) / ((N + 1 : ℕ) : ℝ)) * ((W : ℝ) / (N : ℝ) * (∑ n ∈ S, f₂ n)) := by
    field_simp [hNne, hN1ne]
  rw [hfactor, abs_mul]
  calc
    |1 + (∑ n ∈ S, fIa n) / ((N + 1 : ℕ) : ℝ)| * |(W : ℝ) / (N : ℝ) * (∑ n ∈ S, f₂ n)|
        ≤ (1 + C) * |(W : ℝ) / (N : ℝ) * (∑ n ∈ S, f₂ n)| :=
          mul_le_mul_of_nonneg_right havg_bound (abs_nonneg _)
    _ < (1 + C) * (ε / (1 + C)) := mul_lt_mul_of_pos_left h1N h1Cpos
    _ = ε := mul_div_cancel₀ ε h1Cpos.ne'

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
