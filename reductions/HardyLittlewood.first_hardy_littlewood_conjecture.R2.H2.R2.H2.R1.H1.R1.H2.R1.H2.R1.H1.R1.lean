import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1: Major-Arc Cauchy-Schwarz for Vaughan Type II

This reduction applies Cauchy-Schwarz on the major arcs `M := (Finset.Ico 1 (N + 1)).filter isMajor`
(`Q = ⌊N^(1/8)⌋ + 1`) to the Vaughan Type II major-arc correlation sum
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1`, splitting it into:
- `H1`: Major-arc `L²` cancellation of the Vaughan Type II exponential sum, beating `log (N + 2)`.
- `H2`: Major-arc `L²` bound `O(log (N + 2))` for the W-tricked von Mangoldt remainder exponential
  sum (true unconditionally by Parseval and Brun-Titchmarsh).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Major-arc (`Q = ⌊N^(1/8)⌋ + 1`) `L²` cancellation for the Vaughan Type II exponential sum
with cutoff `U = ⌊N^(1/4)⌋ + 1`, beating `log (N + 2)`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ : Fin (k + 2)),
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        (∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor,
          ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((-((W.totient : ℝ) / (W : ℝ)) *
              (if n + m i₁ ≤ U then 0 else
                ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
                  (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))‖ ^ 2) *
        Real.log ((N + 2 : ℕ) : ℝ) < ε

/-- Major-arc (`Q = ⌊N^(1/8)⌋ + 1`) `L²` bound `O(log (N + 2))` for the W-tricked
von Mangoldt remainder exponential sum. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₂ : Fin (k + 2)),
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        (∑ ξ ∈ (Finset.Ico 1 (N + 1)).filter isMajor,
          ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))‖ ^ 2)
        ≤ C * Real.log ((N + 2 : ℕ) : ℝ)

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ _hne ε hε
  obtain ⟨C, hCpos, h2⟩ := hH2 m hzero heven hinj hlocal i₂
  have h1 := hH1 m hzero heven hinj hlocal i₁ (ε ^ 2 / C) (div_pos (sq_pos_of_pos hε) hCpos)
  have hCS_main : ∀ (cC : ℂ) (M : Finset ℕ) (T E : ℕ → ℂ) (L : ℝ),
      ‖cC‖ * (∑ ξ ∈ M, ‖T ξ‖ ^ 2) * L < ε ^ 2 / C →
      ‖cC‖ * (∑ ξ ∈ M, ‖E ξ‖ ^ 2) ≤ C * L →
      ‖cC * ∑ ξ ∈ M, T ξ * starRingEnd ℂ (E ξ)‖ < ε := by
    intro cC M T E L hT hE
    have hS_le : ‖cC * ∑ ξ ∈ M, T ξ * starRingEnd ℂ (E ξ)‖ ≤
        ‖cC‖ * ∑ ξ ∈ M, ‖T ξ‖ * ‖E ξ‖ := by
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (norm_sum_le M _).trans_eq ?_
      refine Finset.sum_congr rfl fun ξ _ => ?_
      rw [norm_mul, Complex.norm_conj]
    have hCS : (∑ ξ ∈ M, ‖T ξ‖ * ‖E ξ‖) ^ 2 ≤
        (∑ ξ ∈ M, ‖T ξ‖ ^ 2) * (∑ ξ ∈ M, ‖E ξ‖ ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq M (fun ξ => ‖T ξ‖) (fun ξ => ‖E ξ‖)
    have hA_nonneg : 0 ≤ ‖cC‖ * ∑ ξ ∈ M, ‖T ξ‖ ^ 2 :=
      mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun ξ _ => sq_nonneg _)
    have hS_sq : ‖cC * ∑ ξ ∈ M, T ξ * starRingEnd ℂ (E ξ)‖ ^ 2 < ε ^ 2 := by
      calc ‖cC * ∑ ξ ∈ M, T ξ * starRingEnd ℂ (E ξ)‖ ^ 2
          ≤ (‖cC‖ * ∑ ξ ∈ M, ‖T ξ‖ * ‖E ξ‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hS_le 2
        _ = ‖cC‖ ^ 2 * (∑ ξ ∈ M, ‖T ξ‖ * ‖E ξ‖) ^ 2 := mul_pow _ _ _
        _ ≤ ‖cC‖ ^ 2 * ((∑ ξ ∈ M, ‖T ξ‖ ^ 2) * (∑ ξ ∈ M, ‖E ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
        _ = (‖cC‖ * ∑ ξ ∈ M, ‖T ξ‖ ^ 2) * (‖cC‖ * ∑ ξ ∈ M, ‖E ξ‖ ^ 2) := by ring
        _ ≤ (‖cC‖ * ∑ ξ ∈ M, ‖T ξ‖ ^ 2) * (C * L) :=
            mul_le_mul_of_nonneg_left hE hA_nonneg
        _ = (‖cC‖ * (∑ ξ ∈ M, ‖T ξ‖ ^ 2) * L) * C := by ring
        _ < (ε ^ 2 / C) * C := mul_lt_mul_of_pos_right hT hCpos
        _ = ε ^ 2 := div_mul_cancel₀ _ hCpos.ne'
    nlinarith [norm_nonneg (cC * ∑ ξ ∈ M, T ξ * starRingEnd ℂ (E ξ))]
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  have hnorm : ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ)))‖ =
      (W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ)) := by
    rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast, Complex.norm_natCast]
  refine hCS_main _ _ _ _ (Real.log ((N + 2 : ℕ) : ℝ)) ?_ ?_
  · rw [hnorm]; exact h1N
  · rw [hnorm]; exact h2N

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
