import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1: Inner vs. Outer Major-Arc Split for Vaughan Type II

This reduction partitions the major-arc set `M := (Finset.Ico 1 (N + 1)).filter isMajor`
(`Q = ⌊N^(1/8)⌋ + 1`) for the Vaughan Type II `L²` cancellation problem
`R2.H2.R2.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1` using the Siegel-Walfisz threshold
`Q₀ := (⌊log (N + 2)⌋ + 1)²`:
- `H1`: Inner (tiny) major arcs `M.filter isTinyMajor` (`q ≤ (log N)²`, Siegel-Walfisz regime).
- `H2`: Outer major arcs `M.filter (fun ξ => ¬ isTinyMajor ξ)`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Classical Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Inner (tiny) major-arc (`Q₀ = (⌊log (N + 2)⌋ + 1)²`) `L²` cancellation for the Vaughan Type II
exponential sum with cutoff `U = ⌊N^(1/4)⌋ + 1`, beating `log (N + 2)`. -/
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
      let Q₀ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2
      let isTinyMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q₀, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((N + 1 : ℕ) : ℝ)
      let M := (Finset.Ico 1 (N + 1)).filter isMajor
      ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        (∑ ξ ∈ M.filter isTinyMajor,
          ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((-((W.totient : ℝ) / (W : ℝ)) *
              (if n + m i₁ ≤ U then 0 else
                ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
                  (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))‖ ^ 2) *
        Real.log ((N + 2 : ℕ) : ℝ) < ε

/-- Outer major-arc (`M \ isTinyMajor`) `L²` cancellation for the Vaughan Type II
exponential sum with cutoff `U = ⌊N^(1/4)⌋ + 1`, beating `log (N + 2)`. -/
def H2 : Prop :=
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
      let Q₀ := (Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2
      let isTinyMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q₀, ∃ a ∈ Finset.range (q + 1),
          Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q₀ : ℝ) / ((N + 1 : ℕ) : ℝ)
      let M := (Finset.Ico 1 (N + 1)).filter isMajor
      ((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ))) *
        (∑ ξ ∈ M.filter (fun ξ => ¬ isTinyMajor ξ),
          ‖∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            ((-((W.totient : ℝ) / (W : ℝ)) *
              (if n + m i₁ ≤ U then 0 else
                ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
                  (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))‖ ^ 2) *
        Real.log ((N + 2 : ℕ) : ℝ) < ε

theorem main :
    H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ (ε / 2) (half_pos hε)
  have hsplit : ∀ (c L : ℝ) (M : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℝ),
      c * (∑ ξ ∈ M.filter p, f ξ) * L < ε / 2 →
      c * (∑ ξ ∈ M.filter (fun ξ => ¬ p ξ), f ξ) * L < ε / 2 →
      c * (∑ ξ ∈ M, f ξ) * L < ε := by
    intro c L M p _ f hf1 hf2
    rw [← Finset.sum_filter_add_sum_filter_not M p f, mul_add, add_mul]
    linarith
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  dsimp only [W] at h1N h2N ⊢
  refine hsplit _ (Real.log ((N + 2 : ℕ) : ℝ)) _
    (fun ξ => ∃ q ∈ Finset.Icc 1 ((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2),
      ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
      |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤
        (((Nat.floor (Real.log ((N : ℝ) + 2)) + 1) ^ 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) _ ?_ ?_
  · convert h1N
  · convert h2N

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
