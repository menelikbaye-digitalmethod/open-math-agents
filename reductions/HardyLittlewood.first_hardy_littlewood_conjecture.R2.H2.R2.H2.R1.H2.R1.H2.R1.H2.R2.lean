import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R2: Higher-Order Fourier Boundary vs. Strictly Interior Split

This reduction splits the higher-order (`|I| ≥ 5`, `(|I| - 1)`-dimensional) discrete Fourier
cancellation (`R2.H2.R2.H2.R1.H2.R1.H2.R1.H2`) on each surviving residue class `r : ZMod W` into:
- `H1`: **Higher-Order Boundary frequencies** (`∃ j : I.erase i₀, (ξ j).val = 0`), where at least
  one zero-frequency prime-number-theorem-in-AP factor pulls out.
- `H2`: **Higher-Order Strictly Interior frequencies** (`∀ j : I.erase i₀, 0 < (ξ j).val`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- Higher-order (`|I| ≥ 5`) discrete Fourier cancellation on boundary frequencies
(`∃ j : I.erase i₀, (ξ j).val = 0`) for every surviving residue class `r : ZMod W`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (I : Finset (Fin (k + 2))), 5 ≤ I.card →
    ∀ (i₀ : Fin (k + 2)), i₀ ∈ I →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => ∃ j : I.erase i₀, (ξ j).val = 0),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- Higher-order (`|I| ≥ 5`) discrete Fourier cancellation on strictly interior frequencies
(`∀ j : I.erase i₀, 0 < (ξ j).val`) for every surviving residue class `r : ZMod W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (I : Finset (Fin (k + 2))), 5 ≤ I.card →
    ∀ (i₀ : Fin (k + 2)), i₀ ∈ I →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => ∀ j : I.erase i₀, 0 < (ξ j).val),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI5 i₀ hi₀ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 := hH1 m hzero heven hinj hlocal I hI5 i₀ hi₀ (ε / 2) hε2
  have h2 := hH2 m hzero heven hinj hlocal I hI5 i₀ hi₀ (ε / 2) hε2
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N hN1 hN2
  have hnot_eq :
      (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => ¬ ∃ j : I.erase i₀, (ξ j).val = 0) =
      (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => ∀ j : I.erase i₀, 0 < (ξ j).val) := by
    apply Finset.filter_congr
    intro ξ _
    simp only [not_exists, Nat.pos_iff_ne_zero]
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1)))
    (fun ξ => ∃ j : I.erase i₀, (ξ j).val = 0)
    (fun ξ =>
      (∏ j : I.erase i₀,
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
      starRingEnd ℂ
        (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I *
              ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))))).symm
  rw [hnot_eq] at hsplit
  rw [hsplit, mul_add]
  calc
    ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN1 hN2
    _ = ε := add_halves ε

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
