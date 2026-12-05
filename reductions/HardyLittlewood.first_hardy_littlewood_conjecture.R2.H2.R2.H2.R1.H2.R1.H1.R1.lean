import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H1.R1: Boundary vs Interior Frequency Split for Ternary Fourier Sum

This reduction splits the 2D discrete ternary Fourier sum over `(ξ₁, ξ₂) ∈ {0, …, N}²`
in `R2.H2.R2.H2.R1.H2.R1.H1` into:
- `H1`: **Boundary frequencies** (`ξ₁ = 0` or `ξ₂ = 0`), where one of the factors is the
  zero-frequency exponential sum `E(i, 0)` and the remaining sum is a 1D Parseval-type
  correlation.
- `H2`: **Strictly interior frequencies** (`1 ≤ ξ₁ ≤ N` and `1 ≤ ξ₂ ≤ N`).

Inside this file we prove unconditionally:
1. `sum_range_succ_sq_split`: exact 2D grid decomposition of `∑ ξ₁ ∈ range (N + 1), ∑ ξ₂ ∈ range (N + 1), T ξ₁ ξ₂`
   into the boundary (`ξ₁ = 0` or `ξ₂ = 0`) and interior (`1 ≤ ξ₁, ξ₂ ≤ N`) sums.
2. `main : H1 → H2 → R2.H2.R2.H2.R1.H2.R1.H1` via the triangle inequality (`ε / 2 + ε / 2 = ε`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- Boundary frequency (`ξ₁ = 0` or `ξ₂ = 0`) cancellation for the 2D discrete ternary
Fourier sum of balanced `W`-tricked von Mangoldt triple correlations. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        (∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) +
         ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁))‖ < ε

/-- Strictly interior frequency (`1 ≤ ξ₁, ξ₂ ≤ N`) cancellation for the 2D discrete ternary
Fourier sum of balanced `W`-tricked von Mangoldt triple correlations. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
        ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
          (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1 : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε

/- ### Part 1: Exact 2D grid decomposition -/

lemma sum_range_succ_sq_split {α : Type*} [AddCommMonoid α] (N : ℕ) (T : ℕ → ℕ → α) :
    ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1), T ξ₁ ξ₂ =
      (∑ ξ₂ ∈ Finset.range (N + 1), T 0 ξ₂ + ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), T ξ₁ 0) +
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1), T ξ₁ ξ₂ := by
  have hset : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnotmem : (0 : ℕ) ∉ Finset.Ico 1 (N + 1) := by simp
  have hrange : ∀ f : ℕ → α,
      ∑ x ∈ Finset.range (N + 1), f x = f 0 + ∑ x ∈ Finset.Ico 1 (N + 1), f x := by
    intro f
    rw [hset, Finset.sum_insert hnotmem]
  rw [hrange (fun ξ₁ => ∑ ξ₂ ∈ Finset.range (N + 1), T ξ₁ ξ₂)]
  have hinner :
      ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1), T ξ₁ ξ₂ =
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), (T ξ₁ 0 + ∑ ξ₂ ∈ Finset.Ico 1 (N + 1), T ξ₁ ξ₂) := by
    apply Finset.sum_congr rfl
    intro ξ₁ _
    exact hrange (T ξ₁)
  rw [hinner, Finset.sum_add_distrib, ← add_assoc]

/- ### Part 2: Main reduction theorem -/

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 (ε / 2) (half_pos hε)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 (ε / 2) (half_pos hε)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N hN1 hN2
  set E : Fin (k + 2) → ℕ → ℂ := fun i ξ =>
    ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
      (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i) - 1 : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
  have hcast : ∀ ξ₁ ξ₂ : ℕ,
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₃) - 1 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ₁ : ℂ) + (ξ₂ : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) =
      E i₃ (ξ₁ + ξ₂) := by
    intro ξ₁ ξ₂
    simp only [E, Nat.cast_add]
  simp_rw [hcast]
  have hsplit := sum_range_succ_sq_split N
    (fun ξ₁ ξ₂ => E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂)))
  simp only [zero_add, add_zero] at hsplit
  change ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
    ∑ ξ₁ ∈ Finset.range (N + 1), ∑ ξ₂ ∈ Finset.range (N + 1),
      E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ < ε
  rw [hsplit, mul_add]
  calc
    ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        (∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) +
         ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁)) +
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
          E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖
      ≤ ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
          (∑ ξ₂ ∈ Finset.range (N + 1), E i₁ 0 * E i₂ ξ₂ * starRingEnd ℂ (E i₃ ξ₂) +
           ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), E i₁ ξ₁ * E i₂ 0 * starRingEnd ℂ (E i₃ ξ₁))‖ +
        ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
          ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
            E i₁ ξ₁ * E i₂ ξ₂ * starRingEnd ℂ (E i₃ (ξ₁ + ξ₂))‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN1 hN2
    _ = ε := add_halves ε

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1
