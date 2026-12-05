import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1: Quartic Multi-Zero Origin vs. 2-Zero Edge Boundary Split

This reduction splits the 3D quartic (`|I| = 4`) multi-zero discrete Fourier boundary cancellation
(`R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2`, where at least 2 of the 3 coordinates of `ξ` are zero)
on each surviving residue class `r : ZMod W` into:
- `H1`: **Origin** (`ξ = 0`, all 3 coordinates zero), where the exponential phases vanish identically.
- `H2`: **2-Zero Edges** (`card = 2`), where exactly two coordinates are zero and one is strictly positive.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- 3D quartic (`|I| = 4`) discrete Fourier cancellation at the origin frequency `ξ = 0`
(where all 3 coordinates of `ξ` vanish and the exponential phases simplify to `1`)
for every surviving residue class `r : ZMod W`. -/
def H1 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (I : Finset (Fin (k + 2))), I.card = 4 →
    ∀ (i₀ : Fin (k + 2)), i₀ ∈ I →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 3)) *
        (∏ j : I.erase i₀,
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ)) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ))‖ < ε

/-- 3D quartic (`|I| = 4`) discrete Fourier cancellation on 2-zero edge boundary frequencies
(`((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2`) for every
surviving residue class `r : ZMod W`. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (I : Finset (Fin (k + 2))), I.card = 4 →
    ∀ (i₀ : Fin (k + 2)), i₀ ∈ I →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI4 i₀ hi₀ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 := hH1 m hzero heven hinj hlocal I hI4 i₀ hi₀ (ε / 2) hε2
  have h2 := hH2 m hzero heven hinj hlocal I hI4 i₀ hi₀ (ε / 2) hε2
  have hcard3 : (I.erase i₀).card = 3 := by
    rw [Finset.card_erase_of_mem hi₀, hI4]
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N hN1 hN2
  have h2_eq :
      ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => 2 ≤ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card)).filter
          (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2) =
      (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro ξ _
    omega
  have h0_eq :
      ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => 2 ≤ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card)).filter
          (fun ξ => ¬ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2) =
      {(fun _ : I.erase i₀ => (0 : Fin (N + 1)))} := by
    ext ξ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have huniv : (Finset.univ : Finset (I.erase i₀)).card = 3 := by simp [hcard3]
    have hle : ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card ≤ 3 := by
      calc
        ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card
            ≤ (Finset.univ : Finset (I.erase i₀)).card := Finset.card_filter_le _ _
        _ = 3 := huniv
    constructor
    · rintro ⟨hge2, hne2⟩
      have hcard_eq :
          ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card =
          (Finset.univ : Finset (I.erase i₀)).card := by
        rw [huniv]
        omega
      have hall : (Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard_eq.symm)
      funext j
      apply Fin.ext
      have hj : j ∈ (Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0) := by
        rw [hall]
        exact Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    · intro hξ
      subst hξ
      have hcard_zero :
          ((Finset.univ : Finset (I.erase i₀)).filter
            (fun j : I.erase i₀ => ((fun _ : I.erase i₀ => (0 : Fin (N + 1))) j).val = 0)).card = 3 := by
        simp [hcard3]
      omega
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
      (fun ξ => 2 ≤ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card))
    (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 2)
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
  rw [h2_eq, h0_eq, Finset.sum_singleton] at hsplit
  rw [hsplit, mul_add]
  have hN1' :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ((∏ j : I.erase i₀,
          ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * ((((0 : Fin (N + 1)).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
        starRingEnd ℂ
          (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
            (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((∑ _ : I.erase i₀, (((0 : Fin (N + 1)).val : ℂ))) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))))‖ < ε / 2 := by
    simp only [Fin.val_zero, Nat.cast_zero, zero_mul, zero_div, mul_zero,
      Complex.exp_zero, mul_one, Finset.sum_const_zero, hcard3, ← mul_assoc]
    exact hN1
  calc
    ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN2 hN1'
    _ = ε := add_halves ε

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
