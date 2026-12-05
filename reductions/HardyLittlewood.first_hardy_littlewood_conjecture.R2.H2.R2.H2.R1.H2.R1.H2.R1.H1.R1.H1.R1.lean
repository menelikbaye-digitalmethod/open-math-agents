import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1: Quartic Boundary Single-Zero vs. Multi-Zero Split

This reduction splits the 3D quartic (`|I| = 4`) discrete Fourier boundary cancellation
(`R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H1`) on each surviving residue class `r : ZMod W` by the
number of zero coordinates `((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card`:
- `H1`: **Single-Zero Face Boundary** (`card = 1`), where exactly one coordinate is zero and two
  coordinates are strictly positive.
- `H2`: **Multi-Zero Edge/Origin Boundary** (`2 ≤ card`), where at least two coordinates are zero.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology

/-- 3D quartic (`|I| = 4`) discrete Fourier cancellation on single-zero face boundary frequencies
(`((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 1`) for every
surviving residue class `r : ZMod W`. -/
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
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 1),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- 3D quartic (`|I| = 4`) discrete Fourier cancellation on multi-zero edge/origin boundary frequencies
(`2 ≤ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card`) for every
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
            (fun ξ => 2 ≤ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI4 i₀ hi₀ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 := hH1 m hzero heven hinj hlocal I hI4 i₀ hi₀ (ε / 2) hε2
  have h2 := hH2 m hzero heven hinj hlocal I hI4 i₀ hi₀ (ε / 2) hε2
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N hN1 hN2
  have h1_eq :
      ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => ∃ j : I.erase i₀, (ξ j).val = 0)).filter
          (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 1) =
      (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 1) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro ξ _
    constructor
    · exact fun h => h.2
    · intro hcard
      refine ⟨?_, hcard⟩
      have hne : ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  have h2_eq :
      ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => ∃ j : I.erase i₀, (ξ j).val = 0)).filter
          (fun ξ => ¬ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 1) =
      (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
          (fun ξ => 2 ≤ ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card) := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro ξ _
    constructor
    · rintro ⟨⟨j, hj⟩, hne1⟩
      have hpos : 0 < ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
      omega
    · intro hge2
      have hne : ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨j, hj⟩ := hne
      exact ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, by omega⟩
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
      (fun ξ => ∃ j : I.erase i₀, (ξ j).val = 0))
    (fun ξ => ((Finset.univ : Finset (I.erase i₀)).filter (fun j => (ξ j).val = 0)).card = 1)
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
  rw [h1_eq, h2_eq] at hsplit
  rw [hsplit, mul_add]
  calc
    ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hN1 hN2
    _ = ε := add_halves ε

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
