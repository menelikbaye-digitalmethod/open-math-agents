import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2

/-!
# Reduction R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1: Higher-Order Strictly Interior Major/Minor Arc Split

This reduction partitions the strictly interior higher-order (`|I| ≥ 5`, `(|I| - 1)`-dimensional)
frequency set `{ξ : (I.erase i₀) → Fin (N + 1) | ∀ j, 0 < (ξ j).val}` from
`R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R2.H2` using threshold `Q = ⌊N^(1/8)⌋ + 1` into:
- `H1`: **Higher-Order `(|I| - 1)`-D Major Arcs** (`∀ j, isMajor (ξ j).val`).
- `H2`: **Higher-Order `(|I| - 1)`-D Minor Arcs** (`∃ j, ¬ isMajor (ξ j).val`).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology Classical

/-- Higher-order (`|I| ≥ 5`) discrete Fourier cancellation on strictly interior major-arc
frequencies (`∀ j : I.erase i₀, isMajor (ξ j).val`) for every surviving residue class `r : ZMod W`. -/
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
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => ∀ j : I.erase i₀, 0 < (ξ j).val)).filter
            (fun ξ => ∀ j : I.erase i₀, isMajor (ξ j).val),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

/-- Higher-order (`|I| ≥ 5`) discrete Fourier cancellation on strictly interior minor-arc
frequencies (`∃ j : I.erase i₀, ¬ isMajor (ξ j).val`) for every surviving residue class `r : ZMod W`. -/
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
      let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
      let isMajor : ℕ → Prop := fun ξ =>
        ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
          |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ ((Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
            (fun ξ => ∀ j : I.erase i₀, 0 < (ξ j).val)).filter
            (fun ξ => ∃ j : I.erase i₀, ¬ isMajor (ξ j).val),
          (∏ j : I.erase i₀,
            ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
          starRingEnd ℂ
            (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
              (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I *
                  ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))‖ < ε

theorem main : H1 → H2 → OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal I hI5 i₀ hi₀ ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have h1 := hH1 m hzero heven hinj hlocal I hI5 i₀ hi₀ (ε / 2) hε2
  have h2 := hH2 m hzero heven hinj hlocal I hI5 i₀ hi₀ (ε / 2) hε2
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N hN1 hN2
  let Q := Nat.sqrt (Nat.sqrt (Nat.sqrt N)) + 1
  let isMajor : ℕ → Prop := fun ξ =>
    ∃ q ∈ Finset.Icc 1 Q, ∃ a ∈ Finset.range (q + 1), Nat.Coprime a q ∧
      |((ξ : ℝ) / ((N + 1 : ℕ) : ℝ)) - (a : ℝ) / (q : ℝ)| ≤ (Q : ℝ) / ((N + 1 : ℕ) : ℝ)
  let S : Finset ((I.erase i₀) → Fin (N + 1)) :=
    (Finset.univ : Finset ((I.erase i₀) → Fin (N + 1))).filter
      (fun ξ => ∀ j : I.erase i₀, 0 < (ξ j).val)
  let f : ((I.erase i₀) → Fin (N + 1)) → ℂ := fun ξ =>
    (∏ j : I.erase i₀,
      ∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m j.1) - 1 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((ξ j).val : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))) *
    starRingEnd ℂ
      (∑ n ∈ (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r),
        (((W.totient : ℝ) / (W : ℝ) * ArithmeticFunction.vonMangoldt (n + m i₀) - 1 : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ j : I.erase i₀, ((ξ j).val : ℂ)) * (n : ℂ) / ((N + 1 : ℕ) : ℂ))))
  have hnot_eq :
      S.filter (fun ξ => ¬ ∀ j : I.erase i₀, isMajor (ξ j).val) =
      S.filter (fun ξ => ∃ j : I.erase i₀, ¬ isMajor (ξ j).val) := by
    apply Finset.filter_congr
    intro ξ _
    simp only [not_forall]
  have hsplit : ∑ ξ ∈ S, f ξ =
      ∑ ξ ∈ S.filter (fun ξ => ∀ j : I.erase i₀, isMajor (ξ j).val), f ξ +
      ∑ ξ ∈ S.filter (fun ξ => ∃ j : I.erase i₀, ¬ isMajor (ξ j).val), f ξ := by
    rw [← hnot_eq]
    exact (Finset.sum_filter_add_sum_filter_not S (fun ξ => ∀ j : I.erase i₀, isMajor (ξ j).val) f).symm
  have h1' :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ S.filter (fun ξ => ∀ j : I.erase i₀, isMajor (ξ j).val), f ξ‖ < ε / 2 := by
    refine lt_of_eq_of_lt ?_ hN1
    apply congrArg norm
    apply congrArg (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) * ·)
    apply Finset.sum_congr
    · ext ξ; simp only [S, isMajor, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro ξ _; rfl
  have h2' :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) *
        ∑ ξ ∈ S.filter (fun ξ => ∃ j : I.erase i₀, ¬ isMajor (ξ j).val), f ξ‖ < ε / 2 := by
    refine lt_of_eq_of_lt ?_ hN2
    apply congrArg norm
    apply congrArg (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) * ·)
    apply Finset.sum_congr
    · ext ξ; simp only [S, isMajor, Q, Finset.mem_filter, Finset.mem_univ, true_and]
    · intro ξ _; rfl
  have hbound :
      ‖((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) * ∑ ξ ∈ S, f ξ‖ < ε := by
    rw [hsplit, mul_add]
    calc
      ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1' h2'
      _ = ε := add_halves ε
  refine lt_of_eq_of_lt ?_ hbound
  apply congrArg norm
  apply congrArg (((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (I.erase i₀).card)) * ·)
  apply Finset.sum_congr
  · ext ξ; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  · intro ξ _
    refine congrArg₂ (· * ·) ?_ ?_
    · apply Finset.prod_congr rfl
      intro j _
      apply Finset.sum_congr (by ext n; simp only [Finset.mem_filter])
      intro n _; rfl
    · apply congrArg (starRingEnd ℂ)
      apply Finset.sum_congr (by ext n; simp only [Finset.mem_filter])
      intro n _; rfl

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1
