import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1: Type Ib Moebius-von Mangoldt-Totient Singular-Series Tail Reduction

For each `b, d <= U` coprime to `W`, we replace the exact progression count
`((S.filter (fun n => U < n + m i1 ∧ b * d ∣ (n + m i1))).card : ℝ)` by its
asymptotic main term `(N : ℝ) / ((W * (b * d) : ℕ) : ℝ)`.

Canceling `N` in the main term splits `R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1` into:
- `H1`: Pure deterministic Type Ib Moebius-von Mangoldt-totient singular-series tail (no `n`-sum).
- `H2`: Elementary AP-count rounding remainder.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Pure deterministic Type Ib Moebius-von Mangoldt-totient singular-series tail. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      |((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) /
              ((b * d : ℕ) : ℝ)| < ε

/-- Elementary AP-count rounding remainder for Type Ib singular-series tail. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ : Fin (k + 2)), i₁ ≠ i₂ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ (Finset.Icc 1 U).filter (fun b => Nat.Coprime b W),
          ∑ d ∈ (Finset.Icc 1 U).filter (fun d => Nat.Coprime d W),
            (μ d : ℝ) * Λ b * (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
              (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
                (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 (ε / 2) (by positivity)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1, hs2 r hr, Filter.eventually_ge_atTop 1] with N h1N h2N hN1
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  dsimp only at h1N h2N ⊢
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsplit :
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) =
      (((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) / ((b * d : ℕ) : ℝ)) +
      (((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
            (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))) := by
    have hmain :
        ((W.totient : ℝ) / (W : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) / ((b * d : ℕ) : ℝ) =
        ((W.totient : ℝ) / (N : ℝ)) *
          ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
            (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
            ((N : ℝ) / ((W * (b * d) : ℕ) : ℝ)) := by
      have hNW : (W.totient : ℝ) / (W : ℝ) =
          ((W.totient : ℝ) / (N : ℝ)) * ((N : ℝ) / (W : ℝ)) := by
        rw [div_mul_div_cancel₀ hN0]
      rw [hNW, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      have hcast : ((W * (b * d) : ℕ) : ℝ) = (W : ℝ) * ((b * d : ℕ) : ℝ) := Nat.cast_mul W (b * d)
      rw [hcast, div_mul_eq_div_div]
      ring
    rw [hmain, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hsplit]
  calc
    |(((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) / ((b * d : ℕ) : ℝ)) +
      (((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
            (N : ℝ) / ((W * (b * d) : ℕ) : ℝ)))| ≤
      |((W.totient : ℝ) / (W : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) / ((b * d : ℕ) : ℝ)| +
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          (((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) -
            (N : ℝ) / ((W * (b * d) : ℕ) : ℝ))| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1N h2N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
