import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
# Reduction R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1: Type Ib Bombieri-Vinogradov / Singular-Series Tail Split

For each `b, d <= U` coprime to `W`, we split the inner weight `(phi(W) / W) * Lambda(n + m i2) - 1`
into its zero-mean PNT-in-AP discrepancy over moduli `W * (b * d)`:
  `((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))`
plus the deterministic singular-series correction:
  `(((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1)`.

Summing over `n` via `Finset.sum_const` splits `R2.H2.R2.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2` cleanly into:
- `H1`: Pure deterministic Type Ib Moebius-von Mangoldt-totient singular-series tail.
- `H2`: Pure zero-mean Type Ib PNT-in-AP discrepancy over moduli `W * (b * d)`.
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/-- Pure deterministic Type Ib Moebius-von Mangoldt-totient singular-series tail. -/
def H1 : Prop :=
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
              ((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| < ε

/-- Pure zero-mean Type Ib PNT-in-AP discrepancy over moduli `W * (b * d)`. -/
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
            (μ d : ℝ) * Λ b *
              ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
                ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
                  ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro hH1 hH2 k m hzero heven hinj hlocal i₁ i₂ hne ε hε
  have h1 := hH1 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  have h2 := hH2 m hzero heven hinj hlocal i₁ i₂ hne (ε / 2) (by positivity)
  filter_upwards [h1, h2] with s hs1 hs2
  intro W r hr
  filter_upwards [hs1 r hr, hs2 r hr] with N h1N h2N
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  set D := (Finset.Icc 1 U).filter (fun x => Nat.Coprime x W)
  dsimp only at h1N h2N ⊢
  have hsplit :
      ((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1) =
      (((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
              ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))) +
      (((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)) := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    have hinner :
        ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1) =
        (∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
          ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
            ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))) +
        (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ) := by
      have hterm :
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1) =
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            (((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
              ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ)) +
              (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1)) := by
        apply Finset.sum_congr rfl
        intro n _
        ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      ring
    rw [hinner]
    ring
  rw [hsplit]
  calc
    |(((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
              ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))) +
      (((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ))| ≤
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          ∑ n ∈ S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁)),
            ((W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) -
              ((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ))| +
      |((W.totient : ℝ) / (N : ℝ)) *
        ∑ b ∈ D, ∑ d ∈ D, (μ d : ℝ) * Λ b *
          (((b * d : ℕ) : ℝ) / ((b * d).totient : ℝ) - 1) *
          ((S.filter (fun n => U < n + m i₁ ∧ b * d ∣ (n + m i₁))).card : ℝ)| :=
      abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2N h1N
    _ = ε := by ring

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
