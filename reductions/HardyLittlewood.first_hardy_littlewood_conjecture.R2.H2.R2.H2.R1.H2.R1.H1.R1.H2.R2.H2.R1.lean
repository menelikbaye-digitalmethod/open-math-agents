import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2

-- Credit: @Oceanswave

/-!
# Exact 2D discrete Fourier inversion for `HardyLittlewood...R2.H2` (Vaughan Type II ternary sum)

For any subset `S ⊆ Finset.Ioc 0 N` and real weights `f₁, f₂, f₃ : ℕ → ℝ`, the elements of `S`
are pairwise incongruent modulo `N + 1`. By discrete orthogonality of roots of unity on
`Finset.range (N + 1)` together with inclusion-exclusion for `ξ₁ = 0` and `ξ₂ = 0`, the strictly
interior 2D ternary exponential sum over `Finset.Ico 1 (N + 1) × Finset.Ico 1 (N + 1)` evaluates
in closed form to a purely real physical-space centered ternary covariance.

* `H1`: Exact 2D discrete Fourier inversion / orthogonality identity on `S ⊆ Finset.Ioc 0 N`.
* `H2`: Purely real physical-space centered Vaughan Type II ternary covariance cancellation
  (with all complex exponentials and Fourier frequencies `ξ₁, ξ₂` eliminated).
-/

namespace OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1

open HardyLittlewood Filter Finset ArithmeticFunction Complex
open scoped Topology ArithmeticFunction ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-- Exact 2D discrete Fourier inversion on `S ⊆ Finset.Ioc 0 N` for real-weighted exponential
sums, removing the `ξ₁ = 0` and `ξ₂ = 0` boundary terms by inclusion-exclusion. -/
def H1 : Prop :=
  ∀ (N : ℕ) (S : Finset ℕ), S ⊆ Finset.Ioc 0 N → ∀ (f₁ f₂ f₃ : ℕ → ℝ),
    let F : (ℕ → ℝ) → ℕ → ℂ := fun f ξ =>
      ∑ n ∈ S, (f n : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * ((ξ : ℂ) * (n : ℂ) / ((N + 1 : ℕ) : ℂ)))
    ∑ ξ₁ ∈ Finset.Ico 1 (N + 1), ∑ ξ₂ ∈ Finset.Ico 1 (N + 1),
      F f₁ ξ₁ * F f₂ ξ₂ * starRingEnd ℂ (F f₃ (ξ₁ + ξ₂)) =
    (((N + 1 : ℕ) : ℝ) ^ 2 * (∑ n ∈ S, f₁ n * f₂ n * f₃ n) -
      ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n * f₃ n) -
      ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₁ n * f₃ n) +
      (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₃ n) : ℝ)

/-- Purely real physical-space centered ternary covariance cancellation for the Vaughan Type II
bilinear weight paired with the two W-tricked von Mangoldt shifts. -/
def H2 : Prop :=
  ∀ {k : ℕ} (m : Fin (k + 2) → ℕ), m 0 = 0 → (∀ i ≠ 0, Even (m i)) →
    Function.Injective m →
    (∀ q : {q : ℕ // q.Prime ∧ 3 ≤ q}, ¬ Function.Surjective (fun i => (m i : ZMod q))) →
    ∀ (i₁ i₂ i₃ : Fin (k + 2)), i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ s : Finset {q : ℕ // q.Prime ∧ 3 ≤ q} in atTop,
    let W := 2 * ∏ q ∈ s, (q : ℕ)
    ∀ (r : ZMod W), (∀ i, IsUnit (r + (m i : ZMod W))) →
    ∀ᶠ N : ℕ in atTop,
      let U := Nat.sqrt (Nat.sqrt N) + 1
      let S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
      let f₁ : ℕ → ℝ := fun n => -((W.totient : ℝ) / (W : ℝ)) *
        (if n + m i₁ ≤ U then 0 else
          ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
            (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))
      let f₂ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1
      let f₃ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₃) - 1
      |((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2)) *
        (((N + 1 : ℕ) : ℝ) ^ 2 * (∑ n ∈ S, f₁ n * f₂ n * f₃ n) -
          ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n * f₃ n) -
          ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₁ n * f₃ n) +
          (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₃ n))| < ε

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2.H2 := by
  intro hinv hphys k m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε
  filter_upwards [hphys m hzero heven hinj hlocal i₁ i₂ i₃ h12 h13 h23 ε hε] with s hs
  intro W r hr
  filter_upwards [hs r hr] with N hN
  set U := Nat.sqrt (Nat.sqrt N) + 1
  set S := (Finset.Ioc 0 N).filter (fun n : ℕ => (n : ZMod W) = r)
  have hS : S ⊆ Finset.Ioc 0 N := Finset.filter_subset _ _
  set f₁ : ℕ → ℝ := fun n => -((W.totient : ℝ) / (W : ℝ)) *
    (if n + m i₁ ≤ U then 0 else
      ∑ a ∈ (n + m i₁).divisors.filter (fun a => U < a ∧ U < (n + m i₁) / a),
        (∑ d ∈ a.divisors.filter (· ≤ U), (μ d : ℝ)) * Λ ((n + m i₁) / a))
  set f₂ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₂) - 1
  set f₃ : ℕ → ℝ := fun n => (W.totient : ℝ) / (W : ℝ) * Λ (n + m i₃) - 1
  have hfourier := hinv N S hS f₁ f₂ f₃
  dsimp only at hfourier ⊢
  rw [hfourier]
  have hcast :
      ((W : ℂ) / ((N : ℂ) * ((N + 1 : ℕ) : ℂ) ^ 2)) *
        ((((N + 1 : ℕ) : ℝ) ^ 2 * (∑ n ∈ S, f₁ n * f₂ n * f₃ n) -
          ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n * f₃ n) -
          ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₁ n * f₃ n) +
          (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₃ n) : ℝ) : ℂ) =
      ((((W : ℝ) / ((N : ℝ) * ((N + 1 : ℕ) : ℝ) ^ 2)) *
        (((N + 1 : ℕ) : ℝ) ^ 2 * (∑ n ∈ S, f₁ n * f₂ n * f₃ n) -
          ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n * f₃ n) -
          ((N + 1 : ℕ) : ℝ) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₁ n * f₃ n) +
          (∑ n ∈ S, f₁ n) * (∑ n ∈ S, f₂ n) * (∑ n ∈ S, f₃ n)) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  exact hN

end OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R2_H2_R1_H2_R1_H1_R1_H2_R2_H2_R1
