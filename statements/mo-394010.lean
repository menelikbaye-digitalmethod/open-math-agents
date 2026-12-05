import Mathlib

/-!
# The homogenized Mehta integral

Source: https://mathoverflow.net/questions/394010/homogenized-mehta-integral
Credit: @romechenko

Gaussian monomial orthogonality gives a finite factorial sum for integer
powers. A binomial expansion in the angular determinants gives an explicit
sequence of finite sums for every real power in the range of convergence.
-/

namespace OMA.S_mo_394010

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

abbrev Pair (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
abbrev Vectors (n : ℕ) := Fin n → Fin 2 → ℂ

noncomputable def complexGaussian : Measure ℂ :=
  ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map
    (fun z : ℝ × ℝ => Complex.mk z.1 z.2)

noncomputable def gaussianVectors (n : ℕ) : Measure (Vectors n) :=
  Measure.pi (fun _ => Measure.pi (fun _ => complexGaussian))

def determinant {n : ℕ} (a : Vectors n) (p : Pair n) : ℂ :=
  a p.val.1 0 * a p.val.2 1 - a p.val.1 1 * a p.val.2 0

noncomputable def mehta (n : ℕ) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ a, ENNReal.ofReal (∏ p : Pair n, ‖determinant a p‖ ^ (2 * γ))
    ∂(gaussianVectors n)

noncomputable def determinantProduct {n : ℕ} (e : Pair n → ℕ) :
    MvPolynomial (Fin n × Fin 2) ℤ :=
  ∏ p : Pair n,
    (MvPolynomial.X (p.val.1, 0) * MvPolynomial.X (p.val.2, 1) -
      MvPolynomial.X (p.val.1, 1) * MvPolynomial.X (p.val.2, 0)) ^ e p

noncomputable def gaussianMoment {n : ℕ} (e : Pair n → ℕ) : ℕ :=
  let P := determinantProduct e
  ∑ a ∈ P.support,
    (P.coeff a).natAbs ^ 2 * ∏ i : Fin n × Fin 2, (a i).factorial

def vertexDegree {n : ℕ} (e : Pair n → ℕ) (i : Fin n) : ℕ :=
  ∑ p : Pair n, if p.val.1 = i ∨ p.val.2 = i then e p else 0

noncomputable def angularMoment {n : ℕ} (e : Pair n → ℕ) : ℝ :=
  (gaussianMoment e : ℝ) / ∏ i : Fin n, ((vertexDegree e i + 1).factorial : ℝ)

noncomputable def generalizedChoose (γ : ℝ) (k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (γ - (i : ℝ))) / k.factorial

/-- Coefficient of x^j in the truncated binomial expansion in powers of 1 - x. -/
noncomputable def coefficient (γ : ℝ) (m j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ (k + j) * generalizedChoose γ k * k.choose j

noncomputable def approximation (n : ℕ) (γ : ℝ) (m : ℕ) : ℝ :=
  ∑ e : Pair n → Fin (m + 1),
    angularMoment (fun p => (e p).val) * ∏ p : Pair n, coefficient γ m (e p).val

theorem main :
    (∀ (n : ℕ) (γ : ℝ), n ≤ 1 → mehta n γ = 1) ∧
    (∀ (n : ℕ) (γ : ℝ), 2 ≤ n →
      (mehta n γ < ⊤ ↔ -(2 : ℝ) / n < γ)) ∧
    (∀ (n k : ℕ), mehta n (k : ℝ) = (gaussianMoment (fun _ : Pair n => k) : ℝ≥0∞)) ∧
    (∀ n : ℕ, mehta n 1 =
      ((n.factorial * (∏ j ∈ Finset.range n, j.factorial) ^ 2 : ℕ) : ℝ≥0∞)) ∧
    (∀ γ : ℝ, -1 < γ →
      mehta 2 γ = ENNReal.ofReal (Real.Gamma (γ + 2) * Real.Gamma (γ + 1))) ∧
    (∀ (n : ℕ) (γ : ℝ), 2 ≤ n → -(2 : ℝ) / n < γ →
      Tendsto (fun m : ℕ => (Real.Gamma (2 + γ * ((n : ℝ) - 1))) ^ n *
        approximation n γ m) atTop (𝓝 (mehta n γ).toReal)) := by
  sorry

end OMA.S_mo_394010
