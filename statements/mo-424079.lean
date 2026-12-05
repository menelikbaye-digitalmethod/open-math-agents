import Mathlib

open Filter Topology

namespace OMA.S_mo_424079

private noncomputable def catalan : ℝ :=
  ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2

private noncomputable def b (i j k : ℕ) (n : ℝ) : ℝ :=
  -2 * n * (n + i) * (n + j) * (n + k)

private noncomputable def firstA (i j k : ℕ) (n : ℝ) : ℝ :=
  3 * n ^ 2 + (2 * ((i : ℝ) + j + k) + 3) * n +
    ((i : ℝ) + 1) * (j + 1) * (k + 1) - (i : ℝ) * j * k

private noncomputable def secondA (i j : ℕ) (n : ℝ) : ℝ :=
  3 * n ^ 2 + (2 * ((i : ℝ) + j) + 3) * n + ((i : ℝ) + 1) * (j + 1)

/-- Truncation with last denominator a(m + depth), starting at a(m). -/
private noncomputable def truncate (a b : ℝ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => a m
  | depth + 1, m => a m + b (m + 1) / truncate a b depth (m + 1)

private noncomputable def firstCoefficient (i j k : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * Real.sqrt Real.pi ^ 3 * Real.Gamma (i + 1) *
    Real.Gamma (j + 1) * Real.Gamma (k + 1) /
    ((2 : ℝ) ^ (i + j + k + 1) * Real.Gamma (((i : ℝ) + j + 1) / 2) *
      Real.Gamma (((i : ℝ) + k + 1) / 2) * Real.Gamma (((j : ℝ) + k + 1) / 2))

/-- Coefficient for g(2i, 2j, k), with i and j given as the half-indices. -/
private noncomputable def secondCoefficient (i j k : ℕ) : ℝ :=
  Real.sqrt Real.pi ^ 3 * Real.Gamma (i + 1) * Real.Gamma (j + 1) *
    Real.Gamma (k + 1) * Real.Gamma ((k : ℝ) - i - j + 1 / 2) /
    (2 * Real.Gamma ((i : ℝ) + 1 / 2) * Real.Gamma ((j : ℝ) + 1 / 2) *
      Real.Gamma ((k : ℝ) - i + 1 / 2) * Real.Gamma ((k : ℝ) - j + 1 / 2))

private noncomputable def secondSpecial (k : ℕ) : ℝ :=
  2 / (2 : ℝ) ^ (2 * k) * (Nat.choose (2 * k) k : ℝ) *
    (catalan - ∑ t ∈ Finset.Icc 1 k,
      (4 : ℝ) ^ (t - 1) / ((t : ℝ) * (2 * (t : ℝ) - 1) * Nat.choose (2 * t) t))

private def firstFamily (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ i j k : ℕ, i % 2 = j % 2 → j % 2 = k % 2 →
    Tendsto (fun N => truncate (firstA i j k) (b i j k) N 0) atTop (𝓝 (f i j k)) ∧
      f i j k ≠ 0 ∧ ∃ p q : ℚ, (p : ℝ) = firstCoefficient i j k ∧
        (f i j k)⁻¹ = (p : ℝ) * catalan + q) ∧
  (f 0 0 0)⁻¹ = 2 * catalan ∧ (f 1 1 1)⁻¹ = -2 * catalan + 2 ∧
  ∀ i j k : ℕ, i % 2 = j % 2 → j % 2 = k % 2 → 2 ≤ k →
    (k : ℝ) * ((k : ℝ) - 1) / f i j k =
      ((k : ℝ) + i - 1) * ((k : ℝ) + j - 1) / f i j (k - 2) - 1

private def secondFamily (g : ℕ → ℕ → ℕ → ℝ) : Prop :=
  (∀ i j k : ℕ,
    Tendsto (fun N => truncate (secondA (2 * i) (2 * j)) (b (2 * i) (2 * j) k) N 0)
      atTop (𝓝 (g (2 * i) (2 * j) k)) ∧
      g (2 * i) (2 * j) k ≠ 0 ∧
      ∃ p q : ℚ, (p : ℝ) = secondCoefficient i j k ∧
        (g (2 * i) (2 * j) k)⁻¹ = (p : ℝ) * catalan + q) ∧
  (∀ i j k : ℕ, Even i → Even j → 0 < k →
    2 * (k : ℝ) * (2 * (k : ℝ) - i - j - 1) / g i j k =
      (2 * (k : ℝ) - i - 1) * (2 * (k : ℝ) - j - 1) / g i j (k - 1) - 1) ∧
  (∀ i j : ℕ, Even i → Even j → 2 ≤ j →
    (j : ℝ) / g i j 0 = ((i : ℝ) + j - 1) / g i (j - 2) 0 - 1 / ((j : ℝ) - 1)) ∧
  ∀ k : ℕ, (g 0 0 k)⁻¹ = secondSpecial k

/-- MathOverflow 424079. Both proposed families of Catalan continued fractions,
including their reciprocal formulas and parameter recurrences. -/
theorem main :
    ∃ f g : ℕ → ℕ → ℕ → ℝ, firstFamily f ∧ secondFamily g := by
  sorry

end OMA.S_mo_424079
