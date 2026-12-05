import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1

-- Reduction Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1.R1 of step Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1
-- Credit: @Oceanswave

/-!
# Real Trigonometric-Sum Reduction of Mahler's `(3/2)^m` Weyl Criterion (`Equidistribution`)

Eliminates `ℂ`, `Complex.exp`, `Tendsto`, `𝓝 0`, `ε : ℝ`, and complex division from
`OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1.H1`, reducing vanishing of
the complex Weyl Cesàro averages at frequencies coprime to `6` equivalently to pure real cosine
and sine sum bounds
`k * |∑ m < N, cos (2 π h (3/2)^m)| ≤ N` and `k * |∑ m < N, sin (2 π h (3/2)^m)| ≤ N`.
-/

namespace OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1

open Filter
open scoped Topology

def H1 : Prop :=
  (∀ h k : ℕ, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h → 1 ≤ k →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ) ∧
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ)) →
  (∀ h : ℕ, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h →
    Tendsto
      (fun N : ℕ =>
        (∑ m ∈ Finset.range N,
          Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
          (N : ℂ))
      atTop (𝓝 0))

def H2 : Prop :=
  ∀ h k : ℕ, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h → 1 ≤ k →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ) ∧
      (k : ℝ) * |∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)| ≤
        (N : ℝ)

theorem main : H1 → H2 →
    OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1
