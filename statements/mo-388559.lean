import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Boundary terms in integration by parts for the fractional Laplacian

Source: https://mathoverflow.net/questions/388559/boundary-terms-in-integration-by-parts-for-the-fractional-laplacian
(user163951, 29 Mar 2021; CC BY-SA 4.0).
Credit: @dzako

Question: Let `u, v ∈ C^∞(Ω)` with `v` compactly supported inside a domain `Ω`. Is it true that
  `∫_Ω v (-Δ)^s u dx = ∫_Ω (-Δ)^{s/2} v (-Δ)^{s/2} u dx`,
where `(-Δ)^s` denotes the spectral fractional Laplacian with either Dirichlet or Neumann boundary
conditions? Moreover, is it true that
  `∫_K v (-Δ)^s u dx = ∫_K (-Δ)^{s/2} v (-Δ)^{s/2} u dx`,
if `supp(v) ⊆ K ⊂ Ω`?

Conventions:
* We instantiate the bounded smooth domain `Ω = (0, π) ⊂ ℝ` and fractional exponent `s ∈ (0, 1)`.
* The `L²`-orthonormal Dirichlet eigenbasis on `(0, π)` is `dirEig n x = √(2/π) sin(n x)` (`n ≥ 1`)
  with eigenvalues `λ_n = n²`. The spectral Dirichlet fractional Laplacian is
  `specFracDir s w x = ∑'_{k : ℕ} ((k + 1)²)^s · dirCoeff w (k + 1) · dirEig (k + 1) x`.
* The `L²`-orthonormal Neumann eigenbasis on `(0, π)` consists of `ψ_0 = 1/√π` (`μ_0 = 0`) and
  `neuEig n x = √(2/π) cos(n x)` (`n ≥ 1`, `μ_n = n²`). Since `0^s = 0` for `s > 0`, the spectral
  Neumann fractional Laplacian is
  `specFracNeu s w x = ∑'_{k : ℕ} ((k + 1)²)^s · neuCoeff w (k + 1) · neuEig (k + 1) x`.
* `IsSmoothCompactlySupportedInIoo w` means `w ∈ C^∞(ℝ)` vanishes outside some compact subinterval
  `[a, b] ⊂ (0, π)`.
* `main` states the affirmative answer for at least one of the two boundary conditions (Dirichlet or
  Neumann): for every `s ∈ (0, 1)`, every compact subinterval `[a, b] ⊂ (0, π)`, and all
  `u, v ∈ C_c^∞((0, π))` with `supp(v) ⊆ [a, b]`, both the global identity on `(0, π)` and the
  localized identity on `[a, b]` hold.
-/

namespace OMA.S_mo_388559

open scoped ContDiff

/-- `L²(0, π)`-normalized Dirichlet eigenfunction `√(2/π) sin(n x)` for `n ≥ 1`. -/
noncomputable def dirEig (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x)

/-- Dirichlet Fourier coefficient `⟨w, dirEig n⟩_{L²(0, π)}`. -/
noncomputable def dirCoeff (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..Real.pi, w y * dirEig n y

/-- Spectral Dirichlet fractional Laplacian `(-Δ_D)^s w(x)` on `(0, π)`. -/
noncomputable def specFracDir (s : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * dirCoeff w (k + 1) * dirEig (k + 1) x

/-- `L²(0, π)`-normalized nonconstant Neumann eigenfunction `√(2/π) cos(n x)` for `n ≥ 1`. -/
noncomputable def neuEig (n : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt (2 / Real.pi) * Real.cos ((n : ℝ) * x)

/-- Neumann Fourier coefficient `⟨w, neuEig n⟩_{L²(0, π)}` for `n ≥ 1`. -/
noncomputable def neuCoeff (w : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ y in (0 : ℝ)..Real.pi, w y * neuEig n y

/-- Spectral Neumann fractional Laplacian `(-Δ_N)^s w(x)` on `(0, π)` (the `n = 0` mode has
eigenvalue `0^s = 0` for `s > 0`). -/
noncomputable def specFracNeu (s : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2) ^ s * neuCoeff w (k + 1) * neuEig (k + 1) x

/-- `w ∈ C_c^∞((0, π))`: smooth on `ℝ` and supported in a compact subinterval `[c, d] ⊂ (0, π)`. -/
def IsSmoothCompactlySupportedInIoo (w : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ w ∧ ∃ c d : ℝ, 0 < c ∧ c ≤ d ∧ d < Real.pi ∧ ∀ x, x ∉ Set.Icc c d → w x = 0

/-- Affirmative answer to MathOverflow 388559 on `Ω = (0, π)` for either Dirichlet or Neumann
spectral fractional Laplacian: for every `s ∈ (0, 1)`, every compact subinterval `[a, b] ⊂ (0, π)`,
and all `u, v ∈ C_c^∞((0, π))` with `supp(v) ⊆ [a, b]`, both the global integration-by-parts
identity on `(0, π)` and the localized identity on `[a, b]` hold. -/
theorem main :
    (∀ s : ℝ, 0 < s → s < 1 →
      ∀ (a b : ℝ), 0 < a → a < b → b < Real.pi →
      ∀ (u v : ℝ → ℝ),
        IsSmoothCompactlySupportedInIoo u →
        IsSmoothCompactlySupportedInIoo v →
        (∀ x, x ∉ Set.Icc a b → v x = 0) →
        (∫ x in (0 : ℝ)..Real.pi, v x * specFracDir s u x =
          ∫ x in (0 : ℝ)..Real.pi, specFracDir (s / 2) v x * specFracDir (s / 2) u x) ∧
        (∫ x in a..b, v x * specFracDir s u x =
          ∫ x in a..b, specFracDir (s / 2) v x * specFracDir (s / 2) u x)) ∨
    (∀ s : ℝ, 0 < s → s < 1 →
      ∀ (a b : ℝ), 0 < a → a < b → b < Real.pi →
      ∀ (u v : ℝ → ℝ),
        IsSmoothCompactlySupportedInIoo u →
        IsSmoothCompactlySupportedInIoo v →
        (∀ x, x ∉ Set.Icc a b → v x = 0) →
        (∫ x in (0 : ℝ)..Real.pi, v x * specFracNeu s u x =
          ∫ x in (0 : ℝ)..Real.pi, specFracNeu (s / 2) v x * specFracNeu (s / 2) u x) ∧
        (∫ x in a..b, v x * specFracNeu s u x =
          ∫ x in a..b, specFracNeu (s / 2) v x * specFracNeu (s / 2) u x)) := by
  sorry

end OMA.S_mo_388559
