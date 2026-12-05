import Mathlib

/-!
# L^2 uniform integrability in terms of Fourier coefficients

Source: https://mathoverflow.net/questions/379540

The question (MathOverflow 379540) considers a norm-bounded sequence `(f_n)` in
`L^2(T)` where `T = R / Z` (`AddCircle 1`) equipped with normalized Haar measure:
1. Strong precompactness of `(f_n)` in `L^2(T)` is equivalent to uniform decay
   of the Fourier tails: `lim_{N -> infty} sup_n sum_{|k| >= N} |c_k(f_n)|^2 = 0`.
2. Assuming moreover that `(f_n)` converges almost everywhere to a limit `g`,
   `L^2`-uniform integrability of `(f_n)` is equivalent to the same uniform
   Fourier tail decay condition.

Conventions: `T` is formalized as `AddCircle (1 : ℝ)` with normalized Haar
measure `AddCircle.haarAddCircle` (which coincides with `volume` on `AddCircle 1`).
Precompactness in `L^2(T)` is expressed as `IsCompact (closure (Set.range f))`,
and `L^2`-uniform integrability is `MeasureTheory.UniformIntegrable · 2 μ`.
-/

open scoped Topology
open MeasureTheory Filter

namespace OMA.S_mo_379540

theorem main :
    let h1 : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    let μ : Measure (AddCircle (1 : ℝ)) := @AddCircle.haarAddCircle 1 h1
    ∀ (f : ℕ → Lp ℂ 2 μ), (∃ C : ℝ, ∀ n : ℕ, ‖f n‖ ≤ C) →
      (IsCompact (closure (Set.range f)) ↔
        Tendsto (fun N : ℕ => ⨆ n : ℕ,
          ∑' k : ℤ, if N ≤ k.natAbs then ‖@fourierCoeff 1 h1 ℂ _ _ (f n) k‖ ^ 2 else 0)
          atTop (𝓝 0)) ∧
      (∀ g : AddCircle (1 : ℝ) → ℂ,
        (∀ᵐ t ∂μ, Tendsto (fun n : ℕ => (f n : AddCircle (1 : ℝ) → ℂ) t) atTop (𝓝 (g t))) →
        (UniformIntegrable (fun n : ℕ => (f n : AddCircle (1 : ℝ) → ℂ)) 2 μ ↔
          Tendsto (fun N : ℕ => ⨆ n : ℕ,
            ∑' k : ℤ, if N ≤ k.natAbs then ‖@fourierCoeff 1 h1 ℂ _ _ (f n) k‖ ^ 2 else 0)
            atTop (𝓝 0))) := by
  sorry

end OMA.S_mo_379540
