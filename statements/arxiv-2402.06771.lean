import Mathlib

namespace OMA.S_arxiv_2402_06771

open Filter MeasureTheory
open scoped Topology Matrix.Norms.Frobenius Laplacian ContDiff BoundedContinuousFunction

noncomputable def fairWord : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

/-- The two reduced Burau generators from Section 2, with polynomial entries. -/
noncomputable def burauGenerator (letter : Bool) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  if letter then !![-Polynomial.X, 1; 0, 1] else !![1, 0; Polynomial.X, -Polynomial.X]

noncomputable def burau (word : ℕ → Bool) (n : ℕ) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  (List.ofFn fun i : Fin n => burauGenerator (word i)).prod

noncomputable def alexander (word : ℕ → Bool) (n : ℕ) : Polynomial ℂ :=
  ((burau word n - 1).det).divByMonic (Polynomial.X ^ 2 + Polynomial.X + 1)

/-- Roots are counted with multiplicity and the normalization omits zero,
as required for a polynomial defined up to multiplication by a Laurent monomial. -/
noncomputable def rootAverage (word : ℕ → Bool) (n : ℕ) (f : ℂ → ℝ) : ℝ := by
  classical
  let roots := (alexander word n).roots.filter (fun z => z ≠ 0)
  exact (roots.map f).sum / (roots.card : ℝ)

noncomputable def averageLogNorm (n : ℕ) (z : ℂ) : ℝ :=
  (∫ word, Real.log ‖(burau word n).map (Polynomial.eval z)‖ ∂fairWord) / (n : ℝ)

noncomputable def potential (lyapunov : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z = 0 then 0 else max (lyapunov z) (max 0 (Real.log ‖z‖))

/-- Dunfield and Tiozzo's bifurcation-measure conjecture for the uniformly
generated positive three-strand braids of Conjecture 1.6 and Section 1.17.
The distributional Laplacian is expressed by testing against smooth compactly
supported functions on the complex plane. The potential at zero is immaterial
to the distributional identity.
Source: https://arxiv.org/abs/2402.06771 -/
theorem main :
    ∃ (lyapunov : ℂ → ℝ) (ν : Measure ℂ),
      (∀ z : ℂ, z ≠ 0 → Tendsto (fun n => averageLogNorm n z) atTop (𝓝 (lyapunov z))) ∧
      IsProbabilityMeasure ν ∧
      (∃ K : Set ℂ, IsCompact K ∧ ν Kᶜ = 0) ∧
      (∀ f : ℂ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        Integrable (fun z => potential lyapunov z * (Δ f) z) ∧
        (∫ z, f z ∂ν) =
          (∫ z, potential lyapunov z * (Δ f) z) / (2 * Real.pi)) ∧
      ∀ᵐ word ∂fairWord, ∀ f : ℂ →ᵇ ℝ,
        Tendsto (fun n => rootAverage word n f) atTop (𝓝 (∫ z, f z ∂ν)) := by
  sorry

end OMA.S_arxiv_2402_06771
