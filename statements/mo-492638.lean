import Mathlib

/-!
# Periodic Distributions and Banach Completions of the Schwartz Space

Source: https://mathoverflow.net/questions/492638 (Goulifet, 14 May 2025)

Question (MathOverflow 492638).

> Let $N$ be a norm on the Schwartz space $\mathcal{S}(\mathbb{R})$, and let
> $B(\mathbb{R})$ be the Banach space completion of $\mathcal{S}(\mathbb{R})$
> under $N$, with the assumption that $B(\mathbb{R}) \subset \mathcal{S}'(\mathbb{R})$.
> Is the following equivalence true?
> $B(\mathbb{R})$ has no nontrivial periodic tempered distributions
> $\iff$ $e^{i\omega\cdot} \notin B(\mathbb{R})$ for all $\omega \in \mathbb{R}$?

`main` states the negative answer: there exists a `ℂ`-vector space norm on
`SchwartzMap ℝ ℂ` (encoded by a continuous `ℂ`-linear equivalence
`e : SchwartzMap ℝ ℂ ≃ₗ[ℂ] S` onto a normed space `S`), whose Banach space
completion `UniformSpace.Completion S` embeds continuously and injectively into
`TemperedDistribution ℝ ℂ` extending the canonical inclusion
`SchwartzMap.toTemperedDistributionCLM ℝ ℂ MeasureTheory.volume`, such that
the completion contains a nonzero periodic tempered distribution yet contains
no exponential distribution `x ↦ exp (i ω x)` for any `ω : ℝ`.
-/

namespace OMA.S_mo_492638

/-- A tempered distribution `T` on `ℝ` is periodic if there exists a positive
period `P > 0` such that `T` is invariant under translation by `P`. -/
def IsPeriodicDistribution (T : TemperedDistribution ℝ ℂ) : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ φ ψ : SchwartzMap ℝ ℂ, (∀ x : ℝ, ψ x = φ (x - P)) → T ψ = T φ

/-- A tempered distribution `T` on `ℝ` represents the exponential function
`x ↦ exp (i ω x)` if `T φ = ∫ x, φ x * exp (i ω x)` for every Schwartz test function `φ`. -/
def IsExpDistribution (ω : ℝ) (T : TemperedDistribution ℝ ℂ) : Prop :=
  ∀ φ : SchwartzMap ℝ ℂ, T φ = ∫ x : ℝ, φ x * Complex.exp (Complex.I * ↑ω * ↑x)

/-- Negative answer to MathOverflow 492638: there exists a norm on `𝓢(ℝ, ℂ)`
whose Banach completion embeds continuously and injectively into `𝓢'(ℝ, ℂ)`
extending `𝓢(ℝ, ℂ) ↪ 𝓢'(ℝ, ℂ)`, contains a nonzero periodic tempered
distribution, and contains no exponential distribution `e^{iω·}` for any `ω : ℝ`. -/
theorem main :
    ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : NormedSpace ℂ S)
      (e : SchwartzMap ℝ ℂ ≃ₗ[ℂ] S)
      (ι : UniformSpace.Completion S →L[ℂ] TemperedDistribution ℝ ℂ),
      Continuous e ∧
      Function.Injective ι ∧
      (∀ f : SchwartzMap ℝ ℂ,
        ι ((e f : S) : UniformSpace.Completion S) =
          SchwartzMap.toTemperedDistributionCLM ℝ ℂ MeasureTheory.volume f) ∧
      (∃ b : UniformSpace.Completion S, ι b ≠ 0 ∧ IsPeriodicDistribution (ι b)) ∧
      (∀ (ω : ℝ) (b : UniformSpace.Completion S), ¬ IsExpDistribution ω (ι b)) := by
  sorry

end OMA.S_mo_492638
