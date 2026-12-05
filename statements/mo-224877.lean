import Mathlib

/-!
# Integral representation of the complex homogeneous polynomial `z₁ ⋯ zₙ`

Source: https://mathoverflow.net/questions/224877

For a probability measure `μ` supported on the complex `ℓ¹` ball
`Δₙ = {ζ ∈ ℂⁿ | ∑ |ζᵢ| ≤ 1}` and a function `q` given by a convergent power series in
`ζ, ζ̄` on `Δₙ`, the transform is
`Λ_μ(q)(z) = ∫_{Δₙ} q(ζ) · Re((1 + ⟨ζ, z⟩) / (1 - ⟨ζ, z⟩)) dμ(ζ)`.
The question asks whether some choice of `μ` and `q` gives `Λ_μ(q)(z) = z₁ z₂ ⋯ zₙ`
on the closed polydisc `{z | max |zᵢ| ≤ 1}`.

Translation choices:
* `ℂⁿ` is `Fin n → ℂ`, and the statement is made for every `n` (`n = 0` included, where the
  empty product is `1`).
* `⟨ζ, z⟩ = ∑ ζᵢ · conj zᵢ` is the standard Hermitian inner product. The other convention
  `∑ conj ζᵢ · zᵢ` is the complex conjugate; the real part of the kernel is unchanged by
  conjugation, so both conventions define the same transform.
* "Supported on `Δₙ`" means `μ (Δₙ)ᶜ = 0`.
* "`q` has a convergent power series in `ζ, ζ̄` on `Δₙ`" means: there are coefficients
  `c (α, β)` indexed by pairs of multi-indices such that for every `ζ ∈ Δₙ` the series
  `∑ c (α, β) ζ^α ζ̄^β` converges absolutely and its sum is `q ζ`.
* So that the transform is a genuine integral, we also require that for each `z` in the
  polydisc the kernel is defined `μ`-almost everywhere (`⟨ζ, z⟩ ≠ 1`) and the integrand is
  integrable. These extra requirements only make the existence claim stronger.
-/

namespace OMA.S_mo_224877

open MeasureTheory ComplexConjugate

/-- The complex `ℓ¹` unit ball `Δₙ = {ζ | ∑ |ζᵢ| ≤ 1}`. -/
def lOneBall (n : ℕ) : Set (Fin n → ℂ) := {ζ | ∑ i, ‖ζ i‖ ≤ 1}

/-- The closed unit polydisc `{z | max |zᵢ| ≤ 1}`. -/
def polydisc (n : ℕ) : Set (Fin n → ℂ) := {z | ∀ i, ‖z i‖ ≤ 1}

/-- The Hermitian inner product `⟨ζ, z⟩ = ∑ ζᵢ conj zᵢ`. -/
def herm (n : ℕ) (ζ z : Fin n → ℂ) : ℂ := ∑ i, ζ i * conj (z i)

/-- The monomial `ζ^α ζ̄^β`. -/
def monomial (n : ℕ) (p : (Fin n → ℕ) × (Fin n → ℕ)) (ζ : Fin n → ℂ) : ℂ :=
  ∏ i, (ζ i ^ p.1 i * conj (ζ i) ^ p.2 i)

/-- `q` is given on `Δₙ` by an absolutely convergent power series in `ζ` and `ζ̄`. -/
def IsPowerSeriesOn (n : ℕ) (q : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ c : (Fin n → ℕ) × (Fin n → ℕ) → ℂ, ∀ ζ ∈ lOneBall n,
    Summable (fun p => ‖c p * monomial n p ζ‖) ∧ q ζ = ∑' p, c p * monomial n p ζ

/-- The integrand `q(ζ) · Re((1 + ⟨ζ, z⟩) / (1 - ⟨ζ, z⟩))` of the transform. -/
noncomputable def integrand (n : ℕ) (q : (Fin n → ℂ) → ℂ) (z ζ : Fin n → ℂ) : ℂ :=
  q ζ * (((1 + herm n ζ z) / (1 - herm n ζ z)).re : ℂ)

/-- The transform `Λ_μ(q)(z) = ∫ q(ζ) Re((1 + ⟨ζ, z⟩) / (1 - ⟨ζ, z⟩)) dμ(ζ)`. -/
noncomputable def transform (n : ℕ) (μ : Measure (Fin n → ℂ)) (q : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  ∫ ζ, integrand n q z ζ ∂μ

/-- Some probability measure `μ` supported on `Δₙ` and power series `q` give
`Λ_μ(q)(z) = z₁ ⋯ zₙ` on the closed polydisc. -/
theorem main : ∀ n : ℕ, ∃ μ : Measure (Fin n → ℂ), IsProbabilityMeasure μ ∧
    μ (lOneBall n)ᶜ = 0 ∧ ∃ q : (Fin n → ℂ) → ℂ, IsPowerSeriesOn n q ∧
      ∀ z ∈ polydisc n, (∀ᵐ ζ ∂μ, herm n ζ z ≠ 1) ∧ Integrable (integrand n q z) μ ∧
        transform n μ q z = ∏ i, z i := by
  sorry

end OMA.S_mo_224877
