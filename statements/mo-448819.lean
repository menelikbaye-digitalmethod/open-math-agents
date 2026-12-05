import Mathlib

/-!
# Dimension of a positively graded ring after a suitable localization

Source: https://mathoverflow.net/questions/448819 (Sourjya Banerjee, 14 June 2023).
Credit: @Andyi955

Let `R = ⨁_{i ≥ 0} R_i` be a (non-trivial) positively graded commutative Noetherian ring with
`1 ≠ 0` of finite Krull dimension `d ≥ 0`. Let `S ⊆ R₀` be a multiplicative subset such that
`dim (S⁻¹ R₀) < dim R₀`. The question asks whether one must always have `dim (S⁻¹ R) < d`.

## Encoding

* `R` is a nontrivial commutative Noetherian ring (`CommRing R`, `Nontrivial R`,
  `IsNoetherianRing R`), positively graded by `𝒜 : ℕ → AddSubgroup R` with `[GradedRing 𝒜]`.
* The parenthetical non-triviality of the positive grading is additionally encoded via
  `∃ i > 0, ∃ x ∈ 𝒜 i, x ≠ 0` (if all positive-degree pieces vanished, then `R = R₀` and the
  conclusion would hold trivially).
* Finite non-negative Krull dimension `d ≥ 0` is encoded by `d : ℕ` with `ringKrullDim R = d`.
* The degree-zero subring `R₀` is `SetLike.GradeZero.subring 𝒜`, and `S : Submonoid R₀` is a
  multiplicative subset of `R₀` with `0 ∉ S` (if `0 ∈ S`, both `S⁻¹ R₀` and `S⁻¹ R` are the
  zero ring of Krull dimension `⊥ < d`, so the implication would hold trivially).
* The localization `S⁻¹ R` is `Localization (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom)`.
-/

namespace OMA.S_mo_448819

/-- **MathOverflow #448819**: For every non-trivially positively graded commutative Noetherian
ring `R = ⨁_{i ≥ 0} R_i` with `1 ≠ 0` of finite Krull dimension `d : ℕ`, and every
multiplicative subset `S ⊆ R₀` not containing `0` with `ringKrullDim (S⁻¹ R₀) < ringKrullDim R₀`,
we have `ringKrullDim (S⁻¹ R) < d`. -/
theorem main :
    ∀ (R : Type) [CommRing R] [Nontrivial R] [IsNoetherianRing R]
      (𝒜 : ℕ → AddSubgroup R) [GradedRing 𝒜],
      (∃ i > 0, ∃ x ∈ 𝒜 i, x ≠ 0) →
      ∀ (d : ℕ), ringKrullDim R = d →
      ∀ (S : Submonoid (SetLike.GradeZero.subring 𝒜)),
        (0 : SetLike.GradeZero.subring 𝒜) ∉ S →
        ringKrullDim (Localization S) < ringKrullDim (SetLike.GradeZero.subring 𝒜) →
        ringKrullDim (Localization (S.map (SetLike.GradeZero.subring 𝒜).subtype.toMonoidHom)) < d := by
  sorry

end OMA.S_mo_448819
