import OMAReductions.R_wp_artin_conjecture_l_functions_R1

-- Credit: @Oceanswave

/-!
# Schur's Lemma & Non-Abelian Degree-≥-6 Obstruction for 2D Artin Representations

`wp-artin-conjecture-l-functions.R1.H2` asks for entirety of the Artin `L`-function for every
faithful irreducible nontrivial 2-dimensional complex representation
`ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)` of a finite Galois extension `M / K` of number fields.

By Schur's lemma over the algebraically closed field `ℂ`, every irreducible complex representation
of an abelian group is 1-dimensional: if `M ≃ₐ[K] M` were abelian, each `ρ g` would have a
nonzero eigenspace invariant under all of `M ≃ₐ[K] M`, forcing every `ρ g` to act by a scalar and
rendering any 1-dimensional line `ℂ ∙ e₀ ⊂ ℂ²` invariant, contradicting irreducibility. Moreover,
every group of order `≤ 5` is abelian (orders `1, 2, 3, 5` are cyclic and order `4` is either
cyclic or of exponent `2`), so `M ≃ₐ[K] M` must be non-abelian of cardinality at least `6`
(and the non-triviality hypothesis `∃ g, ρ g ≠ 1` becomes redundant):
* `H1`: **Non-Abelianity & Order-≥-6 Obstruction**: every Galois extension `M / K` carrying an
  irreducible 2-dimensional complex representation satisfies `(∃ g h : M ≃ₐ[K] M, g * h ≠ h * g)`
  and `6 ≤ Nat.card (M ≃ₐ[K] M)`.
* `H2`: **Non-Abelian Order-≥-6 2D Artin Conjecture**: entirety of `L(s, ρ)` restricted to
  faithful irreducible 2D representations of non-abelian Galois groups of order at least `6`.
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

/-- Schur's lemma obstruction: any Galois extension of number fields admitting an irreducible
2-dimensional complex representation has a non-abelian Galois group of order at least `6`. -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)),
    IsIrreducibleRep ρ →
    (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) ∧ 6 ≤ Nat.card (M ≃ₐ[K] M)

/-- Two-dimensional Artin conjecture restricted to faithful irreducible representations of
non-abelian Galois groups of order at least `6`. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M]
    (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin 2 → ℂ)),
    Function.Injective ρ → IsIrreducibleRep ρ →
    (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) → 6 ≤ Nat.card (M ≃ₐ[K] M) →
    ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
      (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
        q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
        IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1.H2 := by
  intro h1 h2 K M _ _ _ _ _ _ _ ρ hinj hirr _ f hf
  obtain ⟨hnonab, hcard⟩ := h1 K M ρ hirr
  exact h2 K M ρ hinj hirr hnonab hcard f hf

end OMA.R_wp_artin_conjecture_l_functions_R1_H2_R1
