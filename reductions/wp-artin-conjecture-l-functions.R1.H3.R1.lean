import OMAReductions.R_wp_artin_conjecture_l_functions_R1
import Mathlib

-- Reduction wp-artin-conjecture-l-functions.R1.H3.R1 of step wp-artin-conjecture-l-functions.R1.H3

/-!
# Schur Non-Abelianity and Reynolds Orbit-Span Cardinality Bound for High-Dimensional Artin Representations

Strengthens the open `d ≥ 3` irreducible Artin conjecture branch `wp-artin-conjecture-l-functions.R1.H3`
by extracting three structural constraints on the Galois group `Gal(M/K)` and dropping the redundant
nontriviality hypothesis `(∃ g, ρ g ≠ 1)`:

* `H1`: every finite Galois extension `M / K` carrying an irreducible `d`-dimensional (`d ≥ 3`)
  complex representation has a non-abelian Galois group (Schur's lemma over `ℂ`), order at least `6`
  (groups of order `≤ 5` are abelian), and order at least `d + 1` (the Reynolds average of any orbit
  vanishes by irreducibility, so `|G| - 1` orbit elements span `ℂ^d`).
* `H2`: the remaining `d ≥ 3` faithful irreducible Artin conjecture equipped with non-abelianity,
  `6 ≤ |Gal(M/K)|`, and `d + 1 ≤ |Gal(M/K)|`.
-/

namespace OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1

open NumberField IsDedekindDomain OMA.S_wp_artin_conjecture_l_functions

/-- Irreducibility in dimension `d ≥ 3` forces `Gal(M/K)` to be non-abelian of order at least
`max 6 (d + 1)`. -/
def H1 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (d : ℕ), 3 ≤ d →
    ∀ (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
      IsIrreducibleRep ρ →
      (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) ∧
        6 ≤ Nat.card (M ≃ₐ[K] M) ∧ d + 1 ≤ Nat.card (M ≃ₐ[K] M)

/-- Remaining `d ≥ 3` faithful irreducible Artin conjecture with non-abelian `Gal(M/K)` of order
at least `6` and `d + 1`. -/
def H2 : Prop :=
  ∀ (K M : Type) [Field K] [Field M] [NumberField K] [NumberField M] [Algebra K M]
    [FiniteDimensional K M] [IsGalois K M] (d : ℕ), 3 ≤ d →
    ∀ (ρ : Representation ℂ (M ≃ₐ[K] M) (Fin d → ℂ)),
      Function.Injective ρ → IsIrreducibleRep ρ →
      (∃ g h : M ≃ₐ[K] M, g * h ≠ h * g) →
      6 ≤ Nat.card (M ≃ₐ[K] M) → d + 1 ≤ Nat.card (M ≃ₐ[K] M) →
      ∀ f : HeightOneSpectrum (𝓞 K) → ℂ → ℂ,
        (∀ (p : HeightOneSpectrum (𝓞 K)) (q : Ideal (𝓞 M)) (σ : M ≃ₐ[K] M),
          q.IsPrime → q.comap (algebraMap (𝓞 K) (𝓞 M)) = p.asIdeal →
          IsFrobeniusAt σ q (Ideal.absNorm p.asIdeal) → ∀ s, f p s = localFactor ρ p q σ s) →
        ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ s : ℂ, 1 < s.re → F s = ∏' p, f p s

theorem main : H1 → H2 → OMA.R_wp_artin_conjecture_l_functions_R1.H3 := by
  intro h1 h2 K M _ _ _ _ _ _ _ d hd ρ hinj hirr _ f hf
  obtain ⟨hnonab, hcard6, hcardd⟩ := h1 K M d hd ρ hirr
  exact h2 K M d hd ρ hinj hirr hnonab hcard6 hcardd f hf

end OMA.R_wp_artin_conjecture_l_functions_R1_H3_R1
