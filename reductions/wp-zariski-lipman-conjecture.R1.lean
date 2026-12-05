import OMAStatements.S_wp_zariski_lipman_conjecture

-- Reduction wp-zariski-lipman-conjecture.R1 of Zariski-Lipman conjecture
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)

/-!
Zariski-Lipman conjecture for affine complex varieties, step R1: unconditional Noetherianity and
finite presentation, complete resolution of `0`-dimensional complex points (`Function.Surjective
(algebraMap ℂ R)`) and etale `ℂ`-algebras, unconditional finite generation `Module.Finite R
(Derivation ℂ R R)` ensuring well-defined finite free rank, and the derivation-rank split between
`Module.finrank R (Derivation ℂ R R) ≤ 1` (Lipman 1965) and `2 ≤ Module.finrank R (Derivation ℂ R R)`.

What this file proves unconditionally:
1. Noetherianity and Finite Presentation (`isNoetherianRing_of_finiteType` and
   `finitePresentation_of_finiteType`):
   Every finitely generated `ℂ`-algebra `R` satisfies `IsNoetherianRing R` and
   `Algebra.FinitePresentation ℂ R`.
2. Zero-Dimensional Point and Etale Smoothness (`smooth_of_surjective_algebraMap` and
   `smooth_of_etale`):
   Whenever `Function.Surjective (algebraMap ℂ R)` on `[IsDomain R]`, `Algebra.ofId ℂ R` is
   bijective (`ℂ ≃ₐ[ℂ] R`), establishing `Algebra.Smooth ℂ R` via `Algebra.Smooth.of_equiv`;
   likewise `Algebra.Etale ℂ R` implies `Algebra.Smooth ℂ R`.
3. Finite Generation of the Derivation Module (`derivation_finite_of_noetherian` and
   `derivation_finite`):
   Evaluating `D : Derivation ℂ R R` on a finite `ℂ`-algebra generating set `s : Finset R` gives an
   injective `R`-linear map `Derivation ℂ R R →ₗ[R] (s → R)` (by `Algebra.adjoin_induction` and the
   Leibniz rule) into the Noetherian `R`-module `s → R`, establishing `Module.Finite R
   (Derivation ℂ R R)` so `Module.finrank R (Derivation ℂ R R)` equals the true free rank.

Remaining two-way derivation-rank split (`¬ Function.Surjective (algebraMap ℂ R)`,
`¬ Algebra.Etale ℂ R`, `IsNoetherianRing R`, `Algebra.FinitePresentation ℂ R`,
`Module.Finite R (Derivation ℂ R R)`):
* `H1`: Rank at most `1` (`Module.finrank R (Derivation ℂ R R) ≤ 1`, affine points and algebraic
  curves) — proved theorem by Joseph Lipman (1965, Amer. J. Math. 87: 874-898).
* `H2`: Rank at least `2` (`2 ≤ Module.finrank R (Derivation ℂ R R)`, surfaces and higher-dimensional
  varieties) — the open Zariski-Lipman Conjecture.
-/

namespace OMA.R_wp_zariski_lipman_conjecture_R1

/-- Every finitely generated `ℂ`-algebra is a Noetherian ring. -/
private lemma isNoetherianRing_of_finiteType (R : Type) [CommRing R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) : IsNoetherianRing R :=
  @Algebra.FiniteType.isNoetherianRing ℂ R _ _ _ hft inferInstance

/-- Over the Noetherian base field `ℂ`, finite type implies finite presentation. -/
private lemma finitePresentation_of_finiteType (R : Type) [CommRing R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) : Algebra.FinitePresentation ℂ R :=
  Algebra.FinitePresentation.of_finiteType.mp hft

/-- Every `ℂ`-algebra integral domain with surjective structure map `ℂ →+* R` is `ℂ`-isomorphic to
`ℂ` and hence smooth over `ℂ`. -/
private lemma smooth_of_surjective_algebraMap (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R]
    (hsurj : Function.Surjective (algebraMap ℂ R)) : Algebra.Smooth ℂ R := by
  have hinj : Function.Injective (algebraMap ℂ R) := (algebraMap ℂ R).injective
  let e : ℂ ≃ₐ[ℂ] R := AlgEquiv.ofBijective (Algebra.ofId ℂ R) ⟨hinj, hsurj⟩
  exact Algebra.Smooth.of_equiv e

/-- Every etale `ℂ`-algebra is smooth over `ℂ`. -/
private lemma smooth_of_etale (R : Type) [CommRing R] [Algebra ℂ R] [Algebra.Etale ℂ R] :
    Algebra.Smooth ℂ R :=
  inferInstance

/-- Over a Noetherian finitely generated `ℂ`-algebra `R`, `Derivation ℂ R R` embeds `R`-linearly
into `s → R` on a finite algebra generating set `s` and is therefore a finitely generated
`R`-module. -/
private lemma derivation_finite_of_noetherian (R : Type) [CommRing R] [Algebra ℂ R]
    [IsNoetherianRing R] [hft : Algebra.FiniteType ℂ R] :
    Module.Finite R (Derivation ℂ R R) := by
  rcases hft.out with ⟨s, hs⟩
  let ev : Derivation ℂ R R →ₗ[R] (s → R) :=
    { toFun := fun D x => D x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective ev := by
    intro D₁ D₂ heq
    ext x
    have hx_mem : x ∈ Algebra.adjoin ℂ (s : Set R) := by
      rw [hs]
      trivial
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx_mem
    · intro y hy
      exact congrFun heq ⟨y, hy⟩
    · intro c
      rw [Derivation.map_algebraMap, Derivation.map_algebraMap]
    · intro a b _ _ ha hb
      rw [map_add, map_add, ha, hb]
    · intro a b _ _ ha hb
      rw [Derivation.leibniz, Derivation.leibniz, ha, hb]
  exact Module.Finite.equiv (LinearEquiv.ofInjective ev hinj).symm

/-- Unconditional finite generation `Module.Finite R (Derivation ℂ R R)` from `Algebra.FiniteType ℂ R`. -/
private lemma derivation_finite (R : Type) [CommRing R] [Algebra ℂ R]
    (hft : Algebra.FiniteType ℂ R) : Module.Finite R (Derivation ℂ R R) :=
  @derivation_finite_of_noetherian R _ _ (isNoetherianRing_of_finiteType R hft) hft

/-- Rank at most `1` (`Module.finrank R (Derivation ℂ R R) ≤ 1`, affine curves and points): proved
theorem by Joseph Lipman (1965, Amer. J. Math. 87: 874-898). -/
def H1 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R],
    Algebra.FiniteType ℂ R →
    Algebra.FinitePresentation ℂ R →
    IsNoetherianRing R →
    ¬ Function.Surjective (algebraMap ℂ R) →
    ¬ Algebra.Etale ℂ R →
    Module.Finite R (Derivation ℂ R R) →
    Module.Free R (Derivation ℂ R R) →
    Module.finrank R (Derivation ℂ R R) ≤ 1 →
    Algebra.Smooth ℂ R

/-- Rank at least `2` (`2 ≤ Module.finrank R (Derivation ℂ R R)`, affine surfaces and
higher-dimensional varieties): the open Zariski-Lipman Conjecture. -/
def H2 : Prop :=
  ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra ℂ R],
    Algebra.FiniteType ℂ R →
    Algebra.FinitePresentation ℂ R →
    IsNoetherianRing R →
    ¬ Function.Surjective (algebraMap ℂ R) →
    ¬ Algebra.Etale ℂ R →
    Module.Finite R (Derivation ℂ R R) →
    Module.Free R (Derivation ℂ R R) →
    2 ≤ Module.finrank R (Derivation ℂ R R) →
    Algebra.Smooth ℂ R

theorem main : H1 → H2 → type_of% @OMA.S_wp_zariski_lipman_conjecture.main := by
  intro h1 h2 R _ _ _ hft hfree
  by_cases hsurj : Function.Surjective (algebraMap ℂ R)
  · exact smooth_of_surjective_algebraMap R hsurj
  · by_cases hetale : Algebra.Etale ℂ R
    · exact @smooth_of_etale R _ _ hetale
    · have hfp : Algebra.FinitePresentation ℂ R := finitePresentation_of_finiteType R hft
      have hnoeth : IsNoetherianRing R := isNoetherianRing_of_finiteType R hft
      have hfin : Module.Finite R (Derivation ℂ R R) := derivation_finite R hft
      by_cases hle1 : Module.finrank R (Derivation ℂ R R) ≤ 1
      · exact h1 R hft hfp hnoeth hsurj hetale hfin hfree hle1
      · have h2le : 2 ≤ Module.finrank R (Derivation ℂ R R) := by omega
        exact h2 R hft hfp hnoeth hsurj hetale hfin hfree h2le

end OMA.R_wp_zariski_lipman_conjecture_R1
