import Mathlib

/-!
# A certain idele class character

Source: https://mathoverflow.net/questions/185994
Asked by Jing Feng Lau.
Credit: @evnsnclr

For every cubic extension of number fields, must a Hecke character of the
larger field be trivial if its square and its restriction to the base field
are both trivial?

The opening clause specifies a number field algebra of relative degree three.
The same sentence uses the full idèle class group. We take idèles to be the
units of the full adèle ring, with the topology induced by the pair consisting
of an adèle and its inverse. The idèle class group is the quotient by the diagonal
field units, with the quotient topology. A Grossencharacter is a continuous
multiplicative homomorphism to the nonzero complex numbers. Restriction in that
sentence is pullback along the map induced by the local completion embeddings
for places lying above each base place. In the final question the trivial
character is the constant character of value one, as it is in both hypotheses.

As a finite control, we enumerated the twelve even permutations of four letters
in Python and computed the transfer to the Klein four subgroup using coset
representatives. Every output was the identity, as in the posted answer.
As a number field control, PARI/GP certified the class group of the cubic field
defined by x³ + 4x + 1 as cyclic of order two. Its nontrivial ideal class
character restricts trivially to the rational idèles because their extended
fractional ideals are principal.
-/

namespace OMA.S_mo_185994

open NumberField IsDedekindDomain Filter
open scoped NumberField.AdeleRing

variable (K E : Type*) [Field K] [Field E] [NumberField K] [NumberField E] [Algebra K E]

abbrev Ideles := 𝔸[K]ˣ

noncomputable def principalIdeles : Subgroup (Ideles K) :=
  (Units.map (algebraMap K 𝔸[K]).toMonoidHom).range

abbrev IdeleClassGroup := Ideles K ⧸ principalIdeles K

noncomputable def finiteCompletionMap (w : HeightOneSpectrum (𝓞 E)) :
    (w.under (𝓞 K)).adicCompletion K →ₐ[K] w.adicCompletion E := by
  let v := w.under (𝓞 K)
  letI : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  let f := algebraMap (WithVal (v.valuation K)) (WithVal (w.valuation E))
  have hf : Continuous f :=
    (HeightOneSpectrum.uniformContinuous_algebraMap_liesOver (K := K) (L := E) v w).continuous
  refine ⟨(HeightOneSpectrum.adicCompletion.equiv E w).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom f hf).comp
      (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom), ?_⟩
  intro a
  apply HeightOneSpectrum.adicCompletion.ext
  exact UniformSpace.Completion.mapRingHom_coe hf ((WithVal.equiv (v.valuation K)).symm a)

noncomputable def infiniteCompletionMap (w : InfinitePlace E) :
    (w.comap (algebraMap K E)).Completion →+* w.Completion :=
  letI : w.LiesOver (w.comap (algebraMap K E)) := ⟨rfl⟩
  NumberField.LiesOver.completionMap

noncomputable def finiteAdeleMap : 𝔸ᶠ[K] →+* 𝔸ᶠ[E] := by
  let under : HeightOneSpectrum (𝓞 E) → HeightOneSpectrum (𝓞 K) := fun w => w.under (𝓞 K)
  refine RestrictedProduct.mapAlongRingHom _ _ under
    (Tendsto.cofinite_of_finite_preimage_singleton ?_)
    (fun w => (finiteCompletionMap K E w).toRingHom) ?_
  · intro v
    let := v.isPrime
    refine (IsDedekindDomain.primesOver_finite (B := 𝓞 E) v.asIdeal).of_injOn
      (f := HeightOneSpectrum.asIdeal) ?_ ?_
    · intro w hw
      have h : under w = v := hw
      exact ⟨w.isPrime, ⟨congrArg HeightOneSpectrum.asIdeal h.symm⟩⟩
    · intro w _ z _ hwz
      exact HeightOneSpectrum.ext hwz
  · refine Eventually.of_forall fun w => ?_
    let v := under w
    let : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
    let f := finiteCompletionMap K E w
    have hf : Continuous f :=
      (HeightOneSpectrum.adicCompletion.continuous_ofCompletion E w).comp <|
        UniformSpace.Completion.continuous_map.comp
          (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v)
    have hclosed : IsClosed {x | x ∈ v.adicCompletionIntegers K →
        f x ∈ w.adicCompletionIntegers E} := by
      apply IsClopen.isClosed
      exact (Valued.isClopen_valuationSubring _).himp
        ((Valued.isClopen_valuationSubring _).preimage hf)
    intro x hx
    refine (v.denseRange_algebraMap K).induction_on x hclosed ?_ hx
    intro a ha
    change Valued.v (f (algebraMap K (v.adicCompletion K) a)) ≤ 1
    rw [f.commutes a]
    change Valued.v (algebraMap K E a : w.adicCompletion E) ≤ 1
    rw [w.valuedAdicCompletion_eq_valuation', ← v.valuation_liesOver E w]
    change Valued.v (a : v.adicCompletion K) ≤ 1 at ha
    rw [v.valuedAdicCompletion_eq_valuation'] at ha
    exact pow_le_one₀ zero_le ha

noncomputable def adeleMap : 𝔸[K] →+* 𝔸[E] :=
  RingHom.prodMap
    (RingHom.pi fun w =>
      (infiniteCompletionMap K E w).comp
        (Pi.evalRingHom (fun v : InfinitePlace K => v.Completion) (w.comap (algebraMap K E))))
    (finiteAdeleMap K E)

noncomputable def ideleClassMap : IdeleClassGroup K →* IdeleClassGroup E := by
  refine QuotientGroup.map _ _ (Units.map (adeleMap K E).toMonoidHom) ?_
  rintro _ ⟨u, rfl⟩
  refine ⟨Units.map (algebraMap K E).toMonoidHom u, ?_⟩
  apply Units.ext
  apply Prod.ext
  · funext w
    let : w.LiesOver (w.comap (algebraMap K E)) := ⟨rfl⟩
    unfold adeleMap infiniteCompletionMap
    exact (NumberField.LiesOver.completionMap_coe (WithAbs.toAbs _ (u : K))).symm
  · apply FiniteAdeleRing.ext
    intro w
    exact ((finiteCompletionMap K E w).commutes (u : K)).symm

theorem main : ∀ (K E : Type*) [Field K] [Field E] [NumberField K] [NumberField E]
    [Algebra K E], Module.finrank K E = 3 →
    ∀ (ν : IdeleClassGroup E →* ℂˣ), Continuous ν →
      ν ^ 2 = 1 → ν.comp (ideleClassMap K E) = 1 → ν = 1 := by
  sorry

end OMA.S_mo_185994
