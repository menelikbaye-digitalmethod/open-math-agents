import OMAReductions.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib.Tactic

/-!
# Reduction `R1` of `CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1`

Splits approximating a generator of `NumberField.Units.torsion D` by global norms at `v` into:
1. `H1`: **Global-to-local Artin/Hasse norm property**: when `D` is totally complex and `N/D` is
   abelian Galois unramified outside `v`, every torsion unit of `D` is a local norm in
   `W = t.adicCompletion N` over `V = v.adicCompletion D`.
2. `H2`: **Weak-approximation density of global norms in local norms**: for any Galois extension
   `N/D` and place `t` over `v`, every local norm in `Vˣ` from `Wˣ` belongs to the closure of
   the global relative norm image `N_{N/D}(Nˣ)`.

Inside `main`, we construct `t` lying over `v` and its unique continuous completion embedding `f`
via `TunnellReciprocity.existsAbove`, `TunnellReciprocity.existsUnique_completionMap`, and
`TunnellDenseCompletions.fields`, obtain a cyclic generator `g` of `NumberField.Units.torsion D` via
`IsCyclic.exists_generator`, and combine `H1` and `H2`.
-/

-- Reduction CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1.R1 of step CongruentNumber.Tunnell_even.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H1
-- Credit: @tanaeem-moosa

namespace OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1

open NumberField IsDedekindDomain TunnellReciprocity
open scoped NumberField WithZero WithZeroTopology ValuativeRel

/-- **Hasse / Artin reciprocity at `v` for roots of unity**:
when `D` is totally complex and `N/D` is finite abelian Galois unramified outside `v`, the local
image of every torsion unit of `D` is a local norm at any place `t` of `N` over `v`. -/
def H1 : Prop :=
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsAbelianGalois D N]
    (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)) [t.asIdeal.LiesOver v.asIdeal]
    (f : v.adicCompletion D →+* t.adicCompletion N),
    Continuous f →
    (∀ c : D, f (algebraMap D _ c) = algebraMap N _ (algebraMap D N c)) →
    (∀ i : InfinitePlace D, i.IsComplex) →
    (∀ s : HeightOneSpectrum (𝓞 D), s ≠ v → ∀ t' : HeightOneSpectrum (𝓞 N),
      t'.asIdeal.LiesOver s.asIdeal → t'.asIdeal.ramificationIdx (𝓞 D) = 1) →
    let V := v.adicCompletion D
    let W := t.adicCompletion N
    let _ : Algebra V W := f.toAlgebra
    let loc := Units.map ((algebraMap D V).comp (algebraMap (𝓞 D) D)).toMonoidHom
    ∀ z : NumberField.Units.torsion D,
      loc z.val ∈ (Units.map (Algebra.norm V (S := W))).range

/-- **Weak approximation for global norms at `v`**:
every local norm in `Vˣ` from `Wˣ` lies in the closure of the global norm image `N_{N/D}(Nˣ)`. -/
def H2 : Prop :=
  ∀ (D N : Type) [Field D] [NumberField D] [Field N] [NumberField N] [Algebra D N]
    [FiniteDimensional D N] [IsGalois D N]
    (v : HeightOneSpectrum (𝓞 D)) (t : HeightOneSpectrum (𝓞 N)) [t.asIdeal.LiesOver v.asIdeal]
    (f : v.adicCompletion D →+* t.adicCompletion N),
    Continuous f →
    (∀ c : D, f (algebraMap D _ c) = algebraMap N _ (algebraMap D N c)) →
    let V := v.adicCompletion D
    let W := t.adicCompletion N
    let _ : Algebra V W := f.toAlgebra
    let norms := (Units.map (algebraMap D V).toMonoidHom).comp (Units.map (Algebra.norm D (S := N)))
    (Units.map (Algebra.norm V (S := W))).range.carrier ⊆ closure (Set.range norms)

theorem main : H1 → H2 →
    OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  classical
  intro hloc happrox D N _ _ _ _ _ _ _ v hcomplex hunram V loc norms _
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := NumberField.Units.torsion D)
  refine ⟨g, fun z => hg z, ?_⟩
  obtain ⟨t, ht⟩ := existsAbove (N := N) v
  let _ := ht
  obtain ⟨f, ⟨hf, hc⟩, _⟩ := existsUnique_completionMap v t
  let W := t.adicCompletion N
  let _ : Algebra V W := f.toAlgebra
  have h1 := hloc D N v t f hf hc hcomplex hunram g
  have h2 := happrox D N v t f hf hc
  exact h2 h1

end OMA.R_CongruentNumber_Tunnell_even_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H1_R1
