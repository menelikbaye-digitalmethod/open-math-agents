import Mathlib

/-!
# σ-algebras as families of functions

Source: https://mathoverflow.net/questions/342879

A set `L` of bounded real functions on a set `X` is a (functional) `λ`-system if `1 ∈ L`, `L` is
a real vector space, and `L` is closed under bounded increasing limits: if `0 ≤ f_n ↑ f`
pointwise with `f_n ∈ L` and `f` bounded, then `f ∈ L`. The question asks whether this is
consistent with the usual set version of a `λ`-system (a Dynkin system), and whether
`σ`-algebras can also be defined in terms of functions.

Both are recorded here, with the functional `π`-system condition of the answer (closure under
pointwise multiplication):

1. for every functional `λ`-system `L`, the sets `A` whose indicator `1_A` lies in `L` form a
   Dynkin system: they contain `∅`, are closed under complements, and under countable unions
   of pairwise disjoint sets;
2. if `L` is moreover closed under multiplication, those sets form a `σ`-algebra `M`, and `L` is
   exactly the set of bounded `M`-measurable functions;
3. conversely, for every `σ`-algebra `M` on `X`, the bounded `M`-measurable functions form a
   multiplicatively closed functional `λ`-system whose indicator sets are exactly the
   `M`-measurable sets.

So `σ`-algebras on `X` correspond exactly to multiplicatively closed functional
`λ`-systems.
-/

namespace OMA.S_mo_342879

open Filter Topology

/-- `f` is bounded. -/
def IsBdd {X : Type*} (f : X → ℝ) : Prop := ∃ C : ℝ, ∀ x, |f x| ≤ C

/-- A functional `λ`-system of bounded functions on `X`. -/
structure IsFunLambda {X : Type*} (L : Set (X → ℝ)) : Prop where
  bdd : ∀ f ∈ L, IsBdd f
  one_mem : (fun _ => (1 : ℝ)) ∈ L
  add_mem : ∀ f ∈ L, ∀ g ∈ L, f + g ∈ L
  smul_mem : ∀ c : ℝ, ∀ f ∈ L, c • f ∈ L
  mono_lim : ∀ (f : ℕ → X → ℝ) (g : X → ℝ), (∀ n, f n ∈ L) → (∀ n x, 0 ≤ f n x) →
    (∀ x, Monotone fun n => f n x) → (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) →
    IsBdd g → g ∈ L

/-- The sets whose indicator function lies in `L`. -/
def indSets {X : Type*} (L : Set (X → ℝ)) : Set (Set X) :=
  {A | A.indicator (fun _ => (1 : ℝ)) ∈ L}

theorem main :
    (∀ (X : Type) (L : Set (X → ℝ)), IsFunLambda L →
      (∅ ∈ indSets L ∧ (∀ A ∈ indSets L, Aᶜ ∈ indSets L) ∧
        ∀ A : ℕ → Set X, (∀ n, A n ∈ indSets L) → Pairwise (fun i j => Disjoint (A i) (A j)) →
          (⋃ n, A n) ∈ indSets L) ∧
      ((∀ f ∈ L, ∀ g ∈ L, f * g ∈ L) →
        ∃ M : MeasurableSpace X, (∀ A, @MeasurableSet X M A ↔ A ∈ indSets L) ∧
          ∀ f : X → ℝ, f ∈ L ↔ IsBdd f ∧ @Measurable X ℝ M _ f)) ∧
    ∀ (X : Type) (M : MeasurableSpace X),
      let L : Set (X → ℝ) := {f | IsBdd f ∧ @Measurable X ℝ M _ f}
      IsFunLambda L ∧ (∀ f ∈ L, ∀ g ∈ L, f * g ∈ L) ∧
        ∀ A, A ∈ indSets L ↔ @MeasurableSet X M A := by
  sorry

end OMA.S_mo_342879
