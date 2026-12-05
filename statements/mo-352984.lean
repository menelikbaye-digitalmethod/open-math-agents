import Mathlib

/-!
# mo-352984: Is j_{2:1} = z in ZFC?

Source: https://mathoverflow.net/questions/352984
-- Credit: @max-otc

Claim (Problem 3 of the question, refuted consistently by the answer, which shows
`z < j_{2:1}` holds in the random model): `j_{2:1} = z` in ZFC.

Conventions:
* `f : ℕ → ℕ` is 2-to-1 if every fibre has at most 2 elements.
* `f` is almost injective on `J` if `{y | |J ∩ f⁻¹(y)| > 1}` is finite.
* `j21` is the largest cardinal `κ ≤ 𝔠` such that every family `F` of 2-to-1 functions with
  `|F| < κ` admits an infinite `J ⊆ ℕ` on which every `f ∈ F` is almost injective. The set of
  such `κ` is downward closed, so the largest one is its supremum.
* `z` is the smallest weight of an infinite compact Hausdorff space containing no nontrivial
  convergent sequence (a sequence converging to a point that is not eventually equal to it).
  The weight is the least cardinality of a topological basis. Spaces are taken in `Type`,
  which suffices since a compact Hausdorff space of weight `κ` has size at most `2 ^ κ`.
-/

namespace OMA.S_mo_352984

/-- `f` is 2-to-1: every fibre has at most two elements. -/
def IsTwoToOne (f : ℕ → ℕ) : Prop := ∀ y : ℕ, (f ⁻¹' {y}).encard ≤ 2

/-- `f` restricted to `J` is almost injective. -/
def AlmostInjOn (f : ℕ → ℕ) (J : Set ℕ) : Prop :=
  {y : ℕ | 1 < (J ∩ f ⁻¹' {y}).encard}.Finite

/-- The cardinal `𝔧_{2:1}`. -/
noncomputable def j21 : Cardinal.{0} :=
  sSup {κ : Cardinal.{0} | κ ≤ Cardinal.continuum ∧
    ∀ F : Set (ℕ → ℕ), (∀ f ∈ F, IsTwoToOne f) → Cardinal.mk F < κ →
      ∃ J : Set ℕ, J.Infinite ∧ ∀ f ∈ F, AlmostInjOn f J}

/-- The weight of a topological space: the least cardinality of a basis. -/
noncomputable def weight (X : Type) [TopologicalSpace X] : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ B : Set (Set X), TopologicalSpace.IsTopologicalBasis B ∧
    Cardinal.mk B = κ}

/-- The cardinal `𝔷`: the smallest weight of an infinite compact Hausdorff space with no
nontrivial convergent sequences. -/
noncomputable def z : Cardinal.{0} :=
  sInf {κ : Cardinal.{0} | ∃ (X : Type) (_ : TopologicalSpace X),
    CompactSpace X ∧ T2Space X ∧ Infinite X ∧
    (∀ (x : ℕ → X) (p : X), Filter.Tendsto x Filter.atTop (nhds p) →
      ∃ N : ℕ, ∀ n ≥ N, x n = p) ∧
    weight X = κ}

theorem main : j21 = z := by
  sorry

end OMA.S_mo_352984
